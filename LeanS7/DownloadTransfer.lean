import LeanS7.Download
import LeanS7.ServiceTransfer

/-!
Downloading a block. The client asks for the download; then the PLC asks for each fragment
with a job of its own and says when it has them all; then the client has the block inserted.
Written over a `Session`, so that `Client` runs it on a socket and
`DownloadTransferAssurance` runs the same definitions on a recording one.
-/

namespace LeanS7.Exchange

def requestDownloadService (blockType : S7.BlockType) (number loadSize mc7Size : Nat) : Service Unit where
  request reference := S7.encodeRequestDownload reference blockType number loadSize mc7Size
  interpret := S7.decodeResponse
  reply := S7.decodeRequestDownloadAck
  safety := .potentiallyMutating

def insertBlockService (blockType : S7.BlockType) (number : Nat) : Service Unit :=
  controlService S7.startFunction fun reference => S7.encodeInsertBlock reference blockType number

/-- What a fragment response takes besides the fragment. -/
def fragmentOverhead : Nat := 18

section
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m] {κ : Type}

/-- The next job of the PLC, which has to be `function` for this block. -/
def receiveJob (link : Link m κ) (function : UInt8) (blockType : S7.BlockType) (number : Nat) : m S7.JobPdu := do
  link.checkDeadline
  let connection ← link.current
  let deadline ← link.replyDeadline
  let raw ← link.receive connection deadline
  let job ← orMalformed (S7.decodeJobPdu raw)
  orThrow ((S7.validateDownloadServiceRequest job function blockType number).mapError replyError)
  pure job

/-- Answer a job of the PLC. -/
def answer (link : Link m κ) (response : ByteArray) : m Unit := do
  link.checkDeadline
  let connection ← link.current
  link.send connection response

/-- Send the block, one fragment per job of the PLC, `limit` at most. -/
def downloadFragments (link : Link m κ) (blockType : S7.BlockType) (number : Nat) (block : ByteArray)
    (slice : Nat) : (limit : Nat) → Download.State block → m (Download.State block)
  | 0, _ => throw <| ClientError.protocol "block download exceeded the 65536-fragment safety limit"
  | limit + 1, state => do
    let job ← receiveJob link S7.downloadFunction blockType number
    match Download.nextFragment block state slice with
    | none => throw <| ClientError.protocol "unexpected PLC download fragment request"
    | some fragment => do
      let response ← orInvalid (S7.encodeDownloadFragmentResponse job.reference
        (fragment.after.phase == .awaitingEnd) fragment.chunk)
      answer link response
      if fragment.after.phase == .awaitingEnd then pure fragment.after
      else downloadFragments link blockType number block slice limit fragment.after

/-- Download `block`, a complete load-memory block, and have it inserted. -/
def download (session : Session m κ) (blockType : S7.BlockType) (number : Nat) (block : ByteArray)
    (retries : Nat) : m Unit := do
  if block.size < 36 then
    throw <| ClientError.invalidInput "download data must contain a 36-byte compact block header"
  else do
    let header ← orMalformed ({ data := block, offset := 34 } : Cursor).readUInt16BE
    if 36 + header.1.toNat > block.size then
      throw <| ClientError.invalidInput "compact block header declares more MC7 data than supplied"
    else do
      run session (requestDownloadService blockType number block.size header.1.toNat) retries
      let pduLength ← session.pduLength
      if pduLength.toNat ≤ fragmentOverhead then
        throw <| ClientError.protocol "negotiated PDU is too small for block download"
      else
        match Download.acknowledge (Download.start block) with
        | none => throw <| ClientError.lifecycle "download request acknowledgement was not accepted"
        | some ready => do
          let transferred ← downloadFragments session.toLink blockType number block
            (pduLength.toNat - fragmentOverhead) 65536 ready
          let ended ← receiveJob session.toLink S7.downloadEndedFunction blockType number
          match Download.finish block transferred with
          | none => throw <| ClientError.protocol "PLC ended an incomplete block download"
          | some _ => do
            let response ← orInvalid (S7.encodeDownloadEndedResponse ended.reference)
            answer session.toLink response
            run session (insertBlockService blockType number) 0

end

end LeanS7.Exchange
