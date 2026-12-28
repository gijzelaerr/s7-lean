import LeanS7.Advanced
import LeanS7.AreaTransfer
import LeanS7.Upload
import LeanS7.UserDataAssembly

/-!
The client's other services with `Exchange.call`: PLC control, USER_DATA services with one
reply or with a reply in fragments, and block uploads. Written over a `Session`, so that
`Client` runs them on a socket and `ServiceTransferAssurance` runs the same definitions on a
recording one.
-/

namespace LeanS7.Exchange

/-- A PLC control job: start, stop, and the services that a start job names. -/
def controlService (function : UInt8) (request : UInt16 → Except S7.EncodeError ByteArray) : Service Unit where
  request
  interpret := S7.decodeResponse
  reply reference := S7.decodePlcControl reference function
  safety := .potentiallyMutating

/-- A USER_DATA request and one reply PDU. -/
def userDataService (group subfunction : UInt8) (request : UInt16 → Except S7.EncodeError ByteArray)
    (safety : RetrySafety) : Service S7.UserDataResponse ByteArray where
  request
  interpret := .ok
  reply reference := S7.decodeUserDataResponse reference group subfunction
  safety

/-- A USER_DATA request whose reply is one PDU that holds a value. -/
def userDataValueService {α : Type} (group subfunction : UInt8) (request : UInt16 → Except S7.EncodeError ByteArray)
    (safety : RetrySafety) (value : ByteArray → Except DecodeError α) : Service α ByteArray where
  request
  interpret := .ok
  reply reference raw :=
    match S7.decodeUserDataResponse reference group subfunction raw with
    | .error error => .error error
    | .ok response =>
      match S7.requireCompleteUserData response with
      | .error error => .error error
      | .ok payload => value payload
  safety

/-- A USER_DATA service whose reply comes in fragments: its first request and what the first
    reply holds. Each later fragment is asked for. -/
structure Fragmented where
  group : UInt8
  subfunction : UInt8
  opening : UInt16 → Except S7.EncodeError ByteArray
  openingPayload : S7.UserDataResponse → Except IO.Error ByteArray

/-- The request for the first fragment, or for the one after the reply numbered `sequence`. -/
def Fragmented.next (service : Fragmented) (first : Bool) (sequence : UInt8) :
    Service S7.UserDataResponse ByteArray :=
  userDataService service.group service.subfunction
    (if first then service.opening else fun reference =>
      S7.encodeUserDataContinuation reference service.group service.subfunction sequence) .readOnly

def Fragmented.payload (service : Fragmented) (first : Bool) (response : S7.UserDataResponse) :
    Except IO.Error ByteArray :=
  if first then service.openingPayload response else .ok response.payload

/-- Block lists of one type. -/
def blockListService (blockType : S7.BlockType) : Fragmented where
  group := S7.blocksInfoGroup
  subfunction := S7.listBlocksOfTypeSubfunction
  opening reference := S7.encodeListBlocksOfType reference blockType
  openingPayload response := .ok response.payload

/-- One system status list. -/
def szlService (id index : UInt16) : Fragmented where
  group := S7.szlGroup
  subfunction := S7.readSzlSubfunction
  opening reference := S7.encodeReadSzl reference id index
  openingPayload response :=
    match S7.decodeSzlFirst response with
    | .error error => .error (ClientError.protocol (reprStr error))
    | .ok (actualId, actualIndex, payload) =>
      if actualId = id ∧ actualIndex = index then .ok payload
      else .error (ClientError.protocol s!"PLC returned SZL {actualId}/{actualIndex}, expected {id}/{index}")

def startUploadService (blockType : S7.BlockType) (number : Nat) : Service S7.StartUploadResponse where
  request reference := S7.encodeStartUpload reference blockType number
  interpret := S7.decodeResponse
  reply := S7.decodeStartUpload
  safety := .potentiallyMutating

def uploadFragmentService (uploadId : UInt8) : Service S7.UploadFragment where
  request reference := S7.encodeUpload reference uploadId
  interpret := S7.decodeResponse
  reply := S7.decodeUploadFragment
  safety := .potentiallyMutating

def endUploadService (uploadId : UInt8) : Service Unit where
  request reference := S7.encodeEndUpload reference uploadId
  interpret := S7.decodeResponse
  reply := S7.decodeEndUpload
  safety := .potentiallyMutating

section
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m] {κ α ρ ε : Type}

/-- Run a service that needs no notes. -/
def run (session : Session m κ) (service : Service α ρ) (retries : Nat) : m α :=
  call session service retries (pure ()) (pure ())

/-- What a reply holds, or a protocol error. -/
def orMalformed [Repr ε] (result : Except ε α) : m α :=
  orThrow (result.mapError fun error => ClientError.protocol (reprStr error))

/-- Gather a fragmented reply, one request per fragment. -/
def gather (session : Session m κ) (service : Fragmented) (retries : Nat) {maximum fragments : Nat}
    (state : UserDataAssembly.State maximum fragments) (sequence : UInt8) (dataUnit : Option UInt8) :
    m ByteArray := do
  let response ← run session (service.next (state.count == 0) sequence) (if state.count == 0 then retries else 0)
  let unit ← orThrow ((S7.correlateUserDataFragment dataUnit response).mapError replyError)
  let payload ← orThrow (service.payload (state.count == 0) response)
  let step ← orMalformed (UserDataAssembly.accept state payload response.hasMoreData)
  if response.hasMoreData then
    have : fragments - step.after.count < fragments - state.count := by
      have := step.count; have := step.after.countBounded; omega
    gather session service retries step.after response.sequence (some unit)
  else pure step.after.data
termination_by fragments - state.count

/-- Ask for upload fragments until the last one, `limit` at most. -/
def uploadFragments (session : Session m κ) (uploadId : UInt8) {maximum : Nat} :
    (limit : Nat) → Upload.State maximum → m (Upload.State maximum)
  | 0, _ => throw <| ClientError.protocol "block upload exceeded the 65536-fragment safety limit"
  | limit + 1, state => do
    let fragment ← run session (uploadFragmentService uploadId) 0
    let accepted ← orThrow ((Upload.accept state fragment).mapError replyError)
    if fragment.isLast then pure accepted.after
    else uploadFragments session uploadId limit accepted.after

/-- Upload one block. After a failure among the fragments the PLC is still told that the
    upload is over. -/
def upload (session : Session m κ) (blockType : S7.BlockType) (number retries maximum : Nat) : m ByteArray := do
  let started ← run session (startUploadService blockType number) retries
  let transferred ← tryCatch
    (do
      let ready ← orThrow ((Upload.start maximum started.loadSize).mapError replyError)
      uploadFragments session started.uploadId 65536 ready)
    fun error => do
      tryCatch (run session (endUploadService started.uploadId) 0) fun _ => pure ()
      throw error
  run session (endUploadService started.uploadId) 0
  let completed ← orThrow ((Upload.finish transferred).mapError replyError)
  pure completed.assembly.data

end

end LeanS7.Exchange
