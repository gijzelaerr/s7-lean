import LeanS7.Exchange
import LeanS7.MultiValidation

/-!
Reading and writing an area of the PLC with `Exchange.exchange`: encode each request, send
it, decode its reply, over as many requests as the PDU length needs. Written over a
`Session`, the client's effects, so that `Client` runs it on a socket and
`AreaTransferAssurance` runs the same definitions on a recording one.
-/

namespace LeanS7.Exchange

/-- The client's effects during one transfer, and its settings for them. -/
structure Session (m : Type → Type) (κ : Type) extends Link m κ where
  freshReference : m UInt16
  pduLength : m UInt16
  maxStale : Nat
  /-- Whether the caller accepted that a request that may change something is sent again. -/
  allowMutatingRetries : Bool

/-- One service of the PLC: its request for a PDU reference, and what the reply means. `ρ` is
    the reply as the exchange checks it before it takes it. -/
structure Service (α : Type) (ρ : Type := S7.Response) where
  request : UInt16 → Except S7.EncodeError ByteArray
  /-- An error drops the connection. -/
  interpret : ByteArray → Except DecodeError ρ
  reply : UInt16 → ρ → Except DecodeError α
  safety : RetrySafety
  /-- The bytes the reply takes at least; checked before anything is sent. -/
  replySize : Nat := 0

/-- Read `range` in one request. -/
def readService (range : S7.MemoryRange) :
    Service { data : ByteArray // data.size = range.count * range.area.elementSize } where
  request reference := S7.encodeAreaRead reference range
  interpret := S7.decodeResponse
  reply reference response :=
    match h : S7.decodeAreaRead reference range.area (range.count * range.area.elementSize) response with
    | .error error => .error error
    | .ok data => .ok ⟨data, S7.decodeAreaRead_size _ _ _ _ _ h⟩
  safety := .readOnly
  replySize := range.count * range.area.elementSize + 18

/-- Write `payload` to `range` in one request. -/
def writeService (range : S7.MemoryRange) (payload : ByteArray) : Service Unit where
  request reference := S7.encodeAreaWrite reference range payload
  interpret := S7.decodeResponse
  reply := S7.decodeDbWrite
  safety := .potentiallyMutating

/-- What a client records about the writes it sends. -/
structure WriteNotes (m : Type → Type) where
  sending : S7.MemoryRange → (byteOffset : Nat) → m Unit
  replaying : m Unit
  acknowledged : m Unit

section
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m] {κ α ρ : Type}

/-- A checked input, or the error of an invalid one. -/
def orInvalid (result : Except S7.EncodeError α) : m α :=
  orThrow (result.mapError fun error => ClientError.invalidInput (reprStr error))

/-- A fresh reference and the service's request for it, when it fits the PDU length. -/
def prepareCall (session : Session m κ) (service : Service α ρ) : m (UInt16 × ByteArray) := do
  let reference ← session.freshReference
  let request ← orInvalid (service.request reference)
  let pduLength ← session.pduLength
  if request.size > pduLength.toNat then
    throw <| ClientError.invalidInput s!"request exceeds negotiated PDU length {pduLength}"
  else if service.replySize > pduLength.toNat then
    throw <| ClientError.invalidInput s!"response would exceed negotiated PDU length {pduLength}"
  else do
    session.checkDeadline
    pure (reference, request)

/-- The exchange of a service's request. -/
def serviceRequest (session : Session m κ) (service : Service α ρ) (reference : UInt16) (bytes : ByteArray)
    (beforeSend onReplay : m Unit) : Request m ρ where
  reference
  bytes
  maxStale := session.maxStale
  interpret raw := (service.interpret raw).mapError fun error => ClientError.protocol (reprStr error)
  beforeSend
  onReplay

/-- Run one service: its request and what its reply means. -/
def call (session : Session m κ) (service : Service α ρ) (retries : Nat)
    (beforeSend onReplay : m Unit) : m α := do
  let (reference, request) ← prepareCall session service
  let response ← exchange session.toLink (serviceRequest session service reference request beforeSend onReplay)
    service.safety session.allowMutatingRetries retries false
  orThrow ((service.reply reference response).mapError replyError)

/-- Read `count` elements at `start`, in chunks that fit the PDU length. -/
def readArea (session : Session m κ) (area : S7.Area) (dbNumber : UInt16) (start count retries : Nat) :
    m { data : ByteArray // data.size = count * area.elementSize } := do
  if hzero : count = 0 then pure ⟨ByteArray.empty, by simp [hzero]⟩
  else do
    orInvalid (MultiValidation.range { area, dbNumber, start, count })
    let pduLength ← session.pduLength
    if hmaximum : MultiValidation.readMaximum pduLength.toNat area = 0 then
      throw <| ClientError.protocol s!"negotiated PDU length {pduLength} cannot hold a read item"
    else do
      let assembled ← IOPlan.readAreaLoop area dbNumber start
        (fun range retries => call session (readService range) retries (pure ()) (pure ()))
        0 (Chunking.counts count (MultiValidation.readMaximum pduLength.toNat area))
        (Chunking.ReadAssembly.empty area.elementSize) retries
      pure ⟨assembled.data, Chunking.ReadAssembly.complete_size count _ area.elementSize hmaximum assembled⟩

/-- Write one chunk and note its acknowledgement. -/
def writeChunk (session : Session m κ) (notes : WriteNotes m) (range : S7.MemoryRange)
    (payload : ByteArray) (retries byteOffset : Nat) : m Unit := do
  call session (writeService range payload) retries (notes.sending range byteOffset) notes.replaying
  notes.acknowledged

/-- Write `payload` at element `start`, in chunks that fit the PDU length. -/
def writeArea (session : Session m κ) (notes : WriteNotes m) (area : S7.Area) (dbNumber : UInt16)
    (start : Nat) (payload : ByteArray) (retries : Nat) : m Unit := do
  if payload.isEmpty then pure ()
  else if haligned : payload.size % area.elementSize ≠ 0 then
    throw <| ClientError.invalidInput
      s!"payload size {payload.size} is not aligned to {area.elementSize}-byte elements"
  else do
    let range : S7.MemoryRange := { area, dbNumber, start, count := payload.size / area.elementSize }
    orInvalid (MultiValidation.range range)
    let pduLength ← session.pduLength
    if hmaximum : MultiValidation.writeMaximum pduLength.toNat area = 0 then
      throw <| ClientError.protocol s!"negotiated PDU length {pduLength} cannot hold a write item"
    else do
      orInvalid (MultiValidation.writeFits pduLength.toNat range)
      IOPlan.writeAreaLoop area dbNumber start payload (writeChunk session notes) 0
        (Chunking.counts (payload.size / area.elementSize) (MultiValidation.writeMaximum pduLength.toNat area))
        (by
          have := Nat.div_add_mod payload.size area.elementSize
          have aligned : payload.size % area.elementSize = 0 := by omega
          rw [Chunking.counts_sum _ _ hmaximum, Nat.zero_add, Nat.mul_comm]
          omega)
        retries

end

end LeanS7.Exchange
