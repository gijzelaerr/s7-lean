import LeanS7.COTP
import LeanS7.ConnectSetup
import LeanS7.TPKT

/-!
Cutting the bytes a socket delivers into messages. TCP hands over the bytes in pieces of any
size; `receiveExact` collects a given number of them, `receiveFrame` one TPKT frame and
`receiveData` one S7 PDU, which COTP may split over several frames. Written over `more`, the
effect that waits for the next piece, so that `Transport` runs it on a TCP socket and
`FramingAssurance` on any stream of pieces.
-/

namespace LeanS7.Framing

open ConnectSetup (orProtocol)

section
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

/-- `result` and the next `missing` bytes. `more count` waits for at least one byte and
    returns at most `count`, or `none` when the peer closed the connection. -/
def receiveExact (more : Nat → m (Option ByteArray)) (missing : Nat) (result : ByteArray := ByteArray.empty) :
    m ByteArray := do
  if missing = 0 then return result
  let some chunk ← more missing
    | throw <| ClientError.disconnected s!"connection closed with {missing} bytes still expected"
  if _empty : chunk.size = 0 then
    throw <| ClientError.disconnected "socket returned an empty chunk before EOF"
  else if _long : missing < chunk.size then
    throw <| ClientError.disconnected s!"socket returned {chunk.size} bytes instead of at most {missing}"
  else
    receiveExact more (missing - chunk.size) (result ++ chunk)
termination_by missing

/-- How many bytes follow this TPKT header, refused before they are awaited when there are
    more than `maxBodySize`. -/
def bodySize (header : ByteArray) (maxBodySize : Nat) (bodyLimitDetail : String) : Except IO.Error Nat := do
  let protocol := fun error : DecodeError => ClientError.protocol (reprStr error)
  let (version, _) ← (Cursor.readUInt8 { data := header }).mapError protocol
  if version != TPKT.version then
    throw <| ClientError.protocol s!"unsupported TPKT version {version}"
  let (length, _) ← (Cursor.readUInt16BE { data := header, offset := 2 }).mapError protocol
  if length.toNat < TPKT.minFrameSize then
    throw <| ClientError.protocol s!"invalid TPKT frame length {length}"
  if length.toNat - TPKT.headerSize > maxBodySize then
    throw <| ClientError.protocol s!"TPKT body exceeds receive limit {maxBodySize} {bodyLimitDetail}"
  return length.toNat - TPKT.headerSize

/-- The payload of the next TPKT frame. -/
def receiveFrame (more : Nat → m (Option ByteArray)) (maxBodySize : Nat := TPKT.maxFrameSize - TPKT.headerSize)
    (bodyLimitDetail : String := "") : m ByteArray := do
  let header ← receiveExact more TPKT.headerSize
  let size ← Exchange.orThrow (bodySize header maxBodySize bodyLimitDetail)
  let body ← receiveExact more size
  let frame ← orProtocol (TPKT.decode (header ++ body))
  return frame.payload

/-- Add segments to `state` until one is the last, at most `segments` of them. -/
def receiveSegments (more : Nat → m (Option ByteArray)) (maximum maxSegments : Nat) :
    (segments : Nat) → COTP.Reassembly → m ByteArray
  | 0, _ => throw <| ClientError.protocol s!"COTP reassembly exceeds segment limit {maxSegments}"
  | segments + 1, state => do
    -- The supported class-0 DT header is exactly three bytes. Reject a declared
    -- over-budget body before awaiting it, rather than only after decoding it.
    let payload ← receiveFrame more (maximum - state.payload.size + 3)
      s!"COTP reassembly exceeds payload limit {maximum}"
    let segment ← orProtocol (COTP.decodeData payload)
    let (state, complete) ← orProtocol (state.pushResourceBounded segment maximum maxSegments)
    if complete then return state.payload
    receiveSegments more maximum maxSegments segments state

/-- The next whole S7 PDU, of at most `maximum` bytes in at most `maxSegments` segments. -/
def receiveData (more : Nat → m (Option ByteArray)) (maximum maxSegments : Nat) : m ByteArray :=
  receiveSegments more maximum maxSegments maxSegments {}

end

end LeanS7.Framing
