import LeanS7.Management
import LeanS7.ClientError
import LeanS7.Correlation
import LeanS7.IOPlan
import LeanS7.RetryPolicy

/-!
One request of the client and its reply: send, wait for the reply that carries the
request's PDU reference, and reconnect and send again where the retry policy allows it.
Written over a `Link`, the client's effects on its connection, so that `Client` runs it on
a socket and `ExchangeAssurance` runs the same definitions on a recording link and proves
what they send and accept.
-/

namespace LeanS7.Exchange

/-- What one exchange does to the client's connection. `κ` is a live connection. -/
structure Link (m : Type → Type) (κ : Type) where
  /-- Fail when the whole transfer's deadline has passed. -/
  checkDeadline : m Unit
  isConnected : m Bool
  /-- Whether the client was closed for good. -/
  isClosed : m Bool
  /-- The live connection, or the error of a disconnected client. -/
  current : m κ
  send : κ → ByteArray → m Unit
  /-- The deadline of the reply to a request sent just now. -/
  replyDeadline : m (Option Nat)
  /-- The next whole PDU, within the negotiated PDU length. -/
  receive : κ → Option Nat → m ByteArray
  /-- Drop the connection. -/
  close : m Unit
  /-- Drop the connection and set up a new one. -/
  reconnect : m Unit

/-- The retry budget after a failure as a number below `remaining`, so the retry loop ends. -/
def retryBudgetBelow (remaining : Nat) (closed : Bool) (kind : ClientErrorKind)
    (safety : RetrySafety) (allow : Bool) : Option (Fin remaining) :=
  match h : retryBudgetAfter remaining closed kind safety allow with
  | none => none
  | some n => some ⟨n, by
      have := (retryBudgetAfter_invariants remaining n closed kind safety allow h).2.2.2.2
      omega⟩

/-- What a client reports for a reply it cannot take. -/
def replyError : DecodeError → IO.Error
  | .remoteFailure _ message => ClientError.plcRejected message
  | error => ClientError.protocol (reprStr error)

/-- The error of a wait that met more stale replies than allowed. -/
def tooManyStale (reference : UInt16) : IO.Error :=
  ClientError.protocol s!"too many stale S7 responses while waiting for reference {reference}"

section
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m] {κ α : Type}

/-- A decoded value, or its error raised in `m`. -/
def orThrow (result : Except IO.Error α) : m α :=
  match result with
  | .ok value => pure value
  | .error error => throw error

/-- Wait for the reply `waiting` expects, for at most `fuel` PDUs. -/
def awaitReply (link : Link m κ) (connection : κ) (deadline : Option Nat) :
    Correlation.Waiting → Nat → m ByteArray
  | waiting, 0 => throw (tooManyStale waiting.expected)
  | waiting, fuel + 1 => do
    let response ← link.receive connection deadline
    match S7.decodePduReference response with
    | .error error => throw <| ClientError.protocol (reprStr error)
    | .ok incoming =>
      match Correlation.step waiting incoming with
      | .deliver => pure response
      | .skipStale next => awaitReply link connection deadline next fuel
      | .tooManyStale => throw (tooManyStale waiting.expected)

/-- What an exchange sends, and how it takes the reply. -/
structure Request (m : Type → Type) (α : Type) where
  reference : UInt16
  bytes : ByteArray
  maxStale : Nat
  /-- What the reply's bytes mean; an error drops the connection. -/
  interpret : ByteArray → Except IO.Error α
  /-- Runs just before each send. -/
  beforeSend : m Unit
  /-- Runs before a retry of a request that may have been sent. -/
  onReplay : m Unit

/-- Get ready to send: the live connection, after a reconnect if asked for. -/
def prepare (link : Link m κ) (reconnect : Bool) : m κ := do
  link.checkDeadline
  if reconnect then link.reconnect
  link.checkDeadline
  link.current

/-- Send the request on `connection` and take its reply. -/
def roundTrip (link : Link m κ) (request : Request m α) (connection : κ) : m α := do
  request.beforeSend
  link.send connection request.bytes
  let deadline ← link.replyDeadline
  let response ← awaitReply link connection deadline
    (.start request.reference request.maxStale) (request.maxStale + 1)
  orThrow (request.interpret response)

/-- Run `x`; when it fails, drop the connection and return the error. -/
def guarded (link : Link m κ) (x : m α) : m (Except IO.Error α) :=
  tryCatch (do let value ← x; pure (.ok value)) fun error => do link.close; pure (.error error)

/-- One attempt. An error comes with whether the request may have been sent; every
    failure drops the connection, so no later request can take a late reply for its own.
    Only a failure of an operation that was live is retried, not a fresh request
    admitted behind an operation that poisoned or closed the session. -/
def attempt (link : Link m κ) (request : Request m α) (reconnect : Bool) :
    m (Except (IO.Error × Bool) α) := do
  let connected ← link.isConnected
  if reconnect || connected then do
    match ← guarded link (prepare link reconnect) with
    | .error error => pure (.error (error, false))
    | .ok connection =>
      match ← guarded link (roundTrip link request connection) with
      | .error error => pure (.error (error, true))
      | .ok value => pure (.ok value)
  else throw <| ClientError.disconnected "S7 client is disconnected"

/-- The retry decision after a failed attempt (`retryBudgetAfter`). -/
def nextBudget (link : Link m κ) (request : Request m α) (safety : RetrySafety) (allow : Bool)
    (failure : IO.Error × Bool) (remaining : Nat) : m (Option (Fin remaining)) := do
  let closed ← link.isClosed
  let budget := retryBudgetBelow remaining closed (classifyClientError failure.1) safety allow
  if budget.isSome && failure.2 then request.onReplay
  pure budget

/-- One request and its reply, with at most `retries` reconnecting retries. -/
def exchange (link : Link m κ) (request : Request m α) (safety : RetrySafety) (allow : Bool)
    (retries : Nat) (reconnectFirst : Bool) : m α := do
  match ← IOPlan.retryLoop (attempt link request) (nextBudget link request safety allow)
      retries reconnectFirst with
  | .ok value => pure value
  | .error (error, _) => throw error

end

end LeanS7.Exchange
