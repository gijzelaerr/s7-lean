import LeanS7.COTP
import LeanS7.Exchange
import LeanS7.Routing
import LeanS7.TPKT

/-!
Setting up a connection: try the PLC's addresses in turn, request a COTP connection on the
first that answers, and negotiate the PDU length on it. Written over a `Dial`, the effects
on sockets, so that `Transport` and `Client` run it on TCP sockets and
`ConnectSetupAssurance` runs the same definitions on recording ones.
-/

namespace LeanS7.ConnectSetup

/-- What setting up a connection does to the network. `α` is an address, `σ` a socket. -/
structure Dial (m : Type → Type) (α σ : Type) where
  /-- Fail when the deadline has passed. -/
  checkDeadline : Option Nat → m Unit
  /-- A new socket, not connected yet. -/
  create : m σ
  connect : σ → α → Option Nat → m Unit
  /-- Send whole bytes; the label names them in an error. -/
  send : σ → ByteArray → Option Nat → (label : String) → m Unit
  /-- The payload of the next TPKT frame. -/
  receiveFrame : σ → Option Nat → m ByteArray
  /-- The next whole S7 PDU. -/
  receiveData : σ → Option Nat → m ByteArray
  /-- The deadline of the S7 setup, within that of the connection. -/
  setupDeadline : Option Nat → m (Option Nat)
  close : σ → m Unit

/-- A socket on which the PLC confirmed the COTP connection. -/
structure Connected (σ : Type) where
  socket : σ
  localReference : UInt16
  remoteReference : UInt16
  tpduSizeExponent : UInt8

/-- The connection request bytes: the plain one, or the routed one naming `route`. -/
def connectionRequestBytes (request : COTP.ConnectionRequest) (route : Option Routing.Target) : ByteArray :=
  match route with
  | none => COTP.encodeConnectionRequest request
  | some target => ByteArray.mk (Routing.encodeRoutedConnectionRequest request.sourceReference.toNat
      request.callingTsap.toNat target request.tpduSizeExponent).toArray

/-- The PDU reference of the setup request. -/
def setupReference : UInt16 := 1

section
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m] {α β σ ε : Type}

def orProtocol [Repr ε] (result : Except ε β) : m β :=
  Exchange.orThrow (result.mapError fun error => ClientError.protocol (reprStr error))

/-- Run `x`; when it fails, close `socket` and fail. -/
def closing (dial : Dial m α σ) (socket : σ) (x : m β) : m β :=
  tryCatch x fun error => do dial.close socket; throw error

/-- Connect `socket` to `address` and have the PLC confirm the COTP connection. -/
def confirm (dial : Dial m α σ) (request : COTP.ConnectionRequest) (route : Option Routing.Target)
    (deadline : Option Nat) (address : α) (socket : σ) : m (Connected σ) := do
  dial.connect socket address deadline
  let frame ← orProtocol (TPKT.encode { payload := connectionRequestBytes request route })
  dial.send socket frame deadline "COTP connection request"
  let reply ← dial.receiveFrame socket deadline
  let confirmation ← orProtocol (COTP.decodeConnectionConfirm reply)
  let tpduSizeExponent ← orProtocol (COTP.negotiatedTpduSizeExponent request confirmation)
  dial.checkDeadline deadline
  pure {
    socket
    localReference := request.sourceReference
    remoteReference := confirmation.sourceReference
    tpduSizeExponent }

/-- Try one address on a socket of its own. -/
def connectAddress (dial : Dial m α σ) (request : COTP.ConnectionRequest) (route : Option Routing.Target)
    (deadline : Option Nat) (address : α) : m (Connected σ) := do
  dial.checkDeadline deadline
  let socket ← dial.create
  closing dial socket (confirm dial request route deadline address socket)

/-- Try the addresses in order. Transport failures permit the next one; malformed protocol
    responses do not. -/
def connectAddresses (dial : Dial m α σ) (request : COTP.ConnectionRequest) (route : Option Routing.Target)
    (deadline : Option Nat) : List α → m (Connected σ)
  | [] => throw <| IO.Error.noSuchThing none 0 "could not connect to any resolved address"
  | address :: rest =>
      tryCatch (connectAddress dial request route deadline address) fun error =>
        if rest.isEmpty || !isRetryableClientError error then throw error
        else connectAddresses dial request route deadline rest

/-- Negotiate the PDU length on a confirmed connection. -/
def negotiate (dial : Dial m α σ) (deadline : Option Nat) (connection : Connected σ) :
    m S7.SetupCommunication := do
  let request ← Exchange.orThrow <| (S7.encodeSetupCommunication setupReference).mapError fun error =>
    ClientError.invalidInput (reprStr error)
  let setupDeadline ← dial.setupDeadline deadline
  let frame ← orProtocol (TPKT.encode { payload := COTP.encodeData { payload := request } })
  dial.send connection.socket frame setupDeadline "S7 setup send"
  let reply ← dial.receiveData connection.socket setupDeadline
  let response ← orProtocol (S7.decodeResponse reply)
  let setup ← Exchange.orThrow <|
    (S7.decodeSetupCommunication setupReference response).mapError Exchange.replyError
  orProtocol (COTP.validateDataPayloadBudget connection.tpduSizeExponent setup.pduLength.toNat)
  dial.checkDeadline deadline
  pure setup

/-- A connection to the first address that takes one, ready for requests, and what the PLC
    agreed to on it. -/
def establish (dial : Dial m α σ) (request : COTP.ConnectionRequest) (route : Option Routing.Target)
    (deadline : Option Nat) (addresses : List α) : m (Connected σ × S7.SetupCommunication) := do
  let connection ← connectAddresses dial request route deadline addresses
  let setup ← closing dial connection.socket (negotiate dial deadline connection)
  pure (connection, setup)

end

end LeanS7.ConnectSetup
