import LeanS7.ConnectSetup

/-!
# What setting up a connection sends, when it succeeds, and what it leaves open

`Client.connect` and every reconnect run `ConnectSetup.establish` on TCP sockets. Here the
same code runs on recording sockets (`recordingDial`) whose surroundings are arbitrary: an
error at any step, and any bytes, or any error, at every receive. For all of them:

* `establish_ok` — a connection that is returned took exactly this: a fresh socket to one
  of the addresses, the COTP connection request and a confirmation that answers it, the S7
  setup request and a reply that answers it with a PDU length that fits the agreed TPDU
  size, and nothing else. The addresses before it were each tried once, in order.
* `establish_closes` — however it ends, every socket it opened is closed, except the one it
  returns, which is not.
* `establish_sends` — however it ends, a socket only ever carried the connection
  request and then the setup request, or less.

A send that fails is recorded as sent, since the bytes may have left. What is not covered:
the TCP sockets behind the dial and how `Transport` cuts their bytes into frames, and the
choice of addresses (`Transport.resolveUntil`).
-/

namespace LeanS7.ConnectSetup

/-- What was done to which socket. Sockets are numbered in the order of their creation. -/
inductive Event (α : Type) where
  | opened (socket : Nat)
  | connecting (socket : Nat) (address : α)
  | sent (socket : Nat) (bytes : ByteArray)
  | frame (socket : Nat) (payload : ByteArray)
  | data (socket : Nat) (pdu : ByteArray)
  | closed (socket : Nat)

/-- How many sockets were opened, how many effects ran, and what was done. -/
structure Trace (α : Type) where
  sockets : Nat
  clock : Nat
  log : List (Event α)

abbrev TraceM (α : Type) := EStateM IO.Error (Trace α)

/-- What happens around the client at each effect, chosen freely. -/
structure Surroundings where
  fault : Nat → Option IO.Error
  incoming : Nat → Except IO.Error ByteArray
  setupDeadline : Option Nat → Option Nat

variable {α β γ : Type}

/-- Record `events`, then fail if the surroundings say so. -/
def effect (around : Surroundings) (events : List (Event α)) (t : Trace α) :
    EStateM.Result IO.Error (Trace α) Unit :=
  let next : Trace α := { t with clock := t.clock + 1, log := t.log ++ events }
  match around.fault t.clock with
  | some error => .error error next
  | none => .ok () next

/-- Receive what the surroundings deliver, or their error. -/
def deliver (around : Surroundings) (event : ByteArray → Event α) (t : Trace α) :
    EStateM.Result IO.Error (Trace α) ByteArray :=
  match around.incoming t.clock with
  | .error error => .error error { t with clock := t.clock + 1 }
  | .ok bytes => .ok bytes { t with clock := t.clock + 1, log := t.log ++ [event bytes] }

def recordingDial (around : Surroundings) : Dial (TraceM α) α Nat where
  checkDeadline _ := effect around []
  create := fun t =>
    match around.fault t.clock with
    | some error => .error error { t with clock := t.clock + 1 }
    | none => .ok t.sockets
        { sockets := t.sockets + 1, clock := t.clock + 1, log := t.log ++ [.opened t.sockets] }
  connect socket address _ := effect around [.connecting socket address]
  send socket bytes _ _ := effect around [.sent socket bytes]
  receiveFrame socket _ := deliver around (.frame socket)
  receiveData socket _ := deliver around (.data socket)
  setupDeadline deadline := do effect around []; pure (around.setupDeadline deadline)
  close socket := effect around [.closed socket]

/-- The trace after a run, whether it succeeded or failed. -/
def after : EStateM.Result IO.Error (Trace α) β → Trace α
  | .ok _ t => t
  | .error _ t => t

/-! ## Running on one socket -/

/-- `x`, started after `events`, opens no socket and only adds to the log: what was done by
    then satisfies `ok` with the value if it succeeds, and `failed` if it fails. -/
def Runs (x : TraceM α β) (events : List (Event α)) (failed : List (Event α) → Prop)
    (ok : β → List (Event α) → Prop) : Prop :=
  ∀ t base, t.log = base ++ events →
    match x t with
    | .ok value t' => t'.sockets = t.sockets ∧ ∃ now, t'.log = base ++ now ∧ ok value now
    | .error _ t' => t'.sockets = t.sockets ∧ ∃ now, t'.log = base ++ now ∧ failed now

theorem bind_run (x : TraceM α β) (f : β → TraceM α γ) (t : Trace α) :
    (x >>= f) t = match x t with
      | .ok value t₁ => f value t₁
      | .error error t₁ => .error error t₁ := by
  show EStateM.bind x f t = _
  unfold EStateM.bind
  cases x t <;> rfl

theorem Runs.bind {x : TraceM α β} {f : β → TraceM α γ} {events : List (Event α)}
    {failed : List (Event α) → Prop} {ok : β → List (Event α) → Prop} {done : γ → List (Event α) → Prop}
    (first : Runs x events failed ok) (next : ∀ value now, ok value now → Runs (f value) now failed done) :
    Runs (x >>= f) events failed done := by
  intro t base start
  have first := first t base start
  rw [bind_run]
  cases h : x t with
  | error error t₁ => rw [h] at first; exact first
  | ok value t₁ =>
    rw [h] at first
    obtain ⟨sockets, now, log, holds⟩ := first
    have next := next value now holds t₁ base log
    simp only
    cases h' : f value t₁ with
    | error error t₂ => rw [h'] at next; exact ⟨next.1.trans sockets, next.2⟩
    | ok result t₂ => rw [h'] at next; exact ⟨next.1.trans sockets, next.2⟩

theorem Runs.pure {value : β} {events : List (Event α)} {failed : List (Event α) → Prop}
    {ok : β → List (Event α) → Prop} (holds : ok value events) : Runs (Pure.pure value) events failed ok :=
  fun _ _ start => ⟨rfl, events, start, holds⟩

theorem Runs.effect {around : Surroundings} {more events : List (Event α)} {failed : List (Event α) → Prop}
    (stop : failed (events ++ more)) :
    Runs (ConnectSetup.effect around more) events failed fun _ now => now = events ++ more := by
  intro t base start
  unfold ConnectSetup.effect
  cases around.fault t.clock with
  | none => exact ⟨rfl, events ++ more, by simp only [start, List.append_assoc], rfl⟩
  | some error => exact ⟨rfl, events ++ more, by simp only [start, List.append_assoc], stop⟩

theorem Runs.deliver {around : Surroundings} {event : ByteArray → Event α} {events : List (Event α)}
    {failed : List (Event α) → Prop} (stop : failed events) :
    Runs (ConnectSetup.deliver around event) events failed fun bytes now => now = events ++ [event bytes] := by
  intro t base start
  unfold ConnectSetup.deliver
  cases around.incoming t.clock with
  | error error => exact ⟨rfl, _, start, stop⟩
  | ok bytes => exact ⟨rfl, _, by simp only [start, List.append_assoc], rfl⟩

theorem Runs.orThrow {result : Except IO.Error β} {events : List (Event α)} {failed : List (Event α) → Prop}
    (stop : failed events) :
    Runs (Exchange.orThrow result : TraceM α β) events failed fun value now => result = .ok value ∧ now = events := by
  intro t base start
  cases result with
  | error error => exact ⟨rfl, _, start, stop⟩
  | ok value => exact ⟨rfl, _, start, rfl, rfl⟩

theorem mapError_ok {result : Except ε β} {f : ε → ε'} {value : β} (h : result.mapError f = .ok value) :
    result = .ok value := by
  cases result with
  | error error => cases h
  | ok other => cases h; rfl

theorem Runs.orProtocol {ε : Type} [Repr ε] {result : Except ε β} {events : List (Event α)}
    {failed : List (Event α) → Prop} (stop : failed events) :
    Runs (ConnectSetup.orProtocol result : TraceM α β) events failed
      fun value now => result = .ok value ∧ now = events := by
  intro t base start
  cases result with
  | error error => exact ⟨rfl, _, start, stop⟩
  | ok value => exact ⟨rfl, _, start, rfl, rfl⟩

/-- When `x` fails, `closing` closes the socket after what `x` did, whether closing works or not. -/
theorem Runs.closing {around : Surroundings} {x : TraceM α β} {socket : Nat} {events : List (Event α)}
    {failed : List (Event α) → Prop} {ok : β → List (Event α) → Prop} (runs : Runs x events failed ok) :
    Runs (ConnectSetup.closing (recordingDial around) socket x) events
      (fun now => ∃ steps, failed steps ∧ now = steps ++ [.closed socket]) ok := by
  intro t base start
  have runs := runs t base start
  have run : ConnectSetup.closing (recordingDial around) socket x t = match x t with
      | .ok value t₁ => .ok value t₁
      | .error error t₁ =>
        (do (recordingDial around).close socket; throw error : TraceM α β) t₁ := by
    show EStateM.tryCatch x _ t = _
    unfold EStateM.tryCatch
    cases x t <;> rfl
  rw [run]
  cases h : x t with
  | ok value t₁ => rw [h] at runs; exact runs
  | error error t₁ =>
    rw [h] at runs
    obtain ⟨sockets, now, log, holds⟩ := runs
    simp only
    rw [bind_run]
    simp only [recordingDial, ConnectSetup.effect]
    cases around.fault t₁.clock <;>
      exact ⟨sockets, _, by simp only [log, List.append_assoc], now, holds, rfl⟩

/-! ## The COTP connection -/

section
variable (request : COTP.ConnectionRequest) (route : Option Routing.Target)

/-- The PLC confirmed the connection request on `connection.socket`, connected to `address`;
    `steps` is all that happened on it since it was opened. -/
def Confirmed (address : α) (connection : Connected Nat) (steps : List (Event α)) : Prop :=
  ∃ frame reply confirmation,
    TPKT.encode { payload := connectionRequestBytes request route } = .ok frame ∧
    COTP.decodeConnectionConfirm reply = .ok confirmation ∧
    COTP.negotiatedTpduSizeExponent request confirmation = .ok connection.tpduSizeExponent ∧
    connection.localReference = request.sourceReference ∧
    connection.remoteReference = confirmation.sourceReference ∧
    steps = [.connecting connection.socket address, .sent connection.socket frame, .frame connection.socket reply]

/-- What an attempt that fails did on its socket before closing it: the first of the steps
    of `Confirmed`, whatever the reply. -/
def Interrupted (address : α) (socket : Nat) (steps : List (Event α)) : Prop :=
  steps <+: [.connecting socket address] ∨
  ∃ frame reply, TPKT.encode { payload := connectionRequestBytes request route } = .ok frame ∧
    steps <+: [.connecting socket address, .sent socket frame, .frame socket reply]

theorem confirm_runs (around : Surroundings) (deadline : Option Nat) (address : α) (socket : Nat) :
    Runs (confirm (recordingDial around) request route deadline address socket) []
      (Interrupted request route address socket)
      fun connection steps => connection.socket = socket ∧ Confirmed request route address connection steps := by
  unfold confirm
  refine Runs.bind (Runs.effect (.inl (List.prefix_refl _))) fun _ now same => ?_
  subst same
  refine Runs.bind (Runs.orProtocol (.inl (List.prefix_refl _))) fun frame now ⟨made, same⟩ => ?_
  subst same
  refine Runs.bind (Runs.effect (.inr ⟨frame, .empty, made, _, rfl⟩)) fun _ now same => ?_
  subst same
  refine Runs.bind (Runs.deliver (.inr ⟨frame, .empty, made, _, rfl⟩)) fun reply now same => ?_
  subst same
  have stop : Interrupted request route address socket
      ([] ++ [.connecting socket address] ++ [.sent socket frame] ++ [.frame socket reply]) :=
    .inr ⟨frame, reply, made, List.prefix_refl _⟩
  refine Runs.bind (Runs.orProtocol stop) fun confirmation now ⟨confirmed, same⟩ => ?_
  subst same
  refine Runs.bind (Runs.orProtocol stop) fun exponent now ⟨agreed, same⟩ => ?_
  subst same
  refine Runs.bind (Runs.effect (by rw [List.append_nil]; exact stop)) fun _ now same => ?_
  subst same
  exact Runs.pure ⟨rfl, frame, reply, confirmation, made, confirmed, agreed, rfl, rfl, rfl⟩

/-- Attempts at `addresses`, in order, that all failed: each opened at most one socket, the
    next number, and closed it. -/
inductive Failures : (sockets sockets' : Nat) → List α → List (Event α) → Prop
  | nil (sockets : Nat) : Failures sockets sockets [] []
  | unopened {sockets sockets' : Nat} {address : α} {rest : List α} {events : List (Event α)} :
      Failures sockets sockets' rest events → Failures sockets sockets' (address :: rest) events
  | opened {sockets sockets' : Nat} {address : α} {rest : List α} {steps events : List (Event α)} :
      Interrupted request route address sockets steps → Failures (sockets + 1) sockets' rest events →
      Failures sockets sockets' (address :: rest)
        (.opened sockets :: steps ++ .closed sockets :: events)

theorem create_run (around : Surroundings) (t : Trace α) :
    (recordingDial around).create t = match around.fault t.clock with
      | some error => .error error { t with clock := t.clock + 1 }
      | none => .ok t.sockets
          { sockets := t.sockets + 1, clock := t.clock + 1, log := t.log ++ [.opened t.sockets] } := rfl

theorem connectAddress_run (around : Surroundings) (deadline : Option Nat) (address : α) (t : Trace α) :
    match connectAddress (recordingDial around) request route deadline address t with
    | .ok connection t' => connection.socket = t.sockets ∧ t'.sockets = t.sockets + 1 ∧
        ∃ steps, Confirmed request route address connection steps ∧
          t'.log = t.log ++ .opened t.sockets :: steps
    | .error _ t' => (t'.sockets = t.sockets ∧ t'.log = t.log) ∨
        (t'.sockets = t.sockets + 1 ∧ ∃ steps, Interrupted request route address t.sockets steps ∧
          t'.log = t.log ++ .opened t.sockets :: steps ++ [.closed t.sockets]) := by
  unfold connectAddress
  rw [bind_run, show (recordingDial around).checkDeadline deadline t = effect around [] t from rfl]
  unfold effect
  cases around.fault t.clock with
  | some error => exact .inl ⟨rfl, List.append_nil _⟩
  | none =>
    simp only [List.append_nil]
    rw [bind_run, create_run]
    simp only
    cases around.fault (t.clock + 1) with
    | some error => exact .inl ⟨rfl, rfl⟩
    | none =>
      simp only
      have runs := (confirm_runs request route around deadline address t.sockets).closing
        (around := around) (socket := t.sockets)
        { sockets := t.sockets + 1, clock := t.clock + 1 + 1, log := t.log ++ [.opened t.sockets] }
        (t.log ++ [.opened t.sockets]) (List.append_nil _).symm
      split at runs
      · rename_i connection t' h
        rw [h]
        obtain ⟨sockets, steps, log, same, confirmed⟩ := runs
        exact ⟨same, sockets, steps, confirmed, by rw [log, List.append_assoc]; rfl⟩
      · rename_i error t' h
        rw [h]
        obtain ⟨sockets, _, log, steps, stopped, rfl⟩ := runs
        exact .inr ⟨sockets, steps, stopped, by rw [log]; simp⟩

theorem tryCatch_run (x : TraceM α β) (handle : IO.Error → TraceM α β) (t : Trace α) :
    tryCatch x handle t = match x t with
      | .ok value t₁ => .ok value t₁
      | .error error t₁ => handle error t₁ := by
  show EStateM.tryCatch x handle t = _
  unfold EStateM.tryCatch
  cases x t <;> rfl

/-- What trying `addresses` did: some first ones failed, and either the next one took the
    connection, or it stopped there. -/
theorem connectAddresses_run (around : Surroundings) (deadline : Option Nat) (addresses : List α) (t : Trace α) :
    match connectAddresses (recordingDial around) request route deadline addresses t with
    | .ok connection t' => ∃ before address rest events steps,
        addresses = before ++ address :: rest ∧
        Failures request route t.sockets connection.socket before events ∧
        t'.sockets = connection.socket + 1 ∧
        Confirmed request route address connection steps ∧
        t'.log = t.log ++ events ++ .opened connection.socket :: steps
    | .error _ t' => ∃ before rest events, addresses = before ++ rest ∧
        Failures request route t.sockets t'.sockets before events ∧ t'.log = t.log ++ events := by
  induction addresses generalizing t with
  | nil => exact ⟨[], [], [], rfl, .nil _, (List.append_nil _).symm⟩
  | cons address rest ih =>
    unfold connectAddresses
    rw [tryCatch_run]
    have once := connectAddress_run request route around deadline address t
    cases h : connectAddress (recordingDial around) request route deadline address t with
    | ok connection t₁ =>
      rw [h] at once
      obtain ⟨socket, sockets, steps, confirmed, log⟩ := once
      simp only
      refine ⟨[], address, rest, [], steps, rfl, socket ▸ .nil _, by rw [sockets, socket], confirmed, ?_⟩
      rw [log, List.append_nil, socket]
    | error error t₁ =>
      rw [h] at once
      simp only
      by_cases stop : (rest.isEmpty || !isRetryableClientError error) = true
      · rw [ite_eq_left stop]
        rcases once with ⟨sockets, log⟩ | ⟨sockets, steps, stopped, log⟩
        · exact ⟨[address], rest, [], rfl, by simpa only [throw, throwThe, sockets] using .unopened (.nil _),
            by rw [List.append_nil]; exact log⟩
        · refine ⟨[address], rest, _, rfl, .opened stopped ?_, by simpa using log⟩
          show Failures request route _ t₁.sockets _ _
          rw [sockets]; exact .nil _
      · rw [ite_eq_right stop]
        have later := ih t₁
        cases h' : connectAddresses (recordingDial around) request route deadline rest t₁ with
        | ok connection t₂ =>
          rw [h'] at later
          obtain ⟨before, next, others, events, steps, same, failures, sockets', confirmed, log'⟩ := later
          rcases once with ⟨sockets, log⟩ | ⟨sockets, more, stopped, log⟩
          · exact ⟨address :: before, next, others, events, steps, by rw [same]; rfl,
              .unopened (sockets ▸ failures), sockets', confirmed, by rw [log', log]⟩
          · exact ⟨address :: before, next, others, _, steps, by rw [same]; rfl,
              .opened stopped (sockets ▸ failures), sockets', confirmed, by rw [log', log]; simp⟩
        | error error' t₂ =>
          rw [h'] at later
          obtain ⟨before, others, events, same, failures, log'⟩ := later
          rcases once with ⟨sockets, log⟩ | ⟨sockets, more, stopped, log⟩
          · exact ⟨address :: before, others, events, by rw [same]; rfl,
              .unopened (sockets ▸ failures), by rw [log', log]⟩
          · exact ⟨address :: before, others, _, by rw [same]; rfl,
              .opened stopped (sockets ▸ failures), by rw [log', log]; simp⟩

/-! ## The S7 setup -/

/-- `frame` is the TPKT frame of the setup request. -/
def SetupFrame (frame : ByteArray) : Prop :=
  ∃ bytes, S7.encodeSetupCommunication setupReference = .ok bytes ∧
    TPKT.encode { payload := COTP.encodeData { payload := bytes } } = .ok frame

/-- The PLC answered the setup request with `setup`, on a connection with TPDUs of
    `2 ^ exponent` bytes, and an S7 PDU of the agreed length fits one. -/
def Negotiated (socket : Nat) (exponent : UInt8) (setup : S7.SetupCommunication) (steps : List (Event α)) : Prop :=
  ∃ frame reply response, SetupFrame frame ∧
    S7.decodeResponse reply = .ok response ∧
    S7.decodeSetupCommunication setupReference response = .ok setup ∧
    3 + setup.pduLength.toNat ≤ COTP.tpduSize exponent ∧
    steps = [.sent socket frame, .data socket reply]

/-- What a setup that fails did before the socket is closed. -/
def SetupInterrupted (socket : Nat) (steps : List (Event α)) : Prop :=
  steps = [] ∨ ∃ frame reply, SetupFrame frame ∧ steps <+: [.sent socket frame, .data socket reply]

theorem negotiate_runs (around : Surroundings) (deadline : Option Nat) (connection : Connected Nat) :
    Runs (α := α) (negotiate (recordingDial around) deadline connection) []
      (SetupInterrupted connection.socket)
      (Negotiated connection.socket connection.tpduSizeExponent) := by
  unfold negotiate
  refine Runs.bind (Runs.orThrow (.inl rfl)) fun bytes now ⟨asked, same⟩ => ?_
  subst same
  refine Runs.bind (ok := fun _ now => now = []) ?_ fun setupDeadline now same => ?_
  · exact Runs.bind (Runs.effect (.inl rfl)) fun _ now same => Runs.pure same
  subst same
  refine Runs.bind (Runs.orProtocol (.inl rfl)) fun frame now ⟨made, same⟩ => ?_
  subst same
  have frame_ok : SetupFrame frame := ⟨bytes, mapError_ok asked, made⟩
  refine Runs.bind (Runs.effect (.inr ⟨frame, .empty, frame_ok, _, rfl⟩)) fun _ now same => ?_
  subst same
  refine Runs.bind (Runs.deliver (.inr ⟨frame, .empty, frame_ok, _, rfl⟩)) fun reply now same => ?_
  subst same
  have stop : SetupInterrupted connection.socket
      ([] ++ [.sent connection.socket frame] ++ [.data connection.socket reply] : List (Event α)) :=
    .inr ⟨frame, reply, frame_ok, List.prefix_refl _⟩
  refine Runs.bind (Runs.orProtocol stop) fun response now ⟨read, same⟩ => ?_
  subst same
  refine Runs.bind (Runs.orThrow stop) fun setup now ⟨answered, same⟩ => ?_
  subst same
  refine Runs.bind (Runs.orProtocol stop) fun _ now ⟨fits, same⟩ => ?_
  subst same
  refine Runs.bind (Runs.effect (by rw [List.append_nil]; exact stop)) fun _ now same => ?_
  subst same
  exact Runs.pure ⟨frame, reply, response, frame_ok, read, mapError_ok answered,
    COTP.validateDataPayloadBudget_fits _ _ fits, rfl⟩

/-! ## The whole setup -/

/-- What a setup that fails did: attempts that all failed, and at most one more address
    that confirmed the connection but not the setup, closed again. -/
def Abandoned (sockets : Nat) (addresses : List α) (events : List (Event α)) : Prop :=
  ∃ before rest failed last sockets', addresses = before ++ rest ∧
    Failures request route sockets sockets' before failed ∧ events = failed ++ last ∧
    (last = [] ∨ ∃ address others connection steps more, rest = address :: others ∧
      connection.socket = sockets' ∧ Confirmed request route address connection steps ∧
      SetupInterrupted sockets' more ∧ last = .opened sockets' :: steps ++ more ++ [.closed sockets'])

/-- What a setup that succeeds did: attempts that all failed, then `connection`, on a socket
    of its own, to the next address. -/
def Established (sockets : Nat) (addresses : List α) (connection : Connected Nat) (setup : S7.SetupCommunication)
    (events : List (Event α)) : Prop :=
  ∃ before address rest failed steps more, addresses = before ++ address :: rest ∧
    Failures request route sockets connection.socket before failed ∧
    Confirmed request route address connection steps ∧
    Negotiated connection.socket connection.tpduSizeExponent setup more ∧
    events = failed ++ .opened connection.socket :: steps ++ more

theorem establish_run (around : Surroundings) (deadline : Option Nat) (addresses : List α) (t : Trace α) :
    match establish (recordingDial around) request route deadline addresses t with
    | .ok (connection, setup) t' => ∃ events, t'.log = t.log ++ events ∧
        Established request route t.sockets addresses connection setup events
    | .error _ t' => ∃ events, t'.log = t.log ++ events ∧
        Abandoned request route t.sockets addresses events := by
  unfold establish
  rw [bind_run]
  have first := connectAddresses_run request route around deadline addresses t
  cases h : connectAddresses (recordingDial around) request route deadline addresses t with
  | error error t₁ =>
    rw [h] at first
    obtain ⟨before, rest, events, same, failures, log⟩ := first
    exact ⟨events, log, before, rest, events, [], _, same, failures, (List.append_nil _).symm, .inl rfl⟩
  | ok connection t₁ =>
    rw [h] at first
    obtain ⟨before, address, rest, events, steps, same, failures, -, confirmed, log⟩ := first
    simp only
    rw [bind_run]
    have runs := (negotiate_runs around deadline connection).closing (around := around)
      (socket := connection.socket) t₁ t₁.log (List.append_nil _).symm
    cases h' : closing (recordingDial around) connection.socket (negotiate (recordingDial around) deadline connection)
        t₁ with
    | ok setup t₂ =>
      rw [h'] at runs
      obtain ⟨-, more, log', negotiated⟩ := runs
      exact ⟨_, by rw [log', log]; simp only [List.append_assoc]; rfl,
        before, address, rest, events, steps, more, same, failures, confirmed, negotiated, by simp⟩
    | error error t₂ =>
      rw [h'] at runs
      obtain ⟨-, _, log', more, stopped, rfl⟩ := runs
      exact ⟨_, by rw [log', log]; simp only [List.append_assoc]; rfl,
        before, address :: rest, events, _, _, same, failures, by simp,
        .inr ⟨address, rest, connection, steps, more, rfl, rfl, confirmed, stopped, rfl⟩⟩

/-- **A connection that is returned was confirmed and negotiated, on a socket of its own**,
    by exactly the steps of `Established`, and nothing else was done but the failed
    attempts before it. -/
theorem establish_ok {around : Surroundings} {deadline : Option Nat} {addresses : List α} {t t' : Trace α}
    {connection : Connected Nat} {setup : S7.SetupCommunication}
    (h : establish (recordingDial around) request route deadline addresses t = .ok (connection, setup) t') :
    ∃ events, t'.log = t.log ++ events ∧
      Established request route t.sockets addresses connection setup events := by
  have := establish_run request route around deadline addresses t
  rw [h] at this
  exact this

theorem establish_error {around : Surroundings} {deadline : Option Nat} {addresses : List α} {t t' : Trace α}
    {error : IO.Error} (h : establish (recordingDial around) request route deadline addresses t = .error error t') :
    ∃ events, t'.log = t.log ++ events ∧ Abandoned request route t.sockets addresses events := by
  have := establish_run request route around deadline addresses t
  rw [h] at this
  exact this

/-! ## What stays open -/

/-- `steps` neither opens nor closes a socket. -/
def Plain (steps : List (Event α)) : Prop :=
  ∀ socket, .opened socket ∉ steps ∧ .closed socket ∉ steps

theorem Plain.sub {steps whole : List (Event α)} (part : steps <+: whole) (plain : Plain whole) : Plain steps :=
  fun socket => ⟨fun h => (plain socket).1 (part.subset h), fun h => (plain socket).2 (part.subset h)⟩

theorem Confirmed.plain {address : α} {connection : Connected Nat} {steps : List (Event α)}
    (h : Confirmed request route address connection steps) : Plain steps := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h
  intro socket; simp

theorem Interrupted.plain {address : α} {socket : Nat} {steps : List (Event α)}
    (h : Interrupted request route address socket steps) : Plain steps := by
  rcases h with part | ⟨_, _, _, part⟩ <;> exact Plain.sub part fun socket => by simp

theorem SetupInterrupted.plain {socket : Nat} {steps : List (Event α)} (h : SetupInterrupted socket steps) :
    Plain steps := by
  rcases h with rfl | ⟨_, _, _, part⟩
  · intro socket; simp
  · exact Plain.sub part fun socket => by simp

theorem Negotiated.plain {socket : Nat} {exponent : UInt8} {setup : S7.SetupCommunication} {steps : List (Event α)}
    (h : Negotiated socket exponent setup steps) : Plain steps := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h
  intro socket; simp

theorem Failures.closes {sockets sockets' : Nat} {addresses : List α} {events : List (Event α)}
    (h : Failures request route sockets sockets' addresses events) :
    sockets ≤ sockets' ∧ (∀ socket, .opened socket ∈ events → .closed socket ∈ events) ∧
      ∀ socket, .closed socket ∈ events → socket < sockets' := by
  induction h with
  | nil => simp
  | unopened _ ih => exact ih
  | @opened sockets sockets' address rest steps events stopped _ ih =>
    have plain := Interrupted.plain request route stopped
    obtain ⟨more, closes, below⟩ := ih
    refine ⟨by omega, fun socket opened => ?_, fun socket closed => ?_⟩
    · simp only [List.cons_append, List.mem_cons, List.mem_append, Event.opened.injEq, reduceCtorEq, false_or,
        (plain socket).1] at opened
      simp only [List.cons_append, List.mem_cons, List.mem_append, Event.closed.injEq, reduceCtorEq, false_or]
      exact .inr (opened.imp id (closes socket))
    · simp only [List.cons_append, List.mem_cons, List.mem_append, Event.closed.injEq, reduceCtorEq, false_or,
        (plain socket).2] at closed
      rcases closed with rfl | closed
      · omega
      · exact below socket closed

/-- **Nothing is left open**: every socket that was opened is closed again, except the one
    of the connection that is returned, and that one is not closed. -/
theorem establish_closes (around : Surroundings) (deadline : Option Nat) (addresses : List α) (t : Trace α) :
    match establish (recordingDial around) request route deadline addresses t with
    | .ok (connection, _) t' => ∃ events, t'.log = t.log ++ events ∧ .opened connection.socket ∈ events ∧
        .closed connection.socket ∉ events ∧
        ∀ socket, .opened socket ∈ events → socket = connection.socket ∨ .closed socket ∈ events
    | .error _ t' => ∃ events, t'.log = t.log ++ events ∧
        ∀ socket, .opened socket ∈ events → .closed socket ∈ events := by
  have run := establish_run request route around deadline addresses t
  split at run
  · rename_i connection setup t' h
    obtain ⟨events, log, before, address, rest, failed, steps, more, -, failures, confirmed, negotiated, rfl⟩ := run
    obtain ⟨-, closes, below⟩ := Failures.closes request route failures
    have plain := Confirmed.plain request route confirmed
    have plain' := negotiated.plain
    refine ⟨_, log, by simp, fun closed => ?_, fun socket opened => ?_⟩
    · simp only [List.mem_append, List.mem_cons, reduceCtorEq, (plain _).2, (plain' _).2, or_false] at closed
      exact Nat.lt_irrefl _ (below _ closed)
    · simp only [List.mem_append, List.mem_cons, Event.opened.injEq, (plain _).1, (plain' _).1, or_false] at opened
      rcases opened with opened | same
      · exact .inr (by simp [closes socket opened])
      · exact .inl same
  · rename_i error t' h
    obtain ⟨events, log, before, rest, failed, last, sockets', -, failures, rfl, ending⟩ := run
    obtain ⟨-, closes, -⟩ := Failures.closes request route failures
    refine ⟨_, log, fun socket opened => ?_⟩
    rcases ending with rfl | ⟨address, others, connection, steps, more, -, -, confirmed, stopped, rfl⟩
    · simpa using closes socket (by simpa using opened)
    · simp only [List.mem_append, List.mem_cons, Event.opened.injEq, (Confirmed.plain request route confirmed _).1,
        (stopped.plain _).1, reduceCtorEq, or_false, List.not_mem_nil] at opened
      rcases opened with opened | rfl
      · simp [closes socket opened]
      · simp

/-! ## What is sent -/

/-- The bytes sent on one socket, in order. -/
def sentOn (socket : Nat) (events : List (Event α)) : List ByteArray :=
  events.filterMap fun
    | .sent other bytes => if other = socket then some bytes else none
    | _ => none

theorem sentOn_append (socket : Nat) (a b : List (Event α)) :
    sentOn socket (a ++ b) = sentOn socket a ++ sentOn socket b := List.filterMap_append

/-- Nothing, the connection request, or the connection request and then the setup request. -/
def SetupOnly (frames : List ByteArray) : Prop :=
  frames = [] ∨ ∃ frame, TPKT.encode { payload := connectionRequestBytes request route } = .ok frame ∧
    (frames = [frame] ∨ ∃ setup, SetupFrame setup ∧ frames = [frame, setup])

theorem Interrupted.sent {address : α} {socket : Nat} {steps : List (Event α)}
    (h : Interrupted request route address socket steps) (other : Nat) :
    if other = socket then SetupOnly request route (sentOn other steps) else sentOn other steps = [] := by
  rcases h with part | ⟨frame, reply, made, part⟩
  all_goals
    simp only [List.prefix_cons_iff, List.prefix_nil] at part
    split
    · rename_i same
      subst same
      rcases part with rfl | ⟨_, rfl, part⟩
      · exact .inl rfl
      try rcases part with rfl | ⟨_, rfl, part⟩
      all_goals try rcases part with rfl | ⟨_, rfl, part⟩
      all_goals subst_vars
      all_goals first
        | exact .inl rfl
        | exact .inr ⟨frame, made, .inl (by simp [sentOn])⟩
    · rename_i differ
      rcases part with rfl | ⟨_, rfl, part⟩
      · rfl
      try rcases part with rfl | ⟨_, rfl, part⟩
      all_goals try rcases part with rfl | ⟨_, rfl, part⟩
      all_goals subst_vars
      all_goals simp [sentOn, Ne.symm differ]

theorem Confirmed.sent {address : α} {connection : Connected Nat} {steps : List (Event α)}
    (h : Confirmed request route address connection steps) (other : Nat) :
    if other = connection.socket then
      ∃ frame, TPKT.encode { payload := connectionRequestBytes request route } = .ok frame ∧
        sentOn other steps = [frame]
    else sentOn other steps = [] := by
  obtain ⟨frame, _, _, made, _, _, _, _, rfl⟩ := h
  split
  · rename_i same; subst same; exact ⟨frame, made, by simp [sentOn]⟩
  · rename_i differ; simp [sentOn, Ne.symm differ]

theorem SetupInterrupted.sent {socket : Nat} {steps : List (Event α)} (h : SetupInterrupted socket steps)
    (other : Nat) :
    sentOn other steps = [] ∨ other = socket ∧ ∃ setup, SetupFrame setup ∧ sentOn other steps = [setup] := by
  rcases h with rfl | ⟨frame, reply, made, part⟩
  · exact .inl rfl
  · simp only [List.prefix_cons_iff, List.prefix_nil] at part
    by_cases same : other = socket
    · subst same
      rcases part with rfl | ⟨_, rfl, rfl | ⟨_, rfl, rfl⟩⟩
      · exact .inl rfl
      · exact .inr ⟨rfl, frame, made, by simp [sentOn]⟩
      · exact .inr ⟨rfl, frame, made, by simp [sentOn]⟩
    · rcases part with rfl | ⟨_, rfl, rfl | ⟨_, rfl, rfl⟩⟩ <;> exact .inl (by simp [sentOn, Ne.symm same])

theorem Failures.sent {sockets sockets' : Nat} {addresses : List α} {events : List (Event α)}
    (h : Failures request route sockets sockets' addresses events) (other : Nat) :
    SetupOnly request route (sentOn other events) ∧
      ((other < sockets ∨ sockets' ≤ other) → sentOn other events = []) := by
  induction h with
  | nil => exact ⟨.inl rfl, fun _ => rfl⟩
  | unopened _ ih => exact ih
  | @opened sockets sockets' address rest steps events stopped failures ih =>
    have more := (Failures.closes request route failures).1
    have here := Interrupted.sent request route stopped other
    have split : sentOn other (.opened sockets :: steps ++ .closed sockets :: events) =
        sentOn other steps ++ sentOn other events := by rw [sentOn_append]; rfl
    rw [split]
    split at here
    · rename_i same
      rw [ih.2 (.inl (by omega)), List.append_nil]
      exact ⟨here, fun outside => by omega⟩
    · rename_i differ
      rw [here, List.nil_append]
      exact ⟨ih.1, fun outside => ih.2 (by omega)⟩

/-- **Only the two setup requests are ever sent**: whatever the network does, a socket
    carries nothing, the connection request, or that and then the S7 setup request. -/
theorem establish_sends (around : Surroundings) (deadline : Option Nat) (addresses : List α) (t : Trace α) :
    ∃ events, (after (establish (recordingDial around) request route deadline addresses t)).log = t.log ++ events ∧
      ∀ socket, SetupOnly request route (sentOn socket events) := by
  have run := establish_run request route around deadline addresses t
  have ending : ∀ {before : List α} {failed : List (Event α)} {address : α} {connection : Connected Nat}
      {steps more : List (Event α)}, Failures request route t.sockets connection.socket before failed →
      Confirmed request route address connection steps →
      (∀ other, sentOn other more = [] ∨
        other = connection.socket ∧ ∃ setup, SetupFrame setup ∧ sentOn other more = [setup]) →
      ∀ other, SetupOnly request route (sentOn other failed ++ (sentOn other steps ++ sentOn other more)) := by
    intro before failed address connection steps more failures confirmed later other
    have earlier := Failures.sent request route failures other
    have here := Confirmed.sent request route confirmed other
    split at here
    · rename_i same
      obtain ⟨frame, made, here⟩ := here
      rw [earlier.2 (.inr (by omega)), here]
      rcases later other with none | ⟨-, setup, asked, one⟩
      · rw [none]; exact .inr ⟨frame, made, .inl rfl⟩
      · rw [one]; exact .inr ⟨frame, made, .inr ⟨setup, asked, rfl⟩⟩
    · rename_i differ
      rcases later other with none | ⟨same, -⟩
      · rw [here, none]; simpa using earlier.1
      · exact absurd same differ
  split at run
  · rename_i connection setup t' h
    obtain ⟨events, log, before, address, rest, failed, steps, more, -, failures, confirmed, negotiated, rfl⟩ := run
    refine ⟨_, by rw [h]; exact log, fun other => ?_⟩
    have split : sentOn other (failed ++ .opened connection.socket :: steps ++ more) =
        sentOn other failed ++ (sentOn other steps ++ sentOn other more) := by
      rw [sentOn_append, sentOn_append, List.append_assoc]; rfl
    rw [split]
    obtain ⟨frame, reply, _, made, _, _, _, rfl⟩ := negotiated
    exact ending failures confirmed
      (SetupInterrupted.sent (.inr ⟨frame, reply, made, List.prefix_refl _⟩)) other
  · rename_i error t' h
    obtain ⟨events, log, before, rest, failed, last, sockets', -, failures, rfl, final⟩ := run
    refine ⟨_, by rw [h]; exact log, fun other => ?_⟩
    rcases final with rfl | ⟨address, others, connection, steps, more, -, rfl, confirmed, stopped, rfl⟩
    · rw [List.append_nil]; exact (Failures.sent request route failures other).1
    · have split : sentOn other
          (failed ++ (.opened connection.socket :: steps ++ more ++ [.closed connection.socket])) =
          sentOn other failed ++ (sentOn other steps ++ sentOn other more) := by
        rw [sentOn_append, sentOn_append, sentOn_append]
        show _ ++ (_ ++ _ ++ []) = _
        rw [List.append_nil]; rfl
      rw [split]
      exact ending failures confirmed stopped.sent other

end

end LeanS7.ConnectSetup
