import LeanS7.Exchange

/-!
# What one request of the client sends, and which reply it takes

`Client` runs every request with `Exchange.exchange` on its socket. Here the same code
runs on a recording link (`recordingLink`) whose surroundings are arbitrary: any PDU, or
any error, at every receive, and an error at any send, deadline check, reconnect or close.
For all of them:

* `exchange_sends` — only the request itself is sent, at most once more than the retries.
* `exchange_sends_once` — a request that may change something is sent at most once, unless
  the caller allowed such retries, whatever fails and whenever it fails.
* `exchange_ok` — a request that succeeds returns what its `interpret` makes of one PDU that
  carries its reference and was received after its last send, on the same connection, with
  nothing between but at most `maxStale` PDUs that carry another reference.
* `exchange_error` — a request that fails leaves the client disconnected, so no later
  request can take a late reply for its own.

A send that fails is recorded as sent, since the bytes may have left. What is not covered:
the socket behind the link (`Transport`), and that a new connection delivers nothing sent
on the old one, which is TCP's.
-/

namespace LeanS7.Exchange

inductive Event where
  | sent (bytes : ByteArray)
  | received (bytes : ByteArray)
  | reconnected
  | closed

/-- Whether there is a live connection, how many effects ran, and what was done. -/
structure Trace where
  up : Bool
  clock : Nat
  log : List Event

abbrev TraceM := EStateM IO.Error Trace

/-- What happens around the client at each effect, chosen freely. -/
structure Surroundings where
  fault : Nat → Option IO.Error
  incoming : Nat → Except IO.Error ByteArray
  closed : Nat → Bool
  deadline : Option Nat

/-- An effect that leaves `up` and records `events`, then fails if the surroundings say so. -/
def effect (around : Surroundings) (up : Bool) (events : List Event) (t : Trace) :
    EStateM.Result IO.Error Trace Unit :=
  let next : Trace := { up, clock := t.clock + 1, log := t.log ++ events }
  match around.fault t.clock with
  | some error => .error error next
  | none => .ok () next

def recordingLink (around : Surroundings) : Link TraceM Unit where
  checkDeadline := fun t => effect around t.up [] t
  isConnected := fun t => .ok t.up t
  isClosed := fun t => .ok (around.closed t.clock) t
  current := fun t => if t.up then .ok () t else .error (ClientError.disconnected "S7 client is disconnected") t
  send _ bytes := fun t => effect around t.up [.sent bytes] t
  replyDeadline := fun t => .ok around.deadline t
  receive _ _ := fun t =>
    match around.incoming t.clock with
    | .error error => .error error { t with clock := t.clock + 1 }
    | .ok bytes => .ok bytes { t with clock := t.clock + 1, log := t.log ++ [.received bytes] }
  close := fun t => effect around false [.closed] t
  reconnect := fun t =>
    match around.fault t.clock with
    | some error => .error error { up := false, clock := t.clock + 1, log := t.log ++ [.closed] }
    | none => .ok () { up := true, clock := t.clock + 1, log := t.log ++ [.closed, .reconnected] }

/-- The trace after a run, whether it succeeded or failed. -/
def after : EStateM.Result IO.Error Trace α → Trace
  | .ok _ t => t
  | .error _ t => t

/-- The requests sent, in order. -/
def sends (log : List Event) : List ByteArray :=
  log.filterMap fun
    | .sent bytes => some bytes
    | _ => none

theorem sends_append (a b : List Event) : sends (a ++ b) = sends a ++ sends b := List.filterMap_append

theorem sends_received (list : List ByteArray) : sends (list.map .received) = [] := by
  induction list with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem bind_run (x : TraceM α) (f : α → TraceM β) (t : Trace) :
    (x >>= f) t = match x t with
      | .ok a t₁ => f a t₁
      | .error e t₁ => .error e t₁ := by
  show EStateM.bind x f t = _
  unfold EStateM.bind
  cases x t <;> rfl

/-- `x` only adds to the log, and sends nothing. -/
def Silent (x : TraceM α) : Prop :=
  ∀ t, ∃ events, (after (x t)).log = t.log ++ events ∧ sends events = []

theorem Silent.bind {x : TraceM α} {f : α → TraceM β} (first : Silent x) (next : ∀ a, Silent (f a)) :
    Silent (x >>= f) := by
  intro t
  obtain ⟨events, same, none⟩ := first t
  rw [bind_run]
  cases h : x t with
  | error e t₁ => rw [h] at same; exact ⟨events, same, none⟩
  | ok a t₁ =>
    rw [h] at same
    obtain ⟨events', same', none'⟩ := next a t₁
    exact ⟨events ++ events', by simp only [same', ← List.append_assoc]; rw [← same]; rfl,
      by rw [sends_append, none, none']; rfl⟩

theorem Silent.pure (a : α) : Silent (Pure.pure a) := fun _ => ⟨[], (List.append_nil _).symm, rfl⟩

theorem Silent.throw (e : IO.Error) : Silent (throw e : TraceM α) := fun _ => ⟨[], (List.append_nil _).symm, rfl⟩

theorem effect_log (around : Surroundings) (up : Bool) (events : List Event) (t : Trace) :
    (after (effect around up events t)).log = t.log ++ events ∧ (after (effect around up events t)).up = up := by
  unfold effect
  cases around.fault t.clock <;> exact ⟨rfl, rfl⟩

section
variable (around : Surroundings)

theorem silent_checkDeadline : Silent (recordingLink around).checkDeadline :=
  fun t => ⟨[], (effect_log around t.up [] t).1, rfl⟩

theorem silent_close : Silent (recordingLink around).close :=
  fun t => ⟨[.closed], (effect_log around false _ t).1, rfl⟩

theorem close_down (t : Trace) : (after ((recordingLink around).close t)).up = false :=
  (effect_log around false _ t).2

theorem silent_reconnect : Silent (recordingLink around).reconnect := by
  intro t
  simp only [recordingLink]
  cases around.fault t.clock
  · exact ⟨[.closed, .reconnected], rfl, rfl⟩
  · exact ⟨[.closed], rfl, rfl⟩

theorem silent_current : Silent (recordingLink around).current := by
  intro t
  refine ⟨[], ?_, rfl⟩
  simp only [recordingLink]
  split <;> exact (List.append_nil _).symm

theorem silent_receive (deadline : Option Nat) : Silent ((recordingLink around).receive () deadline) := by
  intro t
  simp only [recordingLink]
  cases around.incoming t.clock with
  | error e => exact ⟨[], (List.append_nil _).symm, rfl⟩
  | ok bytes => exact ⟨[.received bytes], rfl, rfl⟩

theorem silent_prepare (reconnect : Bool) : Silent (prepare (recordingLink around) reconnect) := by
  have rest : Silent (do (recordingLink around).checkDeadline; (recordingLink around).current : TraceM Unit) :=
    .bind (silent_checkDeadline around) fun _ => silent_current around
  unfold prepare
  refine .bind (silent_checkDeadline around) fun _ => ?_
  cases reconnect
  · exact rest
  · exact .bind (silent_reconnect around) fun _ => rest

theorem silent_awaitReply (deadline : Option Nat) (waiting : Correlation.Waiting) (fuel : Nat) :
    Silent (awaitReply (recordingLink around) () deadline waiting fuel) := by
  induction fuel generalizing waiting with
  | zero => exact .throw _
  | succ fuel ih =>
    unfold awaitReply
    refine .bind (silent_receive around deadline) fun response => ?_
    cases S7.decodePduReference response with
    | error error => exact .throw _
    | ok incoming =>
      simp only
      cases Correlation.step waiting incoming with
      | deliver => exact .pure _
      | skipStale next => exact ih next
      | tooManyStale => exact .throw _

end

theorem run_bind_ok {x : TraceM α} {f : α → TraceM β} {t t' : Trace} {b : β}
    (h : (x >>= f) t = .ok b t') : ∃ a t₁, x t = .ok a t₁ ∧ f a t₁ = .ok b t' := by
  rw [bind_run] at h
  cases hx : x t with
  | ok a t₁ => rw [hx] at h; exact ⟨a, t₁, rfl, h⟩
  | error e t₁ => rw [hx] at h; cases h

/-- Whether a PDU carries another reference than the one awaited. -/
def Stale (reference : UInt16) (bytes : ByteArray) : Prop :=
  ∃ other, S7.decodePduReference bytes = .ok other ∧ other ≠ reference

theorem awaitReply_ok {around : Surroundings} {deadline : Option Nat} {waiting : Correlation.Waiting} {fuel : Nat}
    {t t' : Trace} {raw : ByteArray}
    (h : awaitReply (recordingLink around) () deadline waiting fuel t = .ok raw t') :
    ∃ stale : List ByteArray, t'.log = t.log ++ stale.map .received ++ [.received raw] ∧
      stale.length ≤ waiting.staleAllowance ∧ (∀ bytes ∈ stale, Stale waiting.expected bytes) ∧
      S7.decodePduReference raw = .ok waiting.expected := by
  induction fuel generalizing waiting t with
  | zero => cases h
  | succ fuel ih =>
    unfold awaitReply at h
    obtain ⟨response, t₁, received, h⟩ := run_bind_ok h
    have log₁ : t₁.log = t.log ++ [.received response] := by
      simp only [recordingLink] at received
      cases hi : around.incoming t.clock with
      | error e => rw [hi] at received; cases received
      | ok bytes => rw [hi] at received; cases received; rfl
    cases hr : S7.decodePduReference response with
    | error error => simp only [hr] at h; cases h
    | ok incoming =>
      simp only [hr] at h
      cases hs : Correlation.step waiting incoming with
      | deliver =>
        simp only [hs] at h
        cases h
        have := (Correlation.step_deliver_iff _ _).mp hs
        exact ⟨[], by simpa using log₁, Nat.zero_le _, by simp, this ▸ hr⟩
      | tooManyStale => simp only [hs] at h; cases h
      | skipStale next =>
        simp only [hs] at h
        obtain ⟨expected, spent, other⟩ := Correlation.step_skip_spends_allowance _ _ _ hs
        obtain ⟨stale, log, count, all, reference⟩ := ih h
        refine ⟨response :: stale, by rw [log, log₁]; simp, by simp only [List.length_cons]; omega, ?_,
          expected ▸ reference⟩
        intro bytes member
        rcases List.mem_cons.mp member with rfl | later
        · exact ⟨incoming, hr, other⟩
        · exact expected ▸ all bytes later

/-- An action beside the exchange that neither records anything nor touches the connection. -/
def Quiet (x : TraceM Unit) : Prop := ∀ t, (after (x t)).log = t.log ∧ (after (x t)).up = t.up

theorem Quiet.silent {x : TraceM Unit} (h : Quiet x) : Silent x :=
  fun t => ⟨[], by rw [(h t).1, List.append_nil], rfl⟩

/-- `value` is what the request's `interpret` makes of one reply to it: received after the last
    send of the request, with only stale replies between, at the end of the log. -/
def Answered (request : Request TraceM α) (value : α) (log log' : List Event) : Prop :=
  ∃ (events : List Event) (stale : List ByteArray) (raw : ByteArray),
    log' = log ++ events ++ [.sent request.bytes] ++ stale.map .received ++ [.received raw] ∧
    stale.length ≤ request.maxStale ∧ (∀ bytes ∈ stale, Stale request.reference bytes) ∧
    S7.decodePduReference raw = .ok request.reference ∧ request.interpret raw = .ok value

section Exchange
variable {around : Surroundings} {request : Request TraceM α}

/-- A round trip sends the request once at most. -/
theorem roundTrip_sends (before : Quiet request.beforeSend) (t : Trace) :
    ∃ k ≤ 1, sends (after (roundTrip (recordingLink around) request () t)).log =
      sends t.log ++ List.replicate k request.bytes := by
  unfold roundTrip
  rw [bind_run]
  have quiet := before t
  cases hb : request.beforeSend t with
  | error e t₁ => rw [hb] at quiet; exact ⟨0, by omega, by simpa [after] using congrArg sends quiet.1⟩
  | ok _ t₁ =>
    rw [hb] at quiet
    have log₁ : t₁.log = t.log := quiet.1
    refine ⟨1, Nat.le_refl _, ?_⟩
    simp only
    rw [bind_run]
    have sent := (effect_log around t₁.up [.sent request.bytes] t₁).1
    change (after ((recordingLink around).send () request.bytes t₁)).log = _ at sent
    cases hs : (recordingLink around).send () request.bytes t₁ with
    | error e t₂ => rw [hs] at sent; simp only [after] at sent ⊢; rw [sent, sends_append, log₁]; rfl
    | ok _ t₂ =>
      rw [hs] at sent
      simp only [after] at sent
      simp only
      have rest : Silent (do
          let deadline ← (recordingLink around).replyDeadline
          let response ← awaitReply (recordingLink around) () deadline
            (.start request.reference request.maxStale) (request.maxStale + 1)
          orThrow (request.interpret response) : TraceM α) := by
        refine .bind (fun t => ⟨[], (List.append_nil _).symm, rfl⟩) fun deadline =>
          .bind (silent_awaitReply around deadline _ _) fun response => ?_
        cases request.interpret response with
        | ok value => exact .pure value
        | error error => exact .throw error
      obtain ⟨events, log, none⟩ := rest t₂
      rw [log, sends_append, none, sent, sends_append, log₁, List.append_nil]
      rfl

theorem roundTrip_ok (before : Quiet request.beforeSend) {t t' : Trace} {value : α}
    (h : roundTrip (recordingLink around) request () t = .ok value t') : Answered request value t.log t'.log := by
  unfold roundTrip at h
  obtain ⟨_, t₁, hb, h⟩ := run_bind_ok h
  obtain ⟨_, t₂, hs, h⟩ := run_bind_ok h
  obtain ⟨deadline, t₃, hd, h⟩ := run_bind_ok h
  obtain ⟨raw, t₄, hw, decoded⟩ := run_bind_ok h
  cases hd
  have log₁ := (before t).1
  rw [hb] at log₁
  have log₂ := (effect_log around t₁.up [.sent request.bytes] t₁).1
  change (after ((recordingLink around).send () request.bytes t₁)).log = _ at log₂
  rw [hs] at log₂
  simp only [after] at log₁ log₂
  obtain ⟨stale, log, count, all, reference⟩ := awaitReply_ok hw
  cases hv : request.interpret raw with
  | error error => rw [hv] at decoded; cases decoded
  | ok result =>
    rw [hv] at decoded
    cases decoded
    exact ⟨[], stale, raw, by rw [log, log₂, log₁]; simp, count, all, reference, hv⟩

/-- A guarded run that fails, or whose cleanup fails, leaves the client disconnected; one
    that succeeds is the run itself. Cleaning up sends nothing. -/
theorem guarded_run (x : TraceM β) (t : Trace) :
    (∃ value t', guarded (recordingLink around) x t = .ok (.ok value) t' ∧ x t = .ok value t') ∨
    ((after (guarded (recordingLink around) x t)).up = false ∧
      sends (after (guarded (recordingLink around) x t)).log = sends (after (x t)).log ∧
      ∀ value t', guarded (recordingLink around) x t ≠ .ok (.ok value) t') := by
  have unfolded : guarded (recordingLink around) x t =
      match x t with
      | .ok value t₁ => .ok (.ok value) t₁
      | .error error t₁ => (do (recordingLink around).close; pure (.error error) : TraceM (Except IO.Error β)) t₁ := by
    show EStateM.tryCatch _ _ t = _
    unfold EStateM.tryCatch
    rw [bind_run]
    cases x t <;> rfl
  cases hx : x t with
  | ok value t₁ => exact .inl ⟨value, t₁, by rw [unfolded, hx], rfl⟩
  | error error t₁ =>
    refine .inr ?_
    rw [unfolded, hx]
    simp only
    rw [bind_run]
    have down := close_down around t₁
    obtain ⟨events, log, none⟩ := silent_close around t₁
    cases hc : (recordingLink around).close t₁ with
    | error e t₂ =>
      rw [hc] at down log
      exact ⟨down, by simp only [after] at log ⊢; rw [log, sends_append, none, List.append_nil], fun _ _ h => by cases h⟩
    | ok _ t₂ =>
      rw [hc] at down log
      exact ⟨down, by simp only [after] at log ⊢; show sends t₂.log = _; rw [log, sends_append, none, List.append_nil],
        fun _ _ h => by cases h⟩

/-- What the result of an attempt that began with `log` must satisfy. -/
def AttemptOutcome (request : Request TraceM α) (log : List Event) :
    EStateM.Result IO.Error Trace (Except (IO.Error × Bool) α) → Prop
  | .ok (.ok value) t' => Answered request value log t'.log
  | .ok (.error _) t' => t'.up = false
  | .error _ t' => t'.up = false

/-- What one attempt does: it sends the request once at most, and not at all when it says
    so; a failure leaves the client disconnected; a success is an answer to the request. -/
theorem attempt_run (before : Quiet request.beforeSend) (reconnect : Bool) (t : Trace) :
    (∃ k ≤ 1, sends (after (attempt (recordingLink around) request reconnect t)).log =
      sends t.log ++ List.replicate k request.bytes) ∧
    AttemptOutcome request t.log (attempt (recordingLink around) request reconnect t) := by
  unfold attempt
  rw [bind_run]
  change (∃ k ≤ 1, sends (after ((if (reconnect || t.up) = true then ?run else ?refuse : TraceM _) t)).log = _) ∧
    AttemptOutcome request t.log ((if (reconnect || t.up) = true then ?run else ?refuse : TraceM _) t)
  split
  case isFalse closed =>
    exact ⟨⟨0, by omega, (List.append_nil _).symm⟩, by
      cases up : t.up with
      | false => exact up
      | true => exact absurd (by simp [up]) closed⟩
  case isTrue =>
    rw [bind_run]
    obtain ⟨events, log, none⟩ := silent_prepare around reconnect t
    rcases guarded_run (around := around) (prepare (recordingLink around) reconnect) t with
      ⟨connection, t₁, run, prepared⟩ | ⟨down, same, failed⟩
    · rw [prepared] at log
      simp only [after] at log
      rw [run]
      simp only
      rw [bind_run]
      obtain ⟨k, once, sent⟩ := roundTrip_sends (around := around) before t₁
      rcases guarded_run (around := around) (roundTrip (recordingLink around) request connection) t₁ with
        ⟨value, t₂, run₂, answered⟩ | ⟨down, same, failed⟩
      · rw [run₂]
        have whole : roundTrip (recordingLink around) request () t₁ = .ok value t₂ := answered
        rw [whole] at sent
        refine ⟨⟨k, once, ?_⟩, ?_⟩
        · show sends t₂.log = _
          rw [show sends t₂.log = _ from sent, log, sends_append, none, List.append_nil]
        · obtain ⟨more, stale, raw, final, rest⟩ := roundTrip_ok before whole
          exact ⟨events ++ more, stale, raw, by rw [final, log]; simp, rest⟩
      · have sent' : sends (after (guarded (recordingLink around)
            (roundTrip (recordingLink around) request connection) t₁)).log = sends t.log ++ List.replicate k request.bytes := by
          rw [same, show sends (after (roundTrip (recordingLink around) request connection t₁)).log = _ from sent,
            log, sends_append, none, List.append_nil]
        cases hg : guarded (recordingLink around) (roundTrip (recordingLink around) request connection) t₁ with
        | error e t₂ => rw [hg] at sent' down; exact ⟨⟨k, once, sent'⟩, down⟩
        | ok result t₂ =>
          rw [hg] at sent' down
          cases result with
          | ok value => exact absurd hg (failed value t₂)
          | error e => exact ⟨⟨k, once, sent'⟩, down⟩
    · have sent' : sends (after (guarded (recordingLink around)
          (prepare (recordingLink around) reconnect) t)).log = sends t.log ++ List.replicate 0 request.bytes := by
        rw [same, log, sends_append, none]; rfl
      cases hg : guarded (recordingLink around) (prepare (recordingLink around) reconnect) t with
      | error e t₂ => rw [hg] at sent' down; exact ⟨⟨0, by omega, sent'⟩, down⟩
      | ok result t₂ =>
        rw [hg] at sent' down
        cases result with
        | ok value => exact absurd hg (failed value t₂)
        | error e => exact ⟨⟨0, by omega, sent'⟩, down⟩

/-- The retry decision records nothing and leaves the connection as it is; it grants a
    retry only where the policy permits one. -/
theorem nextBudget_run (replay : Quiet request.onReplay) (safety : RetrySafety) (allow : Bool)
    (failure : IO.Error × Bool) (remaining : Nat) (t : Trace) :
    (after (nextBudget (recordingLink around) request safety allow failure remaining t)).log = t.log ∧
    (after (nextBudget (recordingLink around) request safety allow failure remaining t)).up = t.up ∧
    ∀ n t', nextBudget (recordingLink around) request safety allow failure remaining t = .ok (some n) t' →
      retryPermitted safety allow = true := by
  have permitted : ∀ n, retryBudgetBelow remaining (around.closed t.clock) (classifyClientError failure.1)
      safety allow = some n → retryPermitted safety allow = true := by
    intro n h
    unfold retryBudgetBelow at h
    split at h
    · cases h
    · rename_i left granted
      exact (retryBudgetAfter_invariants _ _ _ _ _ _ granted).2.2.2.1
  unfold nextBudget
  rw [bind_run]
  simp only [recordingLink]
  split
  case isTrue =>
    rw [bind_run]
    have quiet := replay t
    cases hr : request.onReplay t with
    | error e t₁ => rw [hr] at quiet; exact ⟨quiet.1, quiet.2, fun _ _ h => by cases h⟩
    | ok _ t₁ =>
      rw [hr] at quiet
      exact ⟨quiet.1, quiet.2, fun n _ h => permitted n (EStateM.Result.ok.inj h).1⟩
  case isFalse => exact ⟨rfl, rfl, fun n _ h => permitted n (EStateM.Result.ok.inj h).1⟩

/-- `x` only adds to the log. -/
def Extending (x : TraceM β) : Prop := ∀ t, ∃ events, (after (x t)).log = t.log ++ events

omit request in
theorem Silent.extending {x : TraceM β} (h : Silent x) : Extending x :=
  fun t => (h t).imp fun _ log => log.1

theorem Extending.bind {β γ : Type} {x : TraceM β} {f : β → TraceM γ} (first : Extending x)
    (next : ∀ a, Extending (f a)) : Extending (x >>= f) := by
  intro t
  obtain ⟨events, same⟩ := first t
  rw [bind_run]
  cases h : x t with
  | error e t₁ => rw [h] at same; exact ⟨events, same⟩
  | ok a t₁ =>
    rw [h] at same
    obtain ⟨events', same'⟩ := next a t₁
    exact ⟨events ++ events', by simp only [same', ← List.append_assoc]; rw [← same]; rfl⟩

theorem extending_guarded {x : TraceM β} (h : Extending x) : Extending (guarded (recordingLink around) x) := by
  intro t
  show ∃ events, (after (EStateM.tryCatch _ _ t)).log = _
  unfold EStateM.tryCatch
  obtain ⟨events, same⟩ := h t
  rw [bind_run]
  cases hx : x t with
  | ok value t₁ => rw [hx] at same; exact ⟨events, same⟩
  | error e t₁ =>
    rw [hx] at same
    obtain ⟨more, log⟩ := (Extending.bind (silent_close around).extending
      fun _ => (Silent.pure (Except.error e : Except IO.Error β)).extending) t₁
    exact ⟨events ++ more, by rw [← List.append_assoc, ← same]; exact log⟩

theorem extending_attempt (before : Quiet request.beforeSend) (reconnect : Bool) :
    Extending (attempt (recordingLink around) request reconnect) := by
  unfold attempt
  refine .bind (fun t => ⟨[], (List.append_nil _).symm⟩) fun connected => ?_
  split
  · refine .bind (extending_guarded (silent_prepare around reconnect).extending) fun prepared => ?_
    cases prepared with
    | error e => exact (Silent.pure _).extending
    | ok connection =>
      refine .bind (extending_guarded ?_) fun result => ?_
      · unfold roundTrip
        refine .bind before.silent.extending fun _ => .bind
          (fun t => ⟨_, (effect_log around t.up [.sent request.bytes] t).1⟩) fun _ =>
          .bind (fun t => ⟨[], (List.append_nil _).symm⟩) fun deadline =>
          .bind (silent_awaitReply around deadline _ _).extending fun response => ?_
        cases request.interpret response with
        | ok value => exact (Silent.pure value).extending
        | error error => exact (Silent.throw error).extending
      · cases result <;> exact (Silent.pure _).extending
  · exact (Silent.throw _).extending

/-- What the result of an exchange that began with `log` must satisfy. -/
def Outcome (request : Request TraceM α) (log : List Event) : EStateM.Result IO.Error Trace α → Prop
  | .ok value t' => Answered request value log t'.log
  | .error _ t' => t'.up = false

theorem Outcome.earlier {log : List Event} {events : List Event} {result : EStateM.Result IO.Error Trace α}
    (h : Outcome request (log ++ events) result) : Outcome request log result := by
  cases result with
  | error e t => exact h
  | ok value t =>
    obtain ⟨more, stale, raw, final, rest⟩ := h
    exact ⟨events ++ more, stale, raw, by rw [final]; simp, rest⟩

/-- The whole of an exchange, by induction over its retries. -/
theorem exchange_run (before : Quiet request.beforeSend) (replay : Quiet request.onReplay)
    (safety : RetrySafety) (allow : Bool) (retries : Nat) (reconnectFirst : Bool) (t : Trace) :
    (∃ k ≤ (if retryPermitted safety allow then retries else 0) + 1,
      sends (after (exchange (recordingLink around) request safety allow retries reconnectFirst t)).log =
        sends t.log ++ List.replicate k request.bytes) ∧
    Outcome request t.log (exchange (recordingLink around) request safety allow retries reconnectFirst t) := by
  induction retries using Nat.strongRecOn generalizing reconnectFirst t with
  | _ retries ih =>
  unfold exchange
  rw [IOPlan.retryLoop, bind_run, bind_run]
  obtain ⟨⟨k, once, sent⟩, outcome⟩ := attempt_run (around := around) before reconnectFirst t
  obtain ⟨events, longer⟩ := extending_attempt (around := around) before reconnectFirst t
  cases ha : attempt (recordingLink around) request reconnectFirst t with
  | error e t₁ => rw [ha] at sent outcome; exact ⟨⟨k, by omega, sent⟩, outcome⟩
  | ok result t₁ =>
    rw [ha] at sent outcome longer
    have extended : t₁.log = t.log ++ events := longer
    cases result with
    | ok value => exact ⟨⟨k, by omega, sent⟩, outcome⟩
    | error failure =>
      simp only
      rw [bind_run]
      obtain ⟨log₂, up₂, permitted⟩ := nextBudget_run (around := around) replay safety allow failure retries t₁
      have down : t₁.up = false := outcome
      have sent₁ : sends t₁.log = sends t.log ++ List.replicate k request.bytes := sent
      cases hn : nextBudget (recordingLink around) request safety allow failure retries t₁ with
      | error e t₂ =>
        rw [hn] at log₂ up₂
        exact ⟨⟨k, by omega, by rw [← sent₁]; exact congrArg sends log₂⟩, up₂.trans down⟩
      | ok budget t₂ =>
        rw [hn] at log₂ up₂
        have same : t₂.log = t₁.log := log₂
        cases budget with
        | none => exact ⟨⟨k, by omega, by rw [← sent₁]; exact congrArg sends log₂⟩, up₂.trans down⟩
        | some n =>
          have allowed := permitted n t₂ hn
          obtain ⟨⟨j, few, more⟩, final⟩ := ih n.val n.isLt true t₂
          unfold exchange at more final
          rw [bind_run] at more final
          simp only
          refine ⟨⟨k + j, ?_, ?_⟩, ?_⟩
          · have := n.isLt
            simp only [allowed, ite_true] at few ⊢
            omega
          · rw [← List.replicate_append_replicate, ← List.append_assoc, ← sent₁, ← same]
            exact more
          · rw [same, extended] at final
            exact final.earlier

/-- **An exchange sends its request and nothing else**, at most once more than the retries
    it was given, whatever fails. -/
theorem exchange_sends (before : Quiet request.beforeSend) (replay : Quiet request.onReplay)
    (safety : RetrySafety) (allow : Bool) (retries : Nat) (reconnectFirst : Bool) (t : Trace) :
    ∃ k ≤ retries + 1,
      sends (after (exchange (recordingLink around) request safety allow retries reconnectFirst t)).log =
        sends t.log ++ List.replicate k request.bytes := by
  obtain ⟨⟨k, bound, sent⟩, -⟩ := exchange_run (around := around) before replay safety allow retries reconnectFirst t
  exact ⟨k, by split at bound <;> omega, sent⟩

/-- **A request that may change something is never sent twice**, unless the caller allowed
    it: whatever the retries, and whatever fails at whatever moment. -/
theorem exchange_sends_once (before : Quiet request.beforeSend) (replay : Quiet request.onReplay)
    (retries : Nat) (reconnectFirst : Bool) (t : Trace) :
    ∃ k ≤ 1,
      sends (after (exchange (recordingLink around) request .potentiallyMutating false retries reconnectFirst t)).log =
        sends t.log ++ List.replicate k request.bytes :=
  (exchange_run (around := around) before replay .potentiallyMutating false retries reconnectFirst t).1

/-- **A request that succeeds got its own reply**: a PDU with its reference, received after
    its last send with only stale replies between (`Answered`), decoded. -/
theorem exchange_ok (before : Quiet request.beforeSend) (replay : Quiet request.onReplay)
    {safety : RetrySafety} {allow : Bool} {retries : Nat} {reconnectFirst : Bool} {t t' : Trace} {value : α}
    (h : exchange (recordingLink around) request safety allow retries reconnectFirst t = .ok value t') :
    Answered request value t.log t'.log := by
  have := (exchange_run (around := around) before replay safety allow retries reconnectFirst t).2
  rw [h] at this
  exact this

/-- **A request that fails leaves the client disconnected**, so its late reply reaches no
    later request. -/
theorem exchange_error (before : Quiet request.beforeSend) (replay : Quiet request.onReplay)
    {safety : RetrySafety} {allow : Bool} {retries : Nat} {reconnectFirst : Bool} {t t' : Trace} {error : IO.Error}
    (h : exchange (recordingLink around) request safety allow retries reconnectFirst t = .error error t') :
    t'.up = false := by
  have := (exchange_run (around := around) before replay safety allow retries reconnectFirst t).2
  rw [h] at this
  exact this

end Exchange

end LeanS7.Exchange
