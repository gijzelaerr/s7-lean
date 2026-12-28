import LeanS7.Correlation

/-! # The serialization gate under every interleaving

`Client.serialized` runs one operation at a time, in the order the calls came in: a call puts
its own promise at the tail of a chain, waits for the promise it found there, runs, and then
resolves its own. `Step` models that protocol with any number of concurrent callers, one
constructor for each action another task can come between. What is claimed holds for every
sequence of steps, so for every schedule:

* `started_in_order`: operations start in the order in which their calls took a ticket;
* `running_unique`: at most one runs at a time, and `running_after_released`: only once every
  earlier one is over and has released the next;
* `never_refused`: the check of `Gate.mayStart` in `Client.serialized` always passes;
* `progress`: while a call is unfinished some task can go on, so the chain cannot deadlock.

The model shares `Gate` with the client. That Lean's runtime behaves as the steps say is
assumed: `IO.Ref.modifyGet` is atomic, and a task bound to a promise's result starts only when
the promise is resolved. -/

namespace LeanS7.Correlation.Serialization

/-- Where a caller's operation is. -/
inductive Phase where
  /-- Its promise is in the chain; it waits for the promise before it. -/
  | waiting
  /-- `mayStart` was true and the operation runs. -/
  | running
  /-- `mayStart` was false: the "started out of order" error. -/
  | refused
  /-- The operation returned or threw and the gate counted it; its promise is unresolved. -/
  | finished
  /-- Its promise is resolved. -/
  | released
  deriving DecidableEq, Repr

/-- The shared state (`gate`, `tail`: `Client.requestTail`) and every caller so far, numbered
    in the order of their `modifyGet`. Caller `i`'s promise is `i`. `started` logs the callers
    whose operation started. -/
structure State where
  count : Nat
  gate : Gate
  tail : Option Nat
  previous : Nat → Option Nat
  ticket : Nat → Nat
  phase : Nat → Phase
  started : List Nat

def State.initial : State where
  count := 0
  gate := Gate.empty
  tail := none
  previous := fun _ => none
  ticket := fun _ => 0
  phase := fun _ => .waiting
  started := []

/-- `f` with the value at `i` replaced. -/
def update (f : Nat → α) (i : Nat) (value : α) : Nat → α := fun j => if j = i then value else f j

/-- One action of one task. -/
inductive Step : State → State → Prop
  /-- `requestTail.modifyGet`: take a ticket and the old tail, leave the own promise as tail. -/
  | submit (s : State) : Step s { s with
      count := s.count + 1
      gate := s.gate.submit.1
      tail := some s.count
      previous := update s.previous s.count s.tail
      ticket := update s.ticket s.count s.gate.submit.2
      phase := update s.phase s.count .waiting }
  /-- The task bound to the previous promise begins, once that is resolved, and passes the check. -/
  | start (s : State) (i : Nat) : i < s.count → s.phase i = .waiting →
      (∀ p, s.previous i = some p → s.phase p = .released) → s.gate.mayStart (s.ticket i) = true →
      Step s { s with phase := update s.phase i .running, started := s.started ++ [i] }
  /-- The same, but the check fails. -/
  | refuse (s : State) (i : Nat) : i < s.count → s.phase i = .waiting →
      (∀ p, s.previous i = some p → s.phase p = .released) → s.gate.mayStart (s.ticket i) = false →
      Step s { s with phase := update s.phase i .refused }
  /-- The operation is over, with a value or an error: `finally` counts it. -/
  | finish (s : State) (i : Nat) : i < s.count → s.phase i = .running ∨ s.phase i = .refused →
      Step s { s with phase := update s.phase i .finished, gate := s.gate.finish }
  /-- `gate.resolve`. -/
  | release (s : State) (i : Nat) : i < s.count → s.phase i = .finished →
      Step s { s with phase := update s.phase i .released }

/-- Every state some schedule of some callers leads to. -/
inductive Reachable : State → Prop
  | initial : Reachable State.initial
  | step {s t : State} : Reachable s → Step s t → Reachable t

/-- What holds in every reachable state. The callers before `gate.finished` are over, all but
    the last of them released; the one at `gate.finished` waits or runs; the rest wait. -/
structure Invariant (s : State) : Prop where
  issued : s.gate.issued = s.count
  bound : s.gate.finished ≤ s.count
  tail : s.tail = if s.count = 0 then none else some (s.count - 1)
  ticket : ∀ i, i < s.count → s.ticket i = i
  previous : ∀ i, i < s.count → s.previous i = if i = 0 then none else some (i - 1)
  over : ∀ i, i < s.gate.finished → s.phase i = .finished ∨ s.phase i = .released
  released : ∀ i, i + 1 < s.gate.finished → s.phase i = .released
  current : s.gate.finished < s.count → s.phase s.gate.finished = .waiting ∨
    (s.phase s.gate.finished = .running ∧ ∀ i, i < s.gate.finished → s.phase i = .released)
  queued : ∀ i, s.gate.finished < i → i < s.count → s.phase i = .waiting
  started : s.started = List.range
    (if s.gate.finished < s.count ∧ s.phase s.gate.finished = .running then s.gate.finished + 1 else s.gate.finished)

theorem update_same (f : Nat → α) (i : Nat) (value : α) : update f i value i = value := by simp [update]

theorem update_other (f : Nat → α) {i j : Nat} (value : α) (h : j ≠ i) : update f i value j = f j := by
  simp [update, h]

/-- A caller whose previous promise is resolved is the one the gate lets start. -/
theorem Invariant.next {s : State} (h : Invariant s) {i : Nat} (hi : i < s.count) (hw : s.phase i = .waiting)
    (hp : ∀ p, s.previous i = some p → s.phase p = .released) :
    i = s.gate.finished ∧ ∀ j, j < i → s.phase j = .released := by
  have hge : s.gate.finished ≤ i := by
    apply Nat.le_of_not_lt
    intro hlt
    have := h.over i hlt
    simp [hw] at this
  have heq : i = s.gate.finished := by
    apply Nat.le_antisymm _ hge
    apply Nat.le_of_not_lt
    intro hlt
    have hrel := hp (i - 1) (by rw [h.previous i hi]; simp; omega)
    by_cases he : i - 1 = s.gate.finished
    · have := h.current (by omega)
      rw [he] at hrel
      simp [hrel] at this
    · have := h.queued (i - 1) (by omega) (by omega)
      simp [hrel] at this
  refine ⟨heq, fun j hj => ?_⟩
  by_cases hl : j + 1 < s.gate.finished
  · exact h.released j hl
  · have : j = i - 1 := by omega
    subst this
    exact hp _ (by rw [h.previous i hi]; simp; omega)

theorem Invariant.mayStart {s : State} (h : Invariant s) {i : Nat} (hi : i < s.count) (hw : s.phase i = .waiting)
    (hp : ∀ p, s.previous i = some p → s.phase p = .released) : s.gate.mayStart (s.ticket i) = true := by
  have := (h.next hi hw hp).1
  simp [Gate.mayStart, h.ticket i hi, h.issued, hi, this.symm]

theorem Invariant.initial : Invariant State.initial := by
  constructor <;> simp [State.initial, Gate.empty]

theorem Invariant.step {s t : State} (h : Invariant s) (hst : Step s t) : Invariant t := by
  have hb := h.bound
  cases hst with
  | submit =>
    have hne : ∀ i, i < s.count → i ≠ s.count := fun i hi => by omega
    constructor <;> simp only [Gate.submit]
    · rw [h.issued]
    · omega
    · simp
    · intro i hi
      by_cases he : i = s.count
      · subst he; rw [update_same, h.issued]
      · rw [update_other _ _ he, h.ticket i (by omega)]
    · intro i hi
      by_cases he : i = s.count
      · subst he; rw [update_same, h.tail]
      · rw [update_other _ _ he, h.previous i (by omega)]
    · intro i hi; rw [update_other _ _ (by omega)]; exact h.over i hi
    · intro i hi; rw [update_other _ _ (by omega)]; exact h.released i hi
    · intro _
      by_cases he : s.gate.finished = s.count
      · left; rw [he, update_same]
      · rw [update_other _ _ he]
        refine (h.current (by omega)).imp id fun ⟨h1, h2⟩ => ⟨h1, fun i hi => ?_⟩
        rw [update_other _ _ (by omega)]; exact h2 i hi
    · intro i h1 h2
      by_cases he : i = s.count
      · subst he; exact update_same _ _ _
      · rw [update_other _ _ he]; exact h.queued i h1 (by omega)
    · rw [h.started]
      by_cases he : s.gate.finished = s.count
      · simp [he, update_same]
      · simp only [update_other _ _ he]
        simp [show s.gate.finished < s.count by omega, show s.gate.finished < s.count + 1 by omega]
  | start i hi hw hp _ =>
    obtain ⟨he, hall⟩ := h.next hi hw hp
    constructor <;> simp only
    · exact h.issued
    · exact h.bound
    · exact h.tail
    · exact h.ticket
    · exact h.previous
    · intro j hj; rw [update_other _ _ (by omega)]; exact h.over j hj
    · intro j hj; rw [update_other _ _ (by omega)]; exact h.released j hj
    · intro _; right
      refine ⟨by rw [← he, update_same], fun j hj => ?_⟩
      rw [update_other _ _ (by omega)]; exact hall j (by omega)
    · intro j h1 h2; rw [update_other _ _ (by omega)]; exact h.queued j h1 h2
    · rw [h.started, ← he, update_same, hw]
      simp [hi, List.range_succ]
  | refuse i hi hw hp hno => simp [h.mayStart hi hw hp] at hno
  | finish i hi hr =>
    have he : i = s.gate.finished := by
      rcases Nat.lt_trichotomy i s.gate.finished with hl | hl | hl
      · have := h.over i hl; rcases hr with hr | hr <;> simp [hr] at this
      · exact hl
      · have := h.queued i hl hi; rcases hr with hr | hr <;> simp [hr] at this
    have hcur := h.current (by omega)
    rw [← he] at hcur
    have hrun : s.phase i = .running ∧ ∀ j, j < i → s.phase j = .released := by
      rcases hcur with hc | hc
      · rcases hr with hr | hr <;> simp [hr] at hc
      · exact hc
    have hf : s.gate.finish = { s.gate with finished := s.gate.finished + 1 } := by
      simp [Gate.finish, h.issued, show s.gate.finished < s.count by omega]
    constructor <;> simp only [hf]
    · exact h.issued
    · omega
    · exact h.tail
    · exact h.ticket
    · exact h.previous
    · intro j hj
      by_cases hj' : j = i
      · subst hj'; left; exact update_same _ _ _
      · rw [update_other _ _ hj']; right; exact hrun.2 j (by omega)
    · intro j hj; rw [update_other _ _ (by omega)]; exact hrun.2 j (by omega)
    · intro hlt; left; rw [update_other _ _ (by omega)]; exact h.queued _ (by omega) hlt
    · intro j h1 h2; rw [update_other _ _ (by omega)]; exact h.queued j (by omega) h2
    · rw [h.started, ← he, update_other _ _ (by omega : i + 1 ≠ i)]
      by_cases hlt : i + 1 < s.count
      · simp [hi, hrun.1, h.queued _ (by omega) hlt]
      · simp [hi, hrun.1, hlt]
  | release i hi hr =>
    have hlt : i < s.gate.finished := by
      apply Nat.lt_of_not_le
      intro hge
      by_cases he : i = s.gate.finished
      · have := h.current (by omega); rw [← he] at this; simp [hr] at this
      · have := h.queued i (by omega) hi; simp [hr] at this
    constructor <;> simp only
    · exact h.issued
    · exact h.bound
    · exact h.tail
    · exact h.ticket
    · exact h.previous
    · intro j hj
      by_cases hj' : j = i
      · subst hj'; right; exact update_same _ _ _
      · rw [update_other _ _ hj']; exact h.over j hj
    · intro j hj
      by_cases hj' : j = i
      · subst hj'; exact update_same _ _ _
      · rw [update_other _ _ hj']; exact h.released j hj
    · intro hc
      rw [update_other _ _ (by omega)]
      refine (h.current hc).imp id fun ⟨h1, h2⟩ => ⟨h1, fun j hj => ?_⟩
      by_cases hj' : j = i
      · subst hj'; exact update_same _ _ _
      · rw [update_other _ _ hj']; exact h2 j hj
    · intro j h1 h2; rw [update_other _ _ (by omega)]; exact h.queued j h1 h2
    · rw [update_other _ _ (by omega)]; exact h.started

theorem Reachable.invariant {s : State} (h : Reachable s) : Invariant s := by
  induction h with
  | initial => exact .initial
  | step _ hst ih => exact ih.step hst

/-- Operations start in the order in which their calls took a ticket, none twice and none
    skipped. -/
theorem started_in_order {s : State} (h : Reachable s) : s.started = List.range s.started.length := by
  rw [h.invariant.started, List.length_range]

/-- The gate's check passes whenever it is made: no call fails with "started out of order". -/
theorem never_refused {s : State} (h : Reachable s) (i : Nat) (hi : i < s.count) : s.phase i ≠ .refused := by
  have inv := h.invariant
  intro hr
  rcases Nat.lt_trichotomy i s.gate.finished with hl | hl | hl
  · have := inv.over i hl; simp [hr] at this
  · have := inv.current (by omega); rw [← hl] at this; simp [hr] at this
  · have := inv.queued i hl hi; simp [hr] at this

/-- While one operation runs, every earlier one is over and has released the next, and every
    later one waits. -/
theorem running_after_released {s : State} (h : Reachable s) (i : Nat) (hi : i < s.count)
    (hr : s.phase i = .running) :
    (∀ j, j < i → s.phase j = .released) ∧ ∀ j, i < j → j < s.count → s.phase j = .waiting := by
  have inv := h.invariant
  have he : i = s.gate.finished := by
    rcases Nat.lt_trichotomy i s.gate.finished with hl | hl | hl
    · have := inv.over i hl; simp [hr] at this
    · exact hl
    · have := inv.queued i hl hi; simp [hr] at this
  have := inv.current (by omega)
  rw [← he] at this
  simp only [hr, reduceCtorEq, true_and, false_or] at this
  exact ⟨this, fun j h1 h2 => inv.queued j (by omega) h2⟩

/-- At most one operation runs at a time. -/
theorem running_unique {s : State} (h : Reachable s) (i j : Nat) (hi : i < s.count) (hj : j < s.count)
    (hri : s.phase i = .running) (hrj : s.phase j = .running) : i = j := by
  have h1 := running_after_released h i hi hri
  rcases Nat.lt_trichotomy i j with hl | hl | hl
  · have := h1.2 j hl hj; simp [hrj] at this
  · exact hl
  · have := h1.1 j hl; simp [hrj] at this

/-- While some call is not over, a task already in the chain can take a step: the chain does
    not deadlock, whatever its operations return or throw. (`t.count = s.count`: the step is
    not a new call.) An operation that never ends holds up those behind it, which is what the
    client's deadlines are for. -/
theorem progress {s : State} (h : Reachable s) (i : Nat) (hi : i < s.count) (hr : s.phase i ≠ .released) :
    ∃ t, Step s t ∧ t.count = s.count := by
  have inv := h.invariant
  by_cases hf : ∃ j, j < s.count ∧ s.phase j = .finished
  · obtain ⟨j, hj, hp⟩ := hf
    exact ⟨_, .release s j hj hp, rfl⟩
  · have hover : ∀ j, j < s.gate.finished → s.phase j = .released := fun j hj =>
      (inv.over j hj).resolve_left fun hp => hf ⟨j, by have := inv.bound; omega, hp⟩
    have hlt : s.gate.finished < s.count := by
      apply Nat.lt_of_not_le
      intro hge
      exact hr (hover i (by omega))
    rcases inv.current hlt with hw | ⟨hrun, _⟩
    · have hp : ∀ p, s.previous s.gate.finished = some p → s.phase p = .released := by
        intro p hp
        rw [inv.previous _ hlt] at hp
        split at hp
        · cases hp
        · cases hp; exact hover _ (by omega)
      exact ⟨_, .start s _ hlt hw hp (inv.mayStart hlt hw hp), rfl⟩
    · exact ⟨_, .finish s _ hlt (.inl hrun), rfl⟩

end LeanS7.Correlation.Serialization
