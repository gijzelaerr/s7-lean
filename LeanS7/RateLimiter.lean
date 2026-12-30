/-!
# The request rate limiter

python-snap7's `RequestRateLimiter` (`snap7/rate_limiter.py`) decides before each request how long
the client waits, or refuses the request. `reserve` is its `_reserve`, on the time its clock gives.

Time is counted here in ticks of any length, and the rate as the ticks between two requests
(`period`), so that every number is an integer; python-snap7 counts seconds in floating point. The
tokens of the token bucket are counted in ticks too: one request costs `period` of them, and they
come back at one per tick. A rate of zero, which python-snap7 takes as no limit, has no period and
is not modelled: such a client never waits.
-/

namespace LeanS7.RateLimiter

inductive Algorithm where
  /-- Requests are spaced evenly. -/
  | fixed
  /-- Bursts up to a number of requests, then the rate. -/
  | tokenBucket (burst : Nat)
  deriving DecidableEq, Repr

structure Config where
  /-- Ticks between two requests: one over the rate. -/
  period : Nat
  algorithm : Algorithm
  /-- Whether a request that comes too early waits; otherwise it is refused. -/
  blocks : Bool
  deriving DecidableEq, Repr

structure State where
  /-- When the next request may go (`_next_request`). -/
  next : Int
  /-- The requests at hand, in ticks (`_tokens` times the period). -/
  tokens : Int
  /-- When the tokens were last counted (`_last_refill`); later than now while a request waits. -/
  refilled : Int
  deriving DecidableEq, Repr

/-- The tokens a full bucket holds. -/
def Config.capacity (c : Config) : Int :=
  match c.algorithm with
  | .fixed => c.period
  | .tokenBucket burst => burst * c.period

/-- A limiter made at `now`. -/
def start (c : Config) (now : Int) : State := { next := now, tokens := c.capacity, refilled := now }

/-- The tokens and the time they were counted, brought up to `now`. -/
def refill (c : Config) (s : State) (now : Int) : State :=
  if s.refilled < now then
    { s with tokens := min c.capacity (s.tokens + (now - s.refilled)), refilled := now }
  else s

/-- One request at `now` (`_reserve`): how long it waits, or `none` when it is refused, and the
    limiter after it. -/
def reserve (c : Config) (s : State) (now : Int) : Option Int × State :=
  match c.algorithm with
  | .fixed =>
    let delay := max 0 (s.next - now)
    if 0 < delay ∧ c.blocks = false then (none, s)
    else (some delay, { s with next := now + delay + c.period })
  | .tokenBucket _ =>
    let s := refill c s now
    if (c.period : Int) ≤ s.tokens then (some 0, { s with tokens := s.tokens - c.period })
    else if c.blocks = false then (none, s)
    else
      let delay := s.refilled - now + (c.period - s.tokens)
      (some delay, { s with tokens := 0, refilled := now + delay })

/-- The times requests are sent at, for requests made at `times` one after another. -/
def sent (c : Config) : State → List Int → List Int
  | _, [] => []
  | s, now :: rest =>
    match reserve c s now with
    | (some delay, s) => (now + delay) :: sent c s rest
    | (none, s) => sent c s rest

/-- A limiter as `start` makes it and `reserve` leaves it: tokens are at hand only when none is
    reserved ahead. `now` is the last time it was used. -/
structure Ready (c : Config) (s : State) (now : Int) : Prop where
  tokens_nonneg : 0 ≤ s.tokens
  tokens_le : s.tokens ≤ c.capacity
  ahead : now < s.refilled → s.tokens = 0

theorem ready_start (c : Config) (now : Int) : Ready c (start c now) now := by
  refine ⟨?_, Int.le_refl _, fun h => absurd h (Int.lt_irrefl _)⟩
  show 0 ≤ c.capacity
  unfold Config.capacity
  split
  · omega
  · exact Int.mul_nonneg (by omega) (by omega)

/-! ## No request waits a negative time -/

theorem refill_ready {c : Config} {s : State} {t now : Int} (h : Ready c s t) (ht : t ≤ now) :
    Ready c (refill c s now) now ∧ now ≤ (refill c s now).refilled ∧
      (refill c s now).tokens - (refill c s now).refilled ≤ s.tokens - s.refilled := by
  have h1 := h.tokens_nonneg
  have h2 := h.tokens_le
  unfold refill
  split
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> omega
  · refine ⟨⟨h1, h2, fun hl => h.ahead (by omega)⟩, by omega, Int.le_refl _⟩

theorem reserve_ready {c : Config} {s : State} {t now : Int} (h : Ready c s t) (ht : t ≤ now) :
    Ready c (reserve c s now).2 now ∧ ∀ delay, (reserve c s now).1 = some delay → 0 ≤ delay := by
  unfold reserve
  split
  · simp only
    split
    · exact ⟨⟨h.tokens_nonneg, h.tokens_le, fun hl => h.ahead (by simp only at hl; omega)⟩, fun d hd => by cases hd⟩
    · refine ⟨⟨h.tokens_nonneg, h.tokens_le, fun hl => h.ahead (by simp only at hl; omega)⟩, fun d hd => ?_⟩
      simp only [Option.some.injEq] at hd
      omega
  · obtain ⟨hr, hn, -⟩ := refill_ready h ht
    have h1 := hr.tokens_nonneg
    have h2 := hr.tokens_le
    simp only
    split
    · refine ⟨⟨by simp only; omega, by simp only; omega, fun hl => ?_⟩, fun d hd => by simp at hd; omega⟩
      have := hr.ahead hl
      simp only
      omega
    · split
      · exact ⟨hr, fun d hd => by cases hd⟩
      · refine ⟨⟨by simp, by simp only; omega, fun _ => rfl⟩, fun d hd => ?_⟩
        simp only [Option.some.injEq] at hd
        omega

/-! ## Even spacing -/

/-- With even spacing, a request is sent only once a period has passed since the one before:
    whatever the times they are made at, and also when requests that come too early are refused. -/
theorem fixed_spaced (c : Config) (hc : c.algorithm = .fixed) : ∀ (times : List Int) (s : State),
    (∀ t ∈ sent c s times, s.next ≤ t) ∧
      (sent c s times).Pairwise (fun (earlier later : Int) => earlier + c.period ≤ later)
  | [], _ => ⟨by simp [sent], .nil⟩
  | now :: rest, s => by
    unfold sent
    cases hr : reserve c s now with
    | mk delay s' =>
      unfold reserve at hr
      rw [hc] at hr
      simp only at hr
      split at hr
      · simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact fixed_spaced c hc rest s
      · simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨hn, hp⟩ := fixed_spaced c hc rest { s with next := now + max 0 (s.next - now) + c.period }
        simp only at hn
        refine ⟨?_, List.pairwise_cons.mpr ⟨fun t ht => hn t ht, hp⟩⟩
        intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · omega
        · have := hn t ht
          omega

/-! ## Bursts -/

/-- What a request does to the bucket: tokens minus time drop by a period with every request
    sent, and the bucket is counted up to the time it is sent at. -/
theorem bucket_step {c : Config} {burst : Nat} (hc : c.algorithm = .tokenBucket burst) (hp : 0 < c.period)
    {s s' : State} {t now delay : Int} (h : Ready c s t) (ht : t ≤ now)
    (hr : reserve c s now = (some delay, s')) :
    s'.tokens - s'.refilled + c.period ≤ s.tokens - s.refilled ∧ s'.refilled = now + delay ∧
      s'.tokens + c.period ≤ max c.capacity c.period := by
  obtain ⟨hs, hn, hd⟩ := refill_ready h ht
  have h1 := hs.tokens_nonneg
  have h2 := hs.tokens_le
  unfold reserve at hr
  rw [hc] at hr
  simp only at hr
  split at hr
  · rename_i hle
    simp only [Prod.mk.injEq, Option.some.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hahead : ¬ now < (refill c s now).refilled := fun hl => by have := hs.ahead hl; omega
    simp only
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · split at hr
    · simp at hr
    · simp only [Prod.mk.injEq, Option.some.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp only
      refine ⟨?_, ?_, ?_⟩
      · omega
      · trivial
      · omega

theorem bucket_refused {c : Config} {burst : Nat} (hc : c.algorithm = .tokenBucket burst)
    {s s' : State} {t now : Int} (h : Ready c s t) (ht : t ≤ now) (hr : reserve c s now = (none, s')) :
    s'.tokens - s'.refilled ≤ s.tokens - s.refilled := by
  obtain ⟨-, -, hd⟩ := refill_ready h ht
  unfold reserve at hr
  rw [hc] at hr
  simp only at hr
  split at hr
  · simp at hr
  · split at hr
    · simp only [Prod.mk.injEq, true_and] at hr
      subst hr
      exact hd
    · simp at hr

/-- The requests sent up to a time are paid for by the tokens at hand and that time. -/
theorem bucket_prefix {c : Config} {burst : Nat} (hc : c.algorithm = .tokenBucket burst) (hp : 0 < c.period) :
    ∀ (times : List Int) (s : State) (t : Int), Ready c s t → times.Pairwise (· ≤ ·) → (∀ x ∈ times, t ≤ x) →
      ∀ (before : List Int) (last : Int) (after : List Int), sent c s times = before ++ last :: after →
        (before.length + 1) * (c.period : Int) ≤ s.tokens - s.refilled + last
  | [], _, _, _, _, _, before, last, after, h => by simp [sent] at h
  | now :: rest, s, t, hs, ho, ht, before, last, after, h => by
    have hnow := ht now (by simp)
    have ⟨ho₁, ho₂⟩ := List.pairwise_cons.mp ho
    have hready := (reserve_ready hs hnow).1
    unfold sent at h
    cases hr : reserve c s now with
    | mk delay s' =>
      rw [hr] at h hready
      cases delay with
      | none =>
        have := bucket_prefix hc hp rest s' now hready ho₂ ho₁ before last after h
        have := bucket_refused hc hs hnow hr
        omega
      | some delay =>
        obtain ⟨hφ, hslot, -⟩ := bucket_step hc hp hs hnow hr
        have h0 := hready.tokens_nonneg
        simp only at h h0
        cases before with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          simp only [List.length_nil, Int.natCast_zero, Int.zero_add, Int.one_mul]
          omega
        | cons b before =>
          simp only [List.cons_append, List.cons.injEq] at h
          have := bucket_prefix hc hp rest s' now hready ho₂ ho₁ before last after h.2
          simp only [List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul] at this ⊢
          omega

/-- **The token bucket keeps its rate**: among the requests sent from one time to another, both
    included, at most the burst go beyond one per period. Requests that waited count from when they
    were sent. -/
theorem bucket_window {c : Config} {burst : Nat} (hc : c.algorithm = .tokenBucket burst) (hb : 0 < burst)
    (hp : 0 < c.period) :
    ∀ (times : List Int) (s : State) (t : Int), Ready c s t → times.Pairwise (· ≤ ·) → (∀ x ∈ times, t ≤ x) →
      ∀ (before : List Int) (first : Int) (between : List Int) (last : Int) (after : List Int),
        sent c s times = before ++ first :: (between ++ last :: after) →
          (between.length + 2) * (c.period : Int) ≤ burst * (c.period : Int) + (last - first)
  | [], _, _, _, _, _, before, first, between, last, after, h => by simp [sent] at h
  | now :: rest, s, t, hs, ho, ht, before, first, between, last, after, h => by
    have hnow := ht now (by simp)
    have ⟨ho₁, ho₂⟩ := List.pairwise_cons.mp ho
    have hready := (reserve_ready hs hnow).1
    unfold sent at h
    cases hr : reserve c s now with
    | mk delay s' =>
      rw [hr] at h hready
      cases delay with
      | none => exact bucket_window hc hb hp rest s' now hready ho₂ ho₁ before first between last after h
      | some delay =>
        obtain ⟨-, hslot, hcap⟩ := bucket_step hc hp hs hnow hr
        simp only at h
        cases before with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          have hrest := bucket_prefix hc hp rest s' now hready ho₂ ho₁ between last after h.2
          have hcapacity : c.capacity = burst * c.period := by unfold Config.capacity; rw [hc]
          have hone : (c.period : Int) ≤ burst * c.period := by
            have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ burst by omega) (show (0 : Int) ≤ c.period by omega)
            omega
          rw [hcapacity] at hcap
          simp only [Int.add_mul, Int.one_mul] at hrest ⊢
          omega
        | cons b before =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact bucket_window hc hb hp rest s' now hready ho₂ ho₁ before first between last after h.2

/-! ## Waiting -/

/-- A limiter that blocks refuses no request. -/
theorem blocking_sends_all (c : Config) (hb : c.blocks = true) : ∀ (times : List Int) (s : State),
    (sent c s times).length = times.length
  | [], _ => rfl
  | now :: rest, s => by
    unfold sent
    cases hr : reserve c s now with
    | mk delay s' =>
      cases delay with
      | none =>
        exfalso
        unfold reserve at hr
        rw [hb] at hr
        split at hr
        · simp at hr
        · simp only at hr
          split at hr <;> simp at hr
      | some delay => simp [blocking_sends_all c hb rest s']

end LeanS7.RateLimiter
