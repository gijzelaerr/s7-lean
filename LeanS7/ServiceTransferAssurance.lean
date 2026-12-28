import LeanS7.AreaTransferAssurance
import LeanS7.ServiceTransfer

/-!
# What the client's other services send, and where their results come from

`Client` runs PLC control, clock, password and block-list services with `Exchange.run`,
system status lists and block lists of one type with `Exchange.gather`, and block uploads
with `Exchange.upload`. Here the same code runs on a recording session, whose surroundings
can answer anything and fail at any moment:

* `run_ok`, `run_sends`, `run_sends_once` — a service that succeeds returns what an accepted
  reply to its own request means; it sends only that request, and a service that may change
  something sends it at most once unless the caller allowed mutating retries.
* `gather_ok` — a fragmented reply is, in order, the payloads of accepted replies to the
  first request and to one request per further fragment, the last of which said so.
* `upload_ok` — an uploaded block is, in order, the fragments of accepted replies on the
  upload the PLC started, as long as the PLC declared it, and the PLC confirmed its end.
-/

namespace LeanS7.Exchange

section Run
variable {α ρ : Type} {around : SessionSurroundings} {service : Service α ρ}

/-- **A service returns what a reply to its own request means.** -/
theorem run_ok {retries : Nat} {t t' : Trace} {value : α}
    (h : run (recordingSession around) service retries t = .ok value t') :
    Served service around.maxStale (maxSends service around.allow retries) value t.log t'.log :=
  (call_run (around := around) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) retries t).2 _ _ h

/-- **A service sends only its own request**, `maxSends` times at most, whatever happens. -/
theorem run_sends (service : Service α ρ) (retries : Nat) (t : Trace) :
    ∃ frames, Tried service (maxSends service around.allow retries) frames ∧
      sends (after (run (recordingSession around) service retries t)).log = sends t.log ++ frames :=
  (call_run (around := around) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) retries t).1

/-- **A service that may change something is sent at most once**, whatever fails, unless the
    caller allowed mutating retries: starting or stopping the CPU, deleting a block, setting
    the clock or a password. -/
theorem run_sends_once (changes : service.safety = .potentiallyMutating) (careful : around.allow = false)
    (retries : Nat) (t : Trace) :
    sends (after (run (recordingSession around) service retries t)).log = sends t.log ∨
    ∃ reference bytes, service.request reference = .ok bytes ∧
      sends (after (run (recordingSession around) service retries t)).log = sends t.log ++ [bytes] := by
  obtain ⟨frames, tried, sent⟩ := run_sends (around := around) service retries t
  have once : maxSends service around.allow retries = 1 := by
    rw [maxSends, changes, careful]; rfl
  rw [once] at tried
  rcases tried with rfl | ⟨reference, bytes, k, request, few, rfl⟩
  · exact .inl (by rw [sent, List.append_nil])
  · match k, few with
    | 0, _ => exact .inl (by rw [sent]; simp)
    | 1, _ => exact .inr ⟨reference, bytes, request, sent⟩

end Run

theorem orMalformed_ok [Repr ε] {result : Except ε α} {t t' : Trace} {value : α}
    (h : (orMalformed result : TraceM α) t = .ok value t') : result = .ok value ∧ t' = t := by
  obtain ⟨same, rfl⟩ := orThrow_ok h
  exact ⟨mapError_ok same, rfl⟩

/-! ## Fragmented replies -/

/-- `data` is what the replies hold from this one on: `first` for the first, and otherwise
    the one after the reply numbered `sequence`. Every fragment but the last says that more
    follows, and all carry the same data-unit reference. -/
inductive Gathered (service : Fragmented) (maxStale times : Nat) :
    (first : Bool) → UInt8 → Option UInt8 → ByteArray → List Event → List Event → Prop
  | last {first : Bool} {sequence unit : UInt8} {dataUnit : Option UInt8} {response : S7.UserDataResponse}
      {payload : ByteArray} {log log' : List Event} :
      Served (service.next first sequence) maxStale times response log log' →
      S7.correlateUserDataFragment dataUnit response = .ok unit → service.payload first response = .ok payload →
      response.hasMoreData = false →
      Gathered service maxStale times first sequence dataUnit payload log log'
  | more {first : Bool} {sequence unit : UInt8} {dataUnit : Option UInt8} {response : S7.UserDataResponse}
      {payload rest : ByteArray} {log log₁ log' : List Event} :
      Served (service.next first sequence) maxStale times response log log₁ →
      S7.correlateUserDataFragment dataUnit response = .ok unit → service.payload first response = .ok payload →
      response.hasMoreData = true →
      Gathered service maxStale times false response.sequence (some unit) rest log₁ log' →
      Gathered service maxStale times first sequence dataUnit (payload ++ rest) log log'

theorem Served.within {service : Service α ρ} {maxStale few many : Nat} {value : α} {log log' : List Event}
    (le : few ≤ many) (h : Served service maxStale few value log log') :
    Served service maxStale many value log log' := by
  obtain ⟨reference, bytes, response, k, request, some, count, tail⟩ := h
  exact ⟨reference, bytes, response, k, request, some, Nat.le_trans count le, tail⟩

theorem gather_from {around : SessionSurroundings} {service : Fragmented} {retries maximum fragments : Nat}
    {state : UserDataAssembly.State maximum fragments} {sequence : UInt8} {dataUnit : Option UInt8} {t t' : Trace}
    {data : ByteArray}
    (h : gather (recordingSession around) service retries state sequence dataUnit t = .ok data t') :
    ∃ rest, Gathered service around.maxStale (retries + 1) (state.count == 0) sequence dataUnit rest t.log t'.log ∧
      data = state.data ++ rest := by
  induction left : fragments - state.count using Nat.strongRecOn generalizing state sequence dataUnit t with
  | _ n ih =>
  rw [gather] at h
  obtain ⟨response, t₁, ran, h₁⟩ := run_bind_ok h
  obtain ⟨unit, t₂, same, h₂⟩ := run_bind_ok h₁
  obtain ⟨payload, t₃, held, h₃⟩ := run_bind_ok h₂
  obtain ⟨step, t₄, accepted, h₄⟩ := run_bind_ok h₃
  clear h h₁ h₂ h₃
  obtain ⟨matched, rfl⟩ := orThrow_ok same
  obtain ⟨holds, rfl⟩ := orThrow_ok held
  obtain ⟨-, rfl⟩ := orMalformed_ok accepted
  have served : Served (service.next (state.count == 0) sequence) around.maxStale (retries + 1) response
      t.log t₄.log := by
    refine (run_ok ran).within ?_
    show (if state.count == 0 then retries else 0) + 1 ≤ retries + 1
    split <;> omega
  split at h₄
  · rename_i more
    have fewer : fragments - step.after.count < n := by
      have := step.count; have := step.after.countBounded; omega
    obtain ⟨rest, gathered, whole⟩ := ih _ fewer h₄ rfl
    have later : (step.after.count == 0) = false := by rw [step.count]; rfl
    rw [later] at gathered
    exact ⟨_, .more served (mapError_ok matched) holds more gathered, by
      rw [whole, step.order, ByteArray.append_assoc]⟩
  · rename_i done
    cases h₄
    exact ⟨_, .last served (mapError_ok matched) holds (by simpa using done), step.order⟩

/-- **A fragmented reply holds the payloads of the replies to its own requests**, in order,
    from the first to the one that said it was the last. -/
theorem gather_ok {around : SessionSurroundings} {service : Fragmented} {retries maximum fragments : Nat}
    {t t' : Trace} {data : ByteArray}
    (h : gather (recordingSession around) service retries (UserDataAssembly.empty maximum fragments) 0 none t =
      .ok data t') :
    Gathered service around.maxStale (retries + 1) true 0 none data t.log t'.log := by
  obtain ⟨rest, gathered, whole⟩ := gather_from h
  have same : data = rest := by rw [whole]; exact ByteArray.empty_append
  exact same ▸ gathered

/-! ## Uploads -/

/-- `data` is what the fragments of the upload `uploadId` hold, up to the last one. -/
inductive Fragments (uploadId : UInt8) (maxStale : Nat) : ByteArray → List Event → List Event → Prop
  | last {fragment : S7.UploadFragment} {log log' : List Event} :
      Served (uploadFragmentService uploadId) maxStale 1 fragment log log' → fragment.isLast = true →
      Fragments uploadId maxStale fragment.data log log'
  | more {fragment : S7.UploadFragment} {rest : ByteArray} {log log₁ log' : List Event} :
      Served (uploadFragmentService uploadId) maxStale 1 fragment log log₁ → fragment.isLast = false →
      Fragments uploadId maxStale rest log₁ log' →
      Fragments uploadId maxStale (fragment.data ++ rest) log log'

theorem accept_expected {maximum : Nat} {state : Upload.State maximum} {fragment : S7.UploadFragment}
    {step : Upload.Step state fragment} (h : Upload.accept state fragment = .ok step) :
    step.after.expected = state.expected := by
  unfold Upload.accept at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' (first | contradiction | split at h)
  all_goals (cases h; rfl)

theorem run_once {service : Service α ρ} {around : SessionSurroundings} {t t' : Trace} {value : α}
    (h : run (recordingSession around) service 0 t = .ok value t') :
    Served service around.maxStale 1 value t.log t'.log := by
  refine (run_ok h).within ?_
  unfold maxSends
  split <;> exact Nat.le_refl _

theorem uploadFragments_ok {around : SessionSurroundings} {uploadId : UInt8} {maximum limit : Nat}
    {state after : Upload.State maximum} {t t' : Trace}
    (h : uploadFragments (recordingSession around) uploadId limit state t = .ok after t') :
    ∃ rest, Fragments uploadId around.maxStale rest t.log t'.log ∧
      after.assembly.data = state.assembly.data ++ rest ∧ after.expected = state.expected := by
  induction limit generalizing state t with
  | zero => cases h
  | succ limit ih =>
    unfold uploadFragments at h
    obtain ⟨fragment, t₁, ran, h₁⟩ := run_bind_ok h
    obtain ⟨step, t₂, accepted, h₂⟩ := run_bind_ok h₁
    clear h h₁
    obtain ⟨taken, rfl⟩ := orThrow_ok accepted
    have expected := accept_expected (mapError_ok taken)
    split at h₂
    · rename_i last
      cases h₂
      exact ⟨_, .last (run_once ran) last, step.data_eq, expected⟩
    · rename_i more
      obtain ⟨rest, fragments, whole, declared⟩ := ih h₂
      exact ⟨_, .more (run_once ran) (by simpa using more) fragments,
        by rw [whole, step.data_eq, ByteArray.append_assoc], declared.trans expected⟩

theorem tryCatch_ok {x : TraceM α} {handle : IO.Error → TraceM α} {t t' : Trace} {value : α}
    (fails : ∀ error t₁ t₂ value, handle error t₁ ≠ .ok value t₂) (h : tryCatch x handle t = .ok value t') :
    x t = .ok value t' := by
  have same : tryCatch x handle t = match x t with
      | .ok value t₁ => .ok value t₁
      | .error error t₁ => handle error t₁ := by
    show EStateM.tryCatch x handle t = _
    unfold EStateM.tryCatch
    cases x t <;> rfl
  rw [same] at h
  cases hx : x t with
  | ok value t₁ => rw [hx] at h; exact h
  | error error t₁ => rw [hx] at h; exact absurd h (fails _ _ _ _)

theorem start_empty {maximum : Nat} {expected : Option Nat} {state : Upload.State maximum}
    (h : Upload.start maximum expected = .ok state) :
    state.assembly.data = .empty ∧ state.expected = expected := by
  unfold Upload.start at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' (first | contradiction | split at h)
  all_goals (cases h; exact ⟨rfl, rfl⟩)

theorem finish_data {maximum : Nat} {state after : Upload.State maximum} (h : Upload.finish state = .ok after) :
    after.assembly = state.assembly := by
  unfold Upload.finish at h
  repeat' (first | contradiction | split at h)
  all_goals (cases h; rfl)

/-- **An uploaded block holds the fragments the PLC sent for it**, in order, on the upload the
    PLC started for this block. It has the size the PLC declared, if it declared one, and the
    PLC confirmed the end of the upload. -/
theorem upload_ok {around : SessionSurroundings} {blockType : S7.BlockType} {number retries maximum : Nat}
    {t t' : Trace} {data : ByteArray}
    (h : upload (recordingSession around) blockType number retries maximum t = .ok data t') :
    ∃ started log₁ log₂,
      Served (startUploadService blockType number) around.maxStale
        (maxSends (startUploadService blockType number) around.allow retries) started t.log log₁ ∧
      Fragments started.uploadId around.maxStale data log₁ log₂ ∧
      Served (endUploadService started.uploadId) around.maxStale 1 () log₂ t'.log ∧
      ∀ size, started.loadSize = some size → data.size = size := by
  unfold upload at h
  obtain ⟨started, t₁, begun, h₁⟩ := run_bind_ok h
  obtain ⟨transferred, t₂, fragments, h₂⟩ := run_bind_ok h₁
  obtain ⟨_, t₃, ended, h₃⟩ := run_bind_ok h₂
  obtain ⟨completed, t₄, finished, h₄⟩ := run_bind_ok h₃
  clear h h₁ h₂ h₃
  obtain ⟨complete, rfl⟩ := orThrow_ok finished
  cases h₄
  have fragments := tryCatch_ok (fun error t₁ t₂ value same => by
    obtain ⟨_, _, _, same⟩ := run_bind_ok same
    cases same) fragments
  obtain ⟨ready, t₅, opened, fragments'⟩ := run_bind_ok fragments
  clear fragments
  obtain ⟨open_, rfl⟩ := orThrow_ok opened
  obtain ⟨empty, declared⟩ := start_empty (mapError_ok open_)
  obtain ⟨rest, held, whole, expected⟩ := uploadFragments_ok fragments'
  have complete := mapError_ok complete
  have same : completed.assembly.data = rest := by
    rw [finish_data complete, whole, empty]; exact ByteArray.empty_append
  refine ⟨started, _, _, run_ok begun, same ▸ held, run_once ended, fun size given => ?_⟩
  exact Upload.finish_exact transferred completed size (by rw [expected, declared, given]) complete

end LeanS7.Exchange
