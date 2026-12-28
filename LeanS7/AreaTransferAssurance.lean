import LeanS7.AreaTransfer
import LeanS7.ExchangeAssurance
import LeanS7.IOPlanAssurance

/-!
# Which requests an area read or write sends, and where its bytes come from

`Client.readArea` and `Client.writeArea` run `Exchange.readArea` and `Exchange.writeArea` on
the client's socket. Here the same code runs on a recording session, whose surroundings can
answer anything, fail at any moment, and hand out any PDU length and references:

* `readArea_ok` — the bytes of a successful read are, in order, the payloads of accepted
  replies (`Exchange.Answered`) to the read requests of the planned ranges
  (`MultiValidation.chunkRanges`), which cover the elements asked for exactly once.
* `writeArea_ok` — a successful write sent every planned piece of the payload
  (`IOPlan.writePlan`) to its range, in order, and the PLC acknowledged each.
* `writeArea_sends` — however a write ends, it sent only the first pieces of that plan, in
  order, each at most once unless the caller allowed mutating retries.
-/

namespace LeanS7.Exchange

/-- What happens around a session, chosen freely. -/
structure SessionSurroundings extends Surroundings where
  reference : Nat → UInt16
  pduLength : Nat → UInt16
  maxStale : Nat
  allow : Bool

def recordingSession (around : SessionSurroundings) : Session TraceM Unit where
  toLink := recordingLink around.toSurroundings
  freshReference := fun t => .ok (around.reference t.clock) { t with clock := t.clock + 1 }
  pduLength := fun t => .ok (around.pduLength t.clock) t
  maxStale := around.maxStale
  allowMutatingRetries := around.allow

theorem orThrow_ok {result : Except IO.Error α} {t t' : Trace} {value : α}
    (h : (orThrow result : TraceM α) t = .ok value t') : result = .ok value ∧ t' = t := by
  cases result with
  | ok result => cases h; exact ⟨rfl, rfl⟩
  | error error => cases h

theorem orThrow_after (result : Except IO.Error α) (t : Trace) :
    after ((orThrow result : TraceM α) t) = t := by
  cases result <;> rfl

theorem mapError_ok {f : ε → ε'} {result : Except ε α} {value : α}
    (h : result.mapError f = .ok value) : result = .ok value := by
  cases result with
  | ok result => cases h; rfl
  | error error => cases h

/-- How often a service's request may be sent. -/
def maxSends (service : Service α ρ) (allow : Bool) (retries : Nat) : Nat :=
  (if retryPermitted service.safety allow then retries else 0) + 1

/-- A service ran: its request was sent, at most `times` times, and `value` is what its
    reply means. The reply answered that request (`Answered`). -/
def Served (service : Service α ρ) (maxStale times : Nat) (value : α) (log log' : List Event) : Prop :=
  ∃ (reference : UInt16) (bytes : ByteArray) (response : ρ) (k : Nat),
    service.request reference = .ok bytes ∧ 1 ≤ k ∧ k ≤ times ∧
    sends log' = sends log ++ List.replicate k bytes ∧
    service.reply reference response = .ok value ∧
    ∃ (events : List Event) (stale : List ByteArray) (raw : ByteArray),
      log' = log ++ events ++ [.sent bytes] ++ stale.map .received ++ [.received raw] ∧
      stale.length ≤ maxStale ∧ (∀ other ∈ stale, Stale reference other) ∧
      S7.decodePduReference raw = .ok reference ∧ service.interpret raw = .ok response

/-- `frames` is what one run of a service sent: nothing, or its request `times` times at most. -/
def Tried (service : Service α ρ) (times : Nat) (frames : List ByteArray) : Prop :=
  frames = [] ∨ ∃ reference bytes k, service.request reference = .ok bytes ∧ k ≤ times ∧
    frames = List.replicate k bytes

/-- `x` records nothing, and gives only results with `P`. -/
def Checks (x : TraceM α) (P : α → Prop) : Prop :=
  ∀ t, (after (x t)).log = t.log ∧ ∀ value t', x t = .ok value t' → P value

theorem Checks.bind {x : TraceM α} {f : α → TraceM β} {P : α → Prop} {Q : β → Prop} (first : Checks x P)
    (next : ∀ a, P a → Checks (f a) Q) : Checks (x >>= f) Q := by
  intro t
  obtain ⟨log, holds⟩ := first t
  rw [bind_run]
  cases h : x t with
  | error e t₁ => rw [h] at log; exact ⟨log, fun _ _ h => by cases h⟩
  | ok a t₁ =>
    rw [h] at log
    obtain ⟨log', holds'⟩ := next a (holds a t₁ h) t₁
    exact ⟨log'.trans log, holds'⟩

theorem Checks.pure {P : α → Prop} {a : α} (h : P a) : Checks (Pure.pure a) P :=
  fun _ => ⟨rfl, fun _ _ same => by cases same; exact h⟩

theorem Checks.throw {P : α → Prop} (error : IO.Error) : Checks (throw error : TraceM α) P :=
  fun _ => ⟨rfl, fun _ _ h => by cases h⟩

theorem Checks.orThrow (result : Except IO.Error α) : Checks (orThrow result : TraceM α) fun a => result = .ok a := by
  cases result with
  | ok a => exact .pure rfl
  | error error => exact .throw error

theorem Checks.orInvalid (result : Except S7.EncodeError α) :
    Checks (orInvalid result : TraceM α) fun a => result = .ok a :=
  fun t => ⟨(Checks.orThrow _ t).1, fun a t' h => mapError_ok ((Checks.orThrow _ t).2 a t' h)⟩

section Call
variable {around : SessionSurroundings} {service : Service α ρ} {beforeSend onReplay : TraceM Unit}

theorem prepareCall_checks : Checks (prepareCall (recordingSession around) service)
    fun made => service.request made.1 = .ok made.2 := by
  unfold prepareCall
  refine .bind (P := fun _ => True) (fun _ => ⟨rfl, fun _ _ _ => trivial⟩) fun reference _ =>
    .bind (.orInvalid _) fun bytes request =>
    .bind (P := fun _ => True) (fun _ => ⟨rfl, fun _ _ _ => trivial⟩) fun pduLength _ => ?_
  split
  · exact .throw _
  split
  · exact .throw _
  exact .bind (P := fun _ => True)
    (fun t => ⟨((effect_log around.toSurroundings t.up [] t).1).trans (List.append_nil _), fun _ _ _ => trivial⟩)
    fun _ _ => .pure request

/-- One service sends its own request and nothing else, `maxSends` times at most, whatever
    happens; when it succeeds, its value is what the reply to that request means. -/
theorem call_run (before : Quiet beforeSend) (replay : Quiet onReplay) (retries : Nat) (t : Trace) :
    (∃ frames, Tried service (maxSends service around.allow retries) frames ∧
      sends (after (call (recordingSession around) service retries beforeSend onReplay t)).log =
        sends t.log ++ frames) ∧
    ∀ value t', call (recordingSession around) service retries beforeSend onReplay t = .ok value t' →
      Served service around.maxStale (maxSends service around.allow retries) value t.log t'.log := by
  unfold call
  rw [bind_run]
  obtain ⟨log, request⟩ := prepareCall_checks (around := around) (service := service) t
  cases hp : prepareCall (recordingSession around) service t with
  | error error t₁ =>
    rw [hp] at log
    exact ⟨⟨[], .inl rfl, by rw [List.append_nil]; exact congrArg sends log⟩, fun _ _ h => by cases h⟩
  | ok made t₁ =>
    rw [hp] at log
    have same : t₁.log = t.log := log
    have request := request made t₁ hp
    simp only
    rw [bind_run]
    obtain ⟨⟨k, few, sent⟩, outcome⟩ := exchange_run (around := around.toSurroundings)
      (request := serviceRequest (recordingSession around) service made.1 made.2 beforeSend onReplay)
      before replay service.safety around.allow retries false t₁
    rw [same] at sent outcome
    have tried : Tried service (maxSends service around.allow retries) (List.replicate k made.2) :=
      .inr ⟨made.1, made.2, k, request, few, rfl⟩
    change sends (after (exchange (recordingSession around).toLink
      (serviceRequest (recordingSession around) service made.1 made.2 beforeSend onReplay) service.safety
      (recordingSession around).allowMutatingRetries retries false t₁)).log = _ at sent
    change Outcome _ _ (exchange (recordingSession around).toLink
      (serviceRequest (recordingSession around) service made.1 made.2 beforeSend onReplay) service.safety
      (recordingSession around).allowMutatingRetries retries false t₁) at outcome
    cases he : exchange (recordingSession around).toLink
        (serviceRequest (recordingSession around) service made.1 made.2 beforeSend onReplay) service.safety
        (recordingSession around).allowMutatingRetries retries false t₁ with
    | error error t₂ => rw [he] at sent; exact ⟨⟨_, tried, sent⟩, fun _ _ h => by cases h⟩
    | ok response t₂ =>
      rw [he] at sent outcome
      refine ⟨⟨_, tried, by simp only [orThrow_after]; exact sent⟩, fun value t' h => ?_⟩
      obtain ⟨replied, rfl⟩ := orThrow_ok h
      obtain ⟨events, stale, raw, log, count, others, reference, interpreted⟩ := outcome
      refine ⟨made.1, made.2, response, k, request, ?_, few, sent, mapError_ok replied,
        events, stale, raw, log, count, others, reference, mapError_ok interpreted⟩
      have lengths := congrArg List.length (sent.symm.trans (congrArg sends log))
      simp only [sends_append, List.length_append, List.length_replicate] at lengths
      have one : (sends [Event.sent made.2]).length = 1 := rfl
      change _ = _ + (sends [Event.sent made.2]).length + _ + _ at lengths
      simp only [one] at lengths
      omega

end Call

/-! ## Reading -/

/-- `data` is what the replies to the reads of `ranges` hold, in order. -/
inductive ReadPieces (maxStale times : Nat) : List S7.MemoryRange → ByteArray → List Event → List Event → Prop
  | nil (log : List Event) : ReadPieces maxStale times [] .empty log log
  | cons {range : S7.MemoryRange} {ranges : List S7.MemoryRange} {rest : ByteArray} {log log₁ log' : List Event}
      (piece : { data : ByteArray // data.size = range.count * range.area.elementSize }) :
      Served (readService range) maxStale times piece log log₁ →
      ReadPieces maxStale times ranges rest log₁ log' →
      ReadPieces maxStale times (range :: ranges) (piece.val ++ rest) log log'

theorem ReadPieces.cast_data {e a b : Nat} (same : a = b)
    (type : Chunking.ReadAssembly e b = Chunking.ReadAssembly e a) (assembled : Chunking.ReadAssembly e a) :
    (type.mpr assembled).data = assembled.data := by
  subst same; rfl

theorem ReadPieces.cast_data' {e a b : Nat} (same : a = b)
    (type : Chunking.ReadAssembly e a = Chunking.ReadAssembly e b) (assembled : Chunking.ReadAssembly e a) :
    (type.mp assembled).data = assembled.data := by
  subst same; rfl

theorem readAreaLoop_ok {around : SessionSurroundings} {area : S7.Area} {dbNumber : UInt16} {start total : Nat}
    {consumed : Nat} {chunks : List Nat} {result : Chunking.ReadAssembly area.elementSize consumed} {retries bound : Nat}
    (within : retries ≤ bound) {t t' : Trace}
    {assembled : Chunking.ReadAssembly area.elementSize (consumed + chunks.sum)}
    (h : IOPlan.readAreaLoop area dbNumber start
      (fun range retries => call (recordingSession around) (readService range) retries (pure ()) (pure ()))
      consumed chunks result retries t = .ok assembled t') :
    ∃ data, ReadPieces around.maxStale (bound + 1)
        (MultiValidation.chunkRanges { area, dbNumber, start, count := total } chunks consumed) data t.log t'.log ∧
      assembled.data = result.data ++ data := by
  induction chunks generalizing consumed retries t with
  | nil =>
    simp only [IOPlan.readAreaLoop] at h
    cases h
    exact ⟨.empty, .nil _, by rw [ByteArray.append_empty]; exact ReadPieces.cast_data (by simp) _ _⟩
  | cons count rest ih =>
    simp only [IOPlan.readAreaLoop] at h
    obtain ⟨piece, t₁, first, h⟩ := run_bind_ok h
    obtain ⟨others, t₂, next, h⟩ := run_bind_ok h
    obtain ⟨value, rfl⟩ := EStateM.Result.ok.inj h
    obtain ⟨data, pieces, same⟩ := ih (Nat.zero_le _) next
    have served := (call_run (around := around) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) retries t).2 _ _ first
    refine ⟨piece.val ++ data,
      .cons (range := { area, dbNumber, start := start + consumed, count }) piece ?_ pieces, ?_⟩
    · obtain ⟨reference, bytes, response, k, request, some, few, tail⟩ := served
      exact ⟨reference, bytes, response, k, request, some, by
        change k ≤ retries + 1 at few
        exact Nat.le_trans few (Nat.succ_le_succ within), tail⟩
    · rw [← value, ReadPieces.cast_data (by simp), ReadPieces.cast_data' (by simp [Nat.add_assoc]), same, Chunking.ReadAssembly.append_data,
        ByteArray.append_assoc]

/-- **The bytes of a successful read come from the replies to its own planned requests**:
    they are, in order, what accepted replies to the reads of the planned ranges hold. The
    ranges are contiguous and cover the `count` elements at `start` once. -/
theorem readArea_ok {around : SessionSurroundings} {area : S7.Area} {dbNumber : UInt16} {start count retries : Nat}
    {t t' : Trace} {data : { data : ByteArray // data.size = count * area.elementSize }}
    (h : readArea (recordingSession around) area dbNumber start count retries t = .ok data t') :
    ∃ ranges, ReadPieces around.maxStale (retries + 1) ranges data.val t.log t'.log ∧
      MultiValidation.elementsOf ranges = List.range' start count ∧
      ∀ range ∈ ranges, range.area = area ∧ range.dbNumber = dbNumber := by
  unfold readArea at h
  split at h
  · rename_i none
    cases h
    subst none
    exact ⟨[], .nil _, by simp [MultiValidation.elementsOf], by simp⟩
  · obtain ⟨_, t₁, valid, h⟩ := run_bind_ok h
    obtain ⟨pduLength, t₂, negotiated, h⟩ := run_bind_ok h
    have log₁ : t₁.log = t.log := by
      have := (Checks.orInvalid (MultiValidation.range { area, dbNumber, start, count }) t).1
      rw [valid] at this; exact this
    cases negotiated
    split at h
    · cases h
    · rename_i fits
      obtain ⟨assembled, t₃, looped, h⟩ := run_bind_ok h
      cases h
      obtain ⟨data, pieces, same⟩ := readAreaLoop_ok (total := count) (Nat.le_refl _) looped
      rw [log₁] at pieces
      refine ⟨MultiValidation.chunkRanges { area, dbNumber, start, count }
        (Chunking.counts count (MultiValidation.readMaximum (around.pduLength t₁.clock).toNat area)), ?_, ?_,
        fun range member => MultiValidation.chunkRanges_area { area, dbNumber, start, count } _ _ range member⟩
      · show ReadPieces _ _ _ assembled.data _ _
        rw [same]
        simpa [Chunking.ReadAssembly.empty] using pieces
      · rw [MultiValidation.chunkRanges_elements, Chunking.counts_sum _ _ fits, Nat.add_zero]

/-! ## Writing -/

/-- One planned write: the range, its piece of the payload and where that piece starts. -/
abbrev Piece := S7.MemoryRange × ByteArray × Nat

/-- Every piece of a plan was written: its request was sent, `times` times at most, and the
    PLC's reply to it says it was written. -/
inductive WrittenPieces (maxStale times : Nat) : List Piece → List Event → List Event → Prop
  | nil (log : List Event) : WrittenPieces maxStale times [] log log
  | cons {range : S7.MemoryRange} {bytes : ByteArray} {offset : Nat} {plan : List Piece} {log log₁ log' : List Event} :
      Served (writeService range bytes) maxStale times () log log₁ →
      WrittenPieces maxStale times plan log₁ log' →
      WrittenPieces maxStale times ((range, bytes, offset) :: plan) log log'

/-- `frames` are write requests of the first pieces of a plan, in order, each `times` times
    at most, and none after a piece that was not sent. -/
inductive SentPieces (times : Nat) : List Piece → List ByteArray → Prop
  | none (plan : List Piece) : SentPieces times plan []
  | last {range : S7.MemoryRange} {bytes : ByteArray} {offset : Nat} {plan : List Piece} {frames : List ByteArray} :
      Tried (writeService range bytes) times frames → SentPieces times ((range, bytes, offset) :: plan) frames
  | next {range : S7.MemoryRange} {bytes request : ByteArray} {offset k : Nat} {reference : UInt16}
      {plan : List Piece} {frames : List ByteArray} :
      (writeService range bytes).request reference = .ok request → 1 ≤ k → k ≤ times → SentPieces times plan frames →
      SentPieces times ((range, bytes, offset) :: plan) (List.replicate k request ++ frames)

/-- The notes a client takes about its writes neither send nor touch the connection. -/
structure QuietNotes (notes : WriteNotes TraceM) : Prop where
  sending : ∀ range offset, Quiet (notes.sending range offset)
  replaying : Quiet notes.replaying
  acknowledged : Quiet notes.acknowledged

/-- How often a write may be sent. -/
def writeSends (allow : Bool) (retries : Nat) : Nat := (if allow then retries else 0) + 1

theorem maxSends_write (range : S7.MemoryRange) (bytes : ByteArray) (allow : Bool) {retries bound : Nat}
    (within : retries ≤ bound) : maxSends (writeService range bytes) allow retries ≤ writeSends allow bound := by
  cases allow
  · exact Nat.le_refl _
  · exact Nat.succ_le_succ within

theorem Tried.more {service : Service α ρ} {few many : Nat} {frames : List ByteArray} (le : few ≤ many)
    (h : Tried service few frames) : Tried service many frames :=
  h.imp id fun ⟨reference, bytes, k, request, count, same⟩ => ⟨reference, bytes, k, request, Nat.le_trans count le, same⟩

section Write
variable {around : SessionSurroundings} {notes : WriteNotes TraceM}

theorem writeChunk_run (quiet : QuietNotes notes) (range : S7.MemoryRange) (bytes : ByteArray)
    {retries bound : Nat} (within : retries ≤ bound) (offset : Nat) (t : Trace) :
    (∃ frames, Tried (writeService range bytes) (writeSends around.allow bound) frames ∧
      sends (after (writeChunk (recordingSession around) notes range bytes retries offset t)).log =
        sends t.log ++ frames) ∧
    ∀ t', writeChunk (recordingSession around) notes range bytes retries offset t = .ok () t' →
      Served (writeService range bytes) around.maxStale (writeSends around.allow bound) () t.log t'.log := by
  obtain ⟨⟨frames, tried, sent⟩, served⟩ := call_run (around := around) (service := writeService range bytes)
    (quiet.sending range offset) quiet.replaying retries t
  have fewer := maxSends_write range bytes around.allow within
  unfold writeChunk
  rw [bind_run]
  cases hc : call (recordingSession around) (writeService range bytes) retries (notes.sending range offset)
      notes.replaying t with
  | error error t₁ => rw [hc] at sent; exact ⟨⟨frames, tried.more fewer, sent⟩, fun _ h => by cases h⟩
  | ok value t₁ =>
    rw [hc] at sent
    have same := (quiet.acknowledged t₁).1
    refine ⟨⟨frames, tried.more fewer, (congrArg sends same).trans sent⟩, fun t' h => ?_⟩
    change notes.acknowledged t₁ = _ at h
    rw [h] at same
    have same : t'.log = t₁.log := same
    obtain ⟨reference, request, response, k, made, some, few, tail⟩ := served value t₁ hc
    rw [same]
    exact ⟨reference, request, response, k, made, some, Nat.le_trans few fewer, tail⟩

theorem writeAreaLoop_run (quiet : QuietNotes notes) (area : S7.Area) (dbNumber : UInt16) (start total : Nat)
    (payload : ByteArray) (offset : Nat) (chunks : List Nat)
    (coverage : offset + chunks.sum * area.elementSize = payload.size) {retries bound : Nat} (within : retries ≤ bound)
    (t : Trace) :
    let plan := IOPlan.writePlan { area, dbNumber, start, count := total } payload chunks offset
    let result := IOPlan.writeAreaLoop area dbNumber start payload (writeChunk (recordingSession around) notes)
      offset chunks coverage retries t
    (∃ frames, SentPieces (writeSends around.allow bound) plan frames ∧
      sends (after result).log = sends t.log ++ frames) ∧
    ∀ t', result = .ok () t' →
      WrittenPieces around.maxStale (writeSends around.allow bound) plan t.log t'.log := by
  induction chunks generalizing offset retries t with
  | nil =>
    simp only [IOPlan.writeAreaLoop, IOPlan.writePlan]
    exact ⟨⟨[], .none _, (List.append_nil _).symm⟩, fun t' h => by cases h; exact .nil _⟩
  | cons count rest ih =>
    simp only [IOPlan.writeAreaLoop, IOPlan.writePlan, Chunking.writeSlice]
    rw [bind_run]
    obtain ⟨⟨frames, tried, sent⟩, served⟩ := writeChunk_run (around := around) quiet
      { area, dbNumber, start := start + offset / area.elementSize, count }
      (payload.extract offset (offset + count * area.elementSize)) within offset t
    cases hw : writeChunk (recordingSession around) notes
        { area, dbNumber, start := start + offset / area.elementSize, count }
        (payload.extract offset (offset + count * area.elementSize)) retries offset t with
    | error error t₁ => rw [hw] at sent; exact ⟨⟨frames, .last tried, sent⟩, fun _ h => by cases h⟩
    | ok _ t₁ =>
      have done := served t₁ hw
      obtain ⟨⟨more, others, sent'⟩, written⟩ := ih (offset + count * area.elementSize)
        (by rw [← coverage, List.sum_cons, Nat.add_mul, Nat.add_assoc]) (Nat.zero_le _) t₁
      obtain ⟨reference, request, response, k, made, some, few, log, _⟩ := id done
      refine ⟨⟨List.replicate k request ++ more, .next made some few others, ?_⟩, fun t' h => .cons done (written t' h)⟩
      rw [← List.append_assoc, ← log]
      exact sent'

/-- What a write of `payload` to element `start` plans: the pieces that fit `pduLength`. -/
def areaWritePlan (area : S7.Area) (dbNumber : UInt16) (start : Nat) (payload : ByteArray) (pduLength : UInt16) :
    List Piece :=
  IOPlan.writePlan { area, dbNumber, start, count := payload.size / area.elementSize } payload
    (Chunking.counts (payload.size / area.elementSize) (MultiValidation.writeMaximum pduLength.toNat area)) 0

theorem writeArea_run (quiet : QuietNotes notes) (area : S7.Area) (dbNumber : UInt16) (start : Nat)
    (payload : ByteArray) (retries : Nat) (t : Trace) :
    ∃ pduLength, (∃ frames, SentPieces (writeSends around.allow retries)
        (areaWritePlan area dbNumber start payload pduLength) frames ∧
      sends (after (writeArea (recordingSession around) notes area dbNumber start payload retries t)).log =
        sends t.log ++ frames) ∧
    ∀ t', writeArea (recordingSession around) notes area dbNumber start payload retries t = .ok () t' →
      payload.isEmpty = true ∨
      (payload.size % area.elementSize = 0 ∧ MultiValidation.writeMaximum pduLength.toNat area ≠ 0 ∧
        WrittenPieces around.maxStale (writeSends around.allow retries)
          (areaWritePlan area dbNumber start payload pduLength) t.log t'.log) := by
  have stopped : ∀ {pduLength : UInt16} {t' : Trace}, t'.log = t.log → ∃ frames,
      SentPieces (writeSends around.allow retries) (areaWritePlan area dbNumber start payload pduLength) frames ∧
        sends t'.log = sends t.log ++ frames :=
    fun same => ⟨[], .none _, by rw [same, List.append_nil]⟩
  unfold writeArea
  split
  · rename_i empty
    exact ⟨0, stopped rfl, fun _ _ => .inl empty⟩
  split
  · exact ⟨0, stopped rfl, fun _ h => by cases h⟩
  rename_i aligned
  have aligned : payload.size % area.elementSize = 0 := by omega
  rw [bind_run]
  have log₁ := (Checks.orInvalid (MultiValidation.range
    { area, dbNumber, start, count := payload.size / area.elementSize }) t).1
  cases hv : (orInvalid (MultiValidation.range
      { area, dbNumber, start, count := payload.size / area.elementSize }) : TraceM Unit) t with
  | error error t₁ => rw [hv] at log₁; exact ⟨0, stopped log₁, fun _ h => by cases h⟩
  | ok _ t₁ =>
    rw [hv] at log₁
    have log₁ : t₁.log = t.log := log₁
    refine ⟨around.pduLength t₁.clock, ?_⟩
    simp only
    rw [bind_run]
    change _ ∧ _
    simp only [recordingSession]
    split
    · exact ⟨stopped log₁, fun _ h => by cases h⟩
    rename_i fits
    rw [bind_run]
    have log₂ := (Checks.orInvalid (MultiValidation.writeFits (around.pduLength t₁.clock).toNat
      { area, dbNumber, start, count := payload.size / area.elementSize }) t₁).1
    cases hf : (orInvalid (MultiValidation.writeFits (around.pduLength t₁.clock).toNat
        { area, dbNumber, start, count := payload.size / area.elementSize }) : TraceM Unit) t₁ with
    | error error t₂ => rw [hf] at log₂; exact ⟨stopped (log₂.trans log₁), fun _ h => by cases h⟩
    | ok _ t₂ =>
      rw [hf] at log₂
      have same : t₂.log = t.log := Eq.trans log₂ log₁
      obtain ⟨sent, written⟩ := writeAreaLoop_run (around := around) quiet area dbNumber start
        (payload.size / area.elementSize) payload 0
        (Chunking.counts (payload.size / area.elementSize)
          (MultiValidation.writeMaximum (around.pduLength t₁.clock).toNat area))
        (by
          have := Nat.div_add_mod payload.size area.elementSize
          rw [Chunking.counts_sum _ _ fits, Nat.zero_add, Nat.mul_comm]
          omega) (Nat.le_refl retries) t₂
      rw [same] at sent written
      exact ⟨sent, fun t' h => .inr ⟨aligned, fits, written t' h⟩⟩

/-- **A write sends only its own planned pieces**, in order, however it ends: each piece
    `writeSends` times at most, so once unless the caller allowed mutating retries, and a
    piece only after the PLC acknowledged the one before. -/
theorem writeArea_sends (quiet : QuietNotes notes) (area : S7.Area) (dbNumber : UInt16) (start : Nat)
    (payload : ByteArray) (retries : Nat) (t : Trace) :
    ∃ pduLength frames, SentPieces (writeSends around.allow retries)
        (areaWritePlan area dbNumber start payload pduLength) frames ∧
      sends (after (writeArea (recordingSession around) notes area dbNumber start payload retries t)).log =
        sends t.log ++ frames := by
  obtain ⟨pduLength, ⟨frames, sent⟩, -⟩ := writeArea_run (around := around) quiet area dbNumber start payload retries t
  exact ⟨pduLength, frames, sent⟩

/-- **A successful write wrote the whole payload**: every planned piece was sent and the PLC
    acknowledged it, and the pieces are the payload, in order. -/
theorem writeArea_ok (quiet : QuietNotes notes) {area : S7.Area} {dbNumber : UInt16} {start : Nat}
    {payload : ByteArray} {retries : Nat} {t t' : Trace}
    (h : writeArea (recordingSession around) notes area dbNumber start payload retries t = .ok () t') :
    payload.isEmpty = true ∨ ∃ plan, WrittenPieces around.maxStale (writeSends around.allow retries) plan t.log t'.log ∧
      plan.foldr (fun piece bytes => piece.2.1 ++ bytes) .empty = payload ∧
      MultiValidation.elementsOf (plan.map (·.1)) = List.range' start (payload.size / area.elementSize) := by
  obtain ⟨pduLength, -, written⟩ := writeArea_run (around := around) quiet area dbNumber start payload retries t
  rcases written t' h with empty | ⟨aligned, fits, done⟩
  · exact .inl empty
  · refine .inr ⟨_, done, ?_, ?_⟩
    · unfold areaWritePlan
      rw [IOPlan.writePlan_bytes, Chunking.writeSlices_eq_extract, Chunking.counts_sum _ _ fits]
      have := Nat.div_add_mod payload.size area.elementSize
      have whole : 0 + payload.size / area.elementSize * area.elementSize = payload.size := by
        rw [Nat.zero_add, Nat.mul_comm]; omega
      show payload.extract 0 (0 + payload.size / area.elementSize * area.elementSize) = payload
      rw [whole]
      simp
    · unfold areaWritePlan
      have := IOPlan.writePlan_ranges { area, dbNumber, start, count := payload.size / area.elementSize } payload
        (Chunking.counts (payload.size / area.elementSize) (MultiValidation.writeMaximum pduLength.toNat area)) 0
      rw [Nat.zero_mul] at this
      rw [this, MultiValidation.chunkRanges_elements, Chunking.counts_sum _ _ fits, Nat.add_zero]

end Write

end LeanS7.Exchange
