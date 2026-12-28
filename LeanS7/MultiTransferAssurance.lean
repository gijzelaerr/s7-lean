import LeanS7.AreaTransferAssurance
import LeanS7.MultiTransfer

/-!
# Which requests a multi-item read or write sends, and where its results come from

`Client.readMulti` and `Client.writeMulti` run `Exchange.readMany` and `Exchange.writeMany`
on the client's socket. Here the same code runs on a recording session, whose surroundings
can answer anything, fail at any moment, and change the PDU length between requests:

* `readMany_ok` — the results of a successful read are, in order, those of accepted replies
  (`Exchange.Served`) to requests that carry the ranges in order, each in one request, or
  alone in its planned chunks. `readMany_size`: one result per range.
* `writeMany_ok`, `writeMany_size` — the same for a write.
* `writeMany_sends` — however a write ends, it sent only requests that carry the first
  items in order, each request at most once unless the caller allowed mutating retries.
-/

namespace LeanS7.Exchange

theorem Served.more {service : Service α ρ} {maxStale few many : Nat} {value : α} {log log' : List Event}
    (le : few ≤ many) (h : Served service maxStale few value log log') :
    Served service maxStale many value log log' := by
  obtain ⟨reference, bytes, response, k, request, some, count, tail⟩ := h
  exact ⟨reference, bytes, response, k, request, some, Nat.le_trans count le, tail⟩

theorem onlyResult_ok {results : Array α} {t t' : Trace} {value : α}
    (h : (onlyResult results : TraceM α) t = .ok value t') : results[0]? = some value ∧ t' = t := by
  unfold onlyResult at h
  cases found : results[0]? with
  | none => rw [found] at h; cases h
  | some result => rw [found] at h; cases h; exact ⟨rfl, rfl⟩

theorem onlyResult_after (results : Array α) (t : Trace) :
    after ((onlyResult results : TraceM α) t) = t := by
  unfold onlyResult
  cases results[0]? <;> rfl

theorem array_eq_singleton {results : Array α} {value : α} (one : results.size = 1)
    (first : results[0]? = some value) : results = #[value] := by
  obtain ⟨list⟩ := results
  match list, one, first with
  | [_], _, first => simp at first; rw [first]

theorem Served.read_size {ranges : Array S7.MemoryRange} {results : Array S7.ReadItemResult} {maxStale times : Nat}
    {log log' : List Event} (h : Served (readManyService ranges) maxStale times results log log') :
    results.size = ranges.size := by
  obtain ⟨reference, _, response, _, _, _, _, _, replied, _⟩ := h
  exact S7.decodeAreaReadMany_size reference ranges response results replied

theorem Served.write_size {items : Array S7.WriteItem} {results : Array S7.WriteItemResult} {maxStale times : Nat}
    {log log' : List Event} (h : Served (writeManyService items) maxStale times results log log') :
    results.size = items.size := by
  obtain ⟨reference, _, response, _, _, _, _, _, replied, _⟩ := h
  exact (S7.decodeAreaWriteMany_contract reference items.size response results replied).1

/-! ## The batching loop -/

/-- How a batching loop over `pending` that started with `results` at `log` ended. -/
def LoopEnds {α R : Type} (Done : List α → List R → List Event → List Event → Prop)
    (Stopped : List α → List Event → List Event → Prop) (pending : List α) (results : Array R) (log : List Event) :
    EStateM.Result IO.Error Trace (Array R) → Prop
  | .ok all t' => ∃ more, all.toList = results.toList ++ more ∧ Done pending more log t'.log
  | .error _ t' => Stopped pending log t'.log

/-- What the batching loop does, from what each of its requests does: `Done` for items that
    all have their result, `Stopped` for a loop that failed among them. -/
theorem batchLoop_run {α R : Type} {around : SessionSurroundings}
    {plan : Nat → (pending : List α) → { p : List α × List α // p.1 ++ p.2 = pending }}
    {single : Nat → α → Nat → Nat → TraceM R} {batch : List α → Nat → Nat → TraceM (Array R)} {bound : Nat}
    {Done : List α → List R → List Event → List Event → Prop} {Stopped : List α → List Event → List Event → Prop}
    (none : ∀ log, Done [] [] log log)
    (alone : ∀ p x rest retries done t, retries ≤ bound → match single p x retries done t with
      | .ok result t₁ => (∀ results log, Done rest results t₁.log log → Done (x :: rest) (result :: results) t.log log) ∧
          ∀ log, Stopped rest t₁.log log → Stopped (x :: rest) t.log log
      | .error _ t₁ => Stopped (x :: rest) t.log t₁.log)
    (together : ∀ items rest retries done t, retries ≤ bound → match batch items retries done t with
      | .ok results t₁ =>
          (∀ others log, Done rest others t₁.log log → Done (items ++ rest) (results.toList ++ others) t.log log) ∧
          ∀ log, Stopped rest t₁.log log → Stopped (items ++ rest) t.log log
      | .error _ t₁ => Stopped (items ++ rest) t.log t₁.log)
    (pending : List α) (results : Array R) (retries : Nat) (within : retries ≤ bound) (t : Trace) :
    LoopEnds Done Stopped pending results t.log
      (IOPlan.batchLoop (do pure (← (recordingSession around).pduLength).toNat) plan single batch
        pending results retries t) := by
  induction size : pending.length using Nat.strongRecOn generalizing pending results retries t with
  | _ n ih =>
  match pending with
  | [] =>
    rw [IOPlan.batchLoop]
    exact ⟨[], (List.append_nil _).symm, none _⟩
  | x :: rest =>
    rw [IOPlan.batchLoop, bind_run]
    have length : (do pure (← (recordingSession around).pduLength).toNat : TraceM Nat) t =
        .ok (around.pduLength t.clock).toNat t := rfl
    rw [length]
    simp only
    generalize (around.pduLength t.clock).toNat = p
    suffices step : ∀ step : TraceM (Array R), step = _ →
        LoopEnds Done Stopped (x :: rest) results t.log (step t) from step _ rfl
    intro step next
    split at next
    · subst next
      rw [bind_run]
      have once := alone p x rest retries results.size t within
      cases h : single p x retries results.size t with
      | error error t₁ => rw [h] at once; exact once
      | ok result t₁ =>
        rw [h] at once
        have later := ih rest.length (by simp at size; omega) rest (results.push result) 0 (Nat.zero_le _) t₁ rfl
        simp only
        revert later
        generalize IOPlan.batchLoop _ plan single batch rest (results.push result) 0 t₁ = ended
        intro later
        cases ended with
        | ok all t₂ =>
          obtain ⟨more, same, done⟩ := later
          exact ⟨result :: more, by simpa using same, once.1 _ _ done⟩
        | error error t₂ => exact once.2 _ later
    · rename_i y ys planned
      have part := (plan p (x :: rest)).property
      rw [planned] at part
      subst next
      rw [bind_run]
      have once := together (y :: ys) (plan p (x :: rest)).val.2 retries results.size t within
      rw [part] at once
      cases h : batch (y :: ys) retries results.size t with
      | error error t₁ => rw [h] at once; exact once
      | ok fresh t₁ =>
        rw [h] at once
        have shorter : (plan p (x :: rest)).val.2.length < n := by
          have := congrArg List.length part
          simp only [List.length_append, List.length_cons] at this size
          omega
        have later := ih _ shorter (plan p (x :: rest)).val.2 (results ++ fresh) 0 (Nat.zero_le _) t₁ rfl
        simp only
        revert later
        generalize IOPlan.batchLoop _ plan single batch (plan p (x :: rest)).val.2 (results ++ fresh) 0 t₁ = ended
        intro later
        cases ended with
        | ok all t₂ =>
          obtain ⟨more, same, done⟩ := later
          exact ⟨fresh.toList ++ more, by simpa using same, once.1 _ _ done⟩
        | error error t₂ => exact once.2 _ later

/-! ## Reading -/

/-- `result` is what the replies to the reads of `chunks`, each alone in its request, make of
    one item: their bytes in order, or the code of the first one the PLC refused. -/
inductive ChunksRead (maxStale times : Nat) :
    List S7.MemoryRange → S7.ReadItemResult → List Event → List Event → Prop
  | nil (log : List Event) : ChunksRead maxStale times [] (.success .empty) log log
  | refused {chunk : S7.MemoryRange} {rest : List S7.MemoryRange} {code : UInt8} {log log' : List Event} :
      Served (readManyService #[chunk]) maxStale times #[.failure code] log log' →
      ChunksRead maxStale times (chunk :: rest) (.failure code) log log'
  | later {chunk : S7.MemoryRange} {rest : List S7.MemoryRange} {bytes : ByteArray} {code : UInt8}
      {log log₁ log' : List Event} :
      Served (readManyService #[chunk]) maxStale times #[.success bytes] log log₁ →
      ChunksRead maxStale times rest (.failure code) log₁ log' →
      ChunksRead maxStale times (chunk :: rest) (.failure code) log log'
  | success {chunk : S7.MemoryRange} {rest : List S7.MemoryRange} {bytes others : ByteArray}
      {log log₁ log' : List Event} :
      Served (readManyService #[chunk]) maxStale times #[.success bytes] log log₁ →
      ChunksRead maxStale times rest (.success others) log₁ log' →
      ChunksRead maxStale times (chunk :: rest) (.success (bytes ++ others)) log log'

/-- `results` are, in order, what the replies to requests for `ranges` hold: requests that
    carry several of them, or one alone in its planned chunks. -/
inductive ReadItems (maxStale times : Nat) :
    List S7.MemoryRange → List S7.ReadItemResult → List Event → List Event → Prop
  | nil (log : List Event) : ReadItems maxStale times [] [] log log
  | batch {ranges rest : List S7.MemoryRange} {results : Array S7.ReadItemResult} {others : List S7.ReadItemResult}
      {log log₁ log' : List Event} :
      Served (readManyService ranges.toArray) maxStale times results log log₁ →
      ReadItems maxStale times rest others log₁ log' →
      ReadItems maxStale times (ranges ++ rest) (results.toList ++ others) log log'
  | alone {range : S7.MemoryRange} {rest : List S7.MemoryRange} {result : S7.ReadItemResult}
      {others : List S7.ReadItemResult} {maximum : Nat} {log log₁ log' : List Event} :
      maximum ≠ 0 →
      ChunksRead maxStale times (MultiValidation.chunkRanges range (Chunking.counts range.count maximum))
        result log log₁ →
      ReadItems maxStale times rest others log₁ log' →
      ReadItems maxStale times (range :: rest) (result :: others) log log'

section Read
variable {around : SessionSurroundings}

theorem readBatch_ok {ranges : List S7.MemoryRange} {retries bound : Nat} (within : retries ≤ bound) {t t' : Trace}
    {results : Array S7.ReadItemResult} (h : readBatch (recordingSession around) ranges retries t = .ok results t') :
    Served (readManyService ranges.toArray) around.maxStale (bound + 1) results t.log t'.log := by
  have served := (call_run (around := around) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) retries t).2 _ _ h
  exact served.more (Nat.succ_le_succ within)

theorem readChunksLoop_ok {chunks : List S7.MemoryRange} {payload : ByteArray} {retries bound : Nat}
    (within : retries ≤ bound) {t t' : Trace} {result : S7.ReadItemResult}
    (h : IOPlan.readChunksLoop (m := TraceM)
      (fun chunk retries => do onlyResult (← readBatch (recordingSession around) [chunk] retries))
      chunks payload retries t = .ok result t') :
    ∃ read, ChunksRead around.maxStale (bound + 1) chunks read t.log t'.log ∧
      result = match read with
        | .success bytes => .success (payload ++ bytes)
        | .failure code => .failure code := by
  induction chunks generalizing payload retries t with
  | nil =>
    simp only [IOPlan.readChunksLoop] at h
    cases h
    exact ⟨_, .nil _, by simp⟩
  | cons chunk rest ih =>
    simp only [IOPlan.readChunksLoop] at h
    obtain ⟨one, t₁, first, h⟩ := run_bind_ok h
    obtain ⟨results, t₂, sent, first⟩ := run_bind_ok first
    have served := readBatch_ok within sent
    obtain ⟨found, rfl⟩ := onlyResult_ok first
    have single : results = #[one] := array_eq_singleton served.read_size found
    subst single
    cases one with
    | failure code => cases h; exact ⟨_, .refused served, rfl⟩
    | success bytes =>
      obtain ⟨read, others, same⟩ := ih (Nat.zero_le _) h
      cases read with
      | failure code => exact ⟨_, .later served others, same⟩
      | success more => exact ⟨_, .success served others, by rw [same]; simp [ByteArray.append_assoc]⟩

/-- **The results of a successful multi-item read come from the replies to its own
    requests**, and those carry the ranges in order, each once. -/
theorem readMany_ok {ranges : List S7.MemoryRange} {retries : Nat} {t t' : Trace}
    {results : Array S7.ReadItemResult}
    (h : readMany (recordingSession around) ranges retries t = .ok results t') :
    ReadItems around.maxStale (retries + 1) ranges results.toList t.log t'.log := by
  have run := batchLoop_run (around := around) (bound := retries)
    (plan := fun pduLength pending =>
      let plan := planReadBatch pduLength pending
      ⟨(plan.selected, plan.remaining), plan.partition⟩)
    (single := fun pduLength range retries _ => readAlone (recordingSession around) pduLength range retries)
    (batch := fun batch retries _ => readBatch (recordingSession around) batch retries)
    (Done := ReadItems around.maxStale (retries + 1)) (Stopped := fun _ _ _ => True) .nil
    (fun p range rest tries _ t within => by
      split
      · rename_i result t₁ one
        refine ⟨fun others log more => ?_, fun _ _ => trivial⟩
        unfold readAlone at one
        split at one
        · cases one
        · rename_i fits
          obtain ⟨read, chunks, same⟩ := readChunksLoop_ok within one
          have same : result = read := by rw [same]; cases read <;> simp
          exact .alone fits (same ▸ chunks) more
      · trivial)
    (fun items rest tries _ t within => by
      split
      · rename_i results t₁ one
        exact ⟨fun _ _ more => .batch (readBatch_ok within one) more, fun _ _ => trivial⟩
      · trivial)
    ranges #[] retries (Nat.le_refl _) t
  change LoopEnds _ _ _ _ _ (readMany (recordingSession around) ranges retries t) at run
  rw [h] at run
  obtain ⟨more, same, done⟩ := run
  rw [same]
  simpa using done

theorem ReadItems.length {maxStale times : Nat} {ranges : List S7.MemoryRange} {results : List S7.ReadItemResult}
    {log log' : List Event} (h : ReadItems maxStale times ranges results log log') :
    results.length = ranges.length := by
  induction h with
  | nil => rfl
  | batch served _ ih =>
    have := served.read_size
    simp_all
  | alone _ _ _ ih => simp [ih]

/-- One result per range. -/
theorem readMany_size {ranges : List S7.MemoryRange} {retries : Nat} {t t' : Trace}
    {results : Array S7.ReadItemResult}
    (h : readMany (recordingSession around) ranges retries t = .ok results t') : results.size = ranges.length := by
  simpa using (readMany_ok h).length

end Read

/-! ## Writing -/

/-- The write request of one planned piece of an item. -/
def pieceService (piece : Piece) : Service (Array S7.WriteItemResult) :=
  writeManyService #[{ range := piece.1, payload := piece.2.1 }]

/-- `result` is what the PLC made of writing the pieces of one item, each alone in its
    request, up to the first it refused. -/
inductive ChunksWritten (maxStale times : Nat) :
    List Piece → S7.WriteItemResult → List Event → List Event → Prop
  | nil (log : List Event) : ChunksWritten maxStale times [] .success log log
  | refused {piece : Piece} {rest : List Piece} {code : UInt8} {log log' : List Event} :
      Served (pieceService piece) maxStale times #[.failure code] log log' →
      ChunksWritten maxStale times (piece :: rest) (.failure code) log log'
  | next {piece : Piece} {rest : List Piece} {result : S7.WriteItemResult} {log log₁ log' : List Event} :
      Served (pieceService piece) maxStale times #[.success] log log₁ →
      ChunksWritten maxStale times rest result log₁ log' →
      ChunksWritten maxStale times (piece :: rest) result log log'

/-- The pieces of an item that is written alone; `IOPlan.writePlan_ranges` and
    `IOPlan.writePlan_bytes` say that they cover it. -/
def itemPlan (item : S7.WriteItem) (maximum : Nat) : List Piece :=
  IOPlan.writePlan item.range item.payload (Chunking.counts item.range.count maximum) 0

/-- `results` are, in order, what the replies to the writes of `items` hold. -/
inductive WrittenItems (maxStale times : Nat) :
    List S7.WriteItem → List S7.WriteItemResult → List Event → List Event → Prop
  | nil (log : List Event) : WrittenItems maxStale times [] [] log log
  | batch {items rest : List S7.WriteItem} {results : Array S7.WriteItemResult} {others : List S7.WriteItemResult}
      {log log₁ log' : List Event} :
      Served (writeManyService items.toArray) maxStale times results log log₁ →
      WrittenItems maxStale times rest others log₁ log' →
      WrittenItems maxStale times (items ++ rest) (results.toList ++ others) log log'
  | alone {item : S7.WriteItem} {rest : List S7.WriteItem} {result : S7.WriteItemResult}
      {others : List S7.WriteItemResult} {maximum : Nat} {log log₁ log' : List Event} :
      maximum ≠ 0 → ChunksWritten maxStale times (itemPlan item maximum) result log log₁ →
      WrittenItems maxStale times rest others log₁ log' →
      WrittenItems maxStale times (item :: rest) (result :: others) log log'

/-- `frames` are write requests of the first pieces of an item, in order, each `times` times
    at most. -/
inductive SentChunks (times : Nat) : List Piece → List ByteArray → Prop
  | none (plan : List Piece) : SentChunks times plan []
  | last {piece : Piece} {rest : List Piece} {frames : List ByteArray} :
      Tried (pieceService piece) times frames → SentChunks times (piece :: rest) frames
  | next {piece : Piece} {rest : List Piece} {first frames : List ByteArray} :
      Tried (pieceService piece) times first → first ≠ [] → SentChunks times rest frames →
      SentChunks times (piece :: rest) (first ++ frames)

/-- `frames` are write requests that carry the first of `items`, in order: several at once,
    or one alone in its planned pieces. Each is sent `times` times at most, and none after a
    request that was not sent. -/
inductive SentItems (times : Nat) : List S7.WriteItem → List ByteArray → Prop
  | none (items : List S7.WriteItem) : SentItems times items []
  | last {items rest : List S7.WriteItem} {frames : List ByteArray} :
      Tried (writeManyService items.toArray) times frames → SentItems times (items ++ rest) frames
  | next {items rest : List S7.WriteItem} {first frames : List ByteArray} :
      Tried (writeManyService items.toArray) times first → first ≠ [] → SentItems times rest frames →
      SentItems times (items ++ rest) (first ++ frames)
  | alone {item : S7.WriteItem} {rest : List S7.WriteItem} {maximum : Nat} {pieces frames : List ByteArray} :
      maximum ≠ 0 → SentChunks times (itemPlan item maximum) pieces → SentItems times rest frames →
      SentItems times (item :: rest) (pieces ++ frames)

/-- The notes a client takes about its multi-item writes neither send nor touch the connection. -/
structure QuietManyNotes (notes : ManyNotes TraceM) : Prop where
  sending : ∀ items first offset, Quiet (notes.sending items first offset)
  replaying : Quiet notes.replaying
  acknowledged : ∀ results, Quiet (notes.acknowledged results)

theorem Served.sent {service : Service α ρ} {maxStale times : Nat} {value : α} {log log' : List Event}
    (h : Served service maxStale times value log log') :
    ∃ frames, Tried service times frames ∧ frames ≠ [] ∧ sends log' = sends log ++ frames := by
  obtain ⟨reference, bytes, _, k, request, some, few, sent, _⟩ := h
  exact ⟨_, .inr ⟨reference, bytes, k, request, few, rfl⟩, by simp; omega, sent⟩

section Write
variable {around : SessionSurroundings} {notes : ManyNotes TraceM}

theorem writeBatch_run (quiet : QuietManyNotes notes) (items : List S7.WriteItem) {retries bound : Nat}
    (within : retries ≤ bound) (first offset : Nat) (t : Trace) :
    (∃ frames, Tried (writeManyService items.toArray) (writeSends around.allow bound) frames ∧
      sends (after (writeBatch (recordingSession around) notes items retries first offset t)).log =
        sends t.log ++ frames) ∧
    ∀ results t', writeBatch (recordingSession around) notes items retries first offset t = .ok results t' →
      Served (writeManyService items.toArray) around.maxStale (writeSends around.allow bound) results t.log t'.log := by
  obtain ⟨⟨frames, tried, sent⟩, served⟩ := call_run (around := around) (service := writeManyService items.toArray)
    (quiet.sending items.toArray first offset) quiet.replaying retries t
  have fewer : maxSends (writeManyService items.toArray) around.allow retries ≤ writeSends around.allow bound := by
    cases around.allow
    · exact Nat.le_refl _
    · exact Nat.succ_le_succ within
  unfold writeBatch
  rw [bind_run]
  cases hc : call (recordingSession around) (writeManyService items.toArray) retries
      (notes.sending items.toArray first offset) notes.replaying t with
  | error error t₁ => rw [hc] at sent; exact ⟨⟨frames, tried.more fewer, sent⟩, fun _ _ h => by cases h⟩
  | ok results t₁ =>
    rw [hc] at sent
    have same := (quiet.acknowledged results t₁).1
    simp only
    rw [bind_run]
    cases hn : notes.acknowledged results t₁ with
    | error error t₂ =>
      rw [hn] at same
      exact ⟨⟨frames, tried.more fewer, (congrArg sends same).trans sent⟩, fun _ _ h => by cases h⟩
    | ok _ t₂ =>
      rw [hn] at same
      have same : t₂.log = t₁.log := same
      refine ⟨⟨frames, tried.more fewer, (congrArg sends same).trans sent⟩, fun value t' h => ?_⟩
      cases h
      rw [same]
      exact (served results t₁ hc).more fewer

theorem writeChunksLoop_run (quiet : QuietManyNotes notes) (item : S7.WriteItem) (index offset : Nat)
    (chunks : List Nat) {retries bound : Nat} (within : retries ≤ bound) (t : Trace) :
    let plan := IOPlan.writePlan item.range item.payload chunks offset
    let result := IOPlan.writeChunksLoop (m := TraceM)
      (fun chunk retries chunkByteOffset => do
        onlyResult (← writeBatch (recordingSession around) notes [chunk] retries index chunkByteOffset))
      item offset chunks retries t
    (∃ frames, SentChunks (writeSends around.allow bound) plan frames ∧
      sends (after result).log = sends t.log ++ frames) ∧
    ∀ value t', result = .ok value t' →
      ChunksWritten around.maxStale (writeSends around.allow bound) plan value t.log t'.log := by
  induction chunks generalizing offset retries t with
  | nil =>
    simp only [IOPlan.writeChunksLoop, IOPlan.writePlan]
    exact ⟨⟨[], .none _, (List.append_nil _).symm⟩, fun _ _ h => by cases h; exact .nil _⟩
  | cons count rest ih =>
    simp only [IOPlan.writeChunksLoop, IOPlan.writePlan]
    rw [bind_run, bind_run]
    obtain ⟨⟨frames, tried, sent⟩, served⟩ := writeBatch_run (around := around) quiet
      [{ range := { item.range with start := item.range.start + offset / item.range.area.elementSize, count },
         payload := item.payload.extract offset (offset + count * item.range.area.elementSize) }]
      within index offset t
    cases hw : writeBatch (recordingSession around) notes
        [{ range := { item.range with start := item.range.start + offset / item.range.area.elementSize, count },
           payload := item.payload.extract offset (offset + count * item.range.area.elementSize) }]
        retries index offset t with
    | error error t₁ => rw [hw] at sent; exact ⟨⟨frames, .last tried, sent⟩, fun _ _ h => by cases h⟩
    | ok results t₁ =>
      rw [hw] at sent
      have done := served results t₁ hw
      have one : results.size = 1 := done.write_size
      simp only
      cases ho : (onlyResult results : TraceM S7.WriteItemResult) t₁ with
      | error error t₂ =>
        have same := onlyResult_after results t₁
        rw [ho] at same
        have same : t₂ = t₁ := same
        subst same
        exact ⟨⟨frames, .last tried, sent⟩, fun _ _ h => by cases h⟩
      | ok first t₂ =>
        obtain ⟨found, rfl⟩ := onlyResult_ok ho
        have single := array_eq_singleton one found
        subst single
        cases first with
        | failure code => exact ⟨⟨frames, .last tried, sent⟩, fun _ _ h => by cases h; exact .refused done⟩
        | success =>
          obtain ⟨⟨more, others, sent'⟩, written⟩ := ih (offset + count * item.range.area.elementSize)
            (Nat.zero_le _) t₂
          obtain ⟨frames', tried', some, sent''⟩ := done.sent
          refine ⟨⟨frames' ++ more, .next tried' some others, ?_⟩, fun value t' h => .next done (written value t' h)⟩
          rw [← List.append_assoc, ← sent'']
          exact sent'

theorem writeMany_run (quiet : QuietManyNotes notes) (items : List S7.WriteItem) (retries : Nat) (t : Trace) :
    match writeMany (recordingSession around) notes items retries t with
    | .ok results t' => WrittenItems around.maxStale (writeSends around.allow retries) items results.toList
          t.log t'.log ∧
        ∃ frames, SentItems (writeSends around.allow retries) items frames ∧ sends t'.log = sends t.log ++ frames
    | .error _ t' =>
        ∃ frames, SentItems (writeSends around.allow retries) items frames ∧ sends t'.log = sends t.log ++ frames := by
  have run := batchLoop_run (around := around) (bound := retries)
    (plan := fun pduLength pending =>
      let plan := planWriteBatch pduLength pending
      ⟨(plan.selected, plan.remaining), plan.partition⟩)
    (single := fun pduLength item retries done =>
      writeAlone (recordingSession around) notes pduLength item retries done)
    (batch := fun batch retries done => writeBatch (recordingSession around) notes batch retries done 0)
    (Done := fun items results log log' =>
      WrittenItems around.maxStale (writeSends around.allow retries) items results log log' ∧
        ∃ frames, SentItems (writeSends around.allow retries) items frames ∧ sends log' = sends log ++ frames)
    (Stopped := fun items log log' =>
      ∃ frames, SentItems (writeSends around.allow retries) items frames ∧ sends log' = sends log ++ frames)
    (fun log => ⟨.nil log, [], .none _, (List.append_nil _).symm⟩)
    (fun p item rest tries index t within => by
      by_cases fits : MultiValidation.writeMaximum p item.range.area = 0
      · have refused : writeAlone (recordingSession around) notes p item tries index =
            throw (ClientError.invalidInput "negotiated PDU cannot hold a multi-write item") := ite_eq_left fits
        rw [refused]
        exact ⟨[], .none _, (List.append_nil _).symm⟩
      · have planned : writeAlone (recordingSession around) notes p item tries index = _ := ite_eq_right fits
        rw [planned]
        obtain ⟨⟨frames, chunks, sent⟩, written⟩ := writeChunksLoop_run (around := around) quiet item index 0
          (Chunking.counts item.range.count (MultiValidation.writeMaximum p item.range.area)) within t
        split
        · rename_i result t₁ one
          rw [one] at sent
          have sent : sends t₁.log = sends t.log ++ frames := sent
          have append : ∀ log, (∃ more, SentItems (writeSends around.allow retries) rest more ∧
              sends log = sends t₁.log ++ more) →
              ∃ all, SentItems (writeSends around.allow retries) (item :: rest) all ∧ sends log = sends t.log ++ all :=
            fun log ⟨more, others, later⟩ =>
              ⟨frames ++ more, .alone fits chunks others, by rw [later, sent, List.append_assoc]⟩
          exact ⟨fun _ log ⟨more, later⟩ => ⟨.alone fits (written _ _ one) more, append log later⟩, append⟩
        · rename_i error t₁ one
          rw [one] at sent
          exact ⟨frames ++ [], .alone fits chunks (.none _), by rw [List.append_nil]; exact sent⟩)
    (fun items rest tries index t within => by
      obtain ⟨⟨frames, tried, sent⟩, served⟩ := writeBatch_run (around := around) quiet items within index 0 t
      split
      · rename_i results t₁ one
        have done := served _ _ one
        obtain ⟨frames, tried, some, sent⟩ := done.sent
        have append : ∀ log, (∃ more, SentItems (writeSends around.allow retries) rest more ∧
            sends log = sends t₁.log ++ more) →
            ∃ all, SentItems (writeSends around.allow retries) (items ++ rest) all ∧ sends log = sends t.log ++ all :=
          fun log ⟨more, others, later⟩ =>
            ⟨frames ++ more, .next tried some others, by rw [later, sent, List.append_assoc]⟩
        exact ⟨fun _ log ⟨more, later⟩ => ⟨.batch done more, append log later⟩, append⟩
      · rename_i error t₁ one
        rw [one] at sent
        exact ⟨frames, .last tried, sent⟩)
    items #[] retries (Nat.le_refl _) t
  change LoopEnds _ _ _ _ _ (writeMany (recordingSession around) notes items retries t) at run
  cases h : writeMany (recordingSession around) notes items retries t with
  | ok results t' =>
    rw [h] at run
    obtain ⟨more, same, done⟩ := run
    have same : results.toList = more := by simpa using same
    simp only [same]
    exact done
  | error error t' => rw [h] at run; exact run

/-- **A successful multi-item write has the PLC's answer for every item**: its results are,
    in order, those of accepted replies to requests that carry the items in order. -/
theorem writeMany_ok (quiet : QuietManyNotes notes) {items : List S7.WriteItem} {retries : Nat} {t t' : Trace}
    {results : Array S7.WriteItemResult}
    (h : writeMany (recordingSession around) notes items retries t = .ok results t') :
    WrittenItems around.maxStale (writeSends around.allow retries) items results.toList t.log t'.log := by
  have run := writeMany_run (around := around) quiet items retries t
  rw [h] at run
  exact run.1

/-- **A multi-item write sends only its own items**, in order, however it ends: each request
    `writeSends` times at most, so once unless the caller allowed mutating retries. -/
theorem writeMany_sends (quiet : QuietManyNotes notes) (items : List S7.WriteItem) (retries : Nat) (t : Trace) :
    ∃ frames, SentItems (writeSends around.allow retries) items frames ∧
      sends (after (writeMany (recordingSession around) notes items retries t)).log = sends t.log ++ frames := by
  have run := writeMany_run (around := around) quiet items retries t
  cases h : writeMany (recordingSession around) notes items retries t with
  | ok results t' => rw [h] at run; exact run.2
  | error error t' => rw [h] at run; exact run

theorem WrittenItems.length {maxStale times : Nat} {items : List S7.WriteItem} {results : List S7.WriteItemResult}
    {log log' : List Event} (h : WrittenItems maxStale times items results log log') :
    results.length = items.length := by
  induction h with
  | nil => rfl
  | batch served _ ih =>
    have := served.write_size
    simp_all
  | alone _ _ _ ih => simp [ih]

/-- One result per item. -/
theorem writeMany_size (quiet : QuietManyNotes notes) {items : List S7.WriteItem} {retries : Nat} {t t' : Trace}
    {results : Array S7.WriteItemResult}
    (h : writeMany (recordingSession around) notes items retries t = .ok results t') :
    results.size = items.length := by
  simpa using (writeMany_ok quiet h).length

end Write

end LeanS7.Exchange
