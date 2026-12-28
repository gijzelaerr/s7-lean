import LeanS7.MultiValidation

/-!
How `Client.readMulti` and `Client.writeMulti` split their items over requests: each time the
longest batch of the pending items that fits the negotiated PDU, both the request and its
reply. `MultiTransfer` sends the batches.
-/

namespace LeanS7

def readResponseContribution (range : S7.MemoryRange) : Nat :=
  let size := range.count * range.area.elementSize
  4 + size + size % 2

def takeReadBatch (pduLength : Nat) : List S7.MemoryRange →
    Nat → Nat → Nat → List S7.MemoryRange → List S7.MemoryRange × List S7.MemoryRange
  | [], _, _, _, selected => (selected.reverse, [])
  | pending@(range :: rest), count, requestSize, responseSize, selected =>
      let nextRequestSize := requestSize + 12
      let nextResponseSize := responseSize + readResponseContribution range
      if range.count > 0 && MultiValidation.readLengthRepresentable range && count < S7.maxItemCount &&
          nextRequestSize ≤ pduLength && nextResponseSize ≤ pduLength then
        takeReadBatch pduLength rest (count + 1) nextRequestSize nextResponseSize (range :: selected)
      else
        (selected.reverse, pending)

/-- Read batching returns an order-preserving prefix and suffix partition: no
    requested range is lost, duplicated, or reordered. -/
theorem takeReadBatch_preserves_order (pduLength : Nat)
    (pending : List S7.MemoryRange) (count requestSize responseSize : Nat)
    (selected : List S7.MemoryRange) :
    let result := takeReadBatch pduLength pending count requestSize responseSize selected
    result.1 ++ result.2 = selected.reverse ++ pending := by
  induction pending generalizing count requestSize responseSize selected with
  | nil => simp [takeReadBatch]
  | cons range rest ih =>
      simp only [takeReadBatch]
      split
      · simpa [List.reverse_cons, List.append_assoc] using
          ih (count + 1) (requestSize + 12)
            (responseSize + readResponseContribution range) (range :: selected)
      · simp

/-- A read batch never exceeds the classic S7 item-count limit. -/
theorem takeReadBatch_count_le (pduLength : Nat)
    (pending : List S7.MemoryRange) (count requestSize responseSize : Nat)
    (selected : List S7.MemoryRange) (hselected : selected.length = count)
    (hcount : count ≤ S7.maxItemCount) :
    let result := takeReadBatch pduLength pending count requestSize responseSize selected
    result.1.length ≤ S7.maxItemCount := by
  induction pending generalizing count requestSize responseSize selected with
  | nil => simpa [takeReadBatch, hselected] using hcount
  | cons range rest ih =>
      simp only [takeReadBatch]
      split
      case isTrue hcondition =>
        have hproperties := hcondition
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hproperties
        apply ih (count + 1) (requestSize + 12)
          (responseSize + readResponseContribution range) (range :: selected)
        · simp [hselected]
        · exact Nat.add_one_le_iff.mpr hproperties.1.1.2
      case isFalse =>
        simpa [hselected] using hcount

/-- The request size represented by a selected read batch stays within the
    negotiated PDU budget. -/
theorem takeReadBatch_request_size_le (pduLength base : Nat)
    (pending : List S7.MemoryRange) (count requestSize responseSize : Nat)
    (selected : List S7.MemoryRange) (hselected : selected.length = count)
    (hrequest : requestSize = base + 12 * count)
    (hrequestLe : requestSize ≤ pduLength) :
    let result := takeReadBatch pduLength pending count requestSize responseSize selected
    base + 12 * result.1.length ≤ pduLength := by
  induction pending generalizing count requestSize responseSize selected with
  | nil => simpa [takeReadBatch, hselected, hrequest] using hrequestLe
  | cons range rest ih =>
      simp only [takeReadBatch]
      split
      case isTrue hcondition =>
        have hproperties := hcondition
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hproperties
        apply ih (count + 1) (requestSize + 12)
          (responseSize + readResponseContribution range) (range :: selected)
        · simp [hselected]
        · rw [hrequest]
          omega
        · exact hproperties.1.2
      case isFalse =>
        simpa [hselected, hrequest] using hrequestLe

def readResponseContributions (ranges : List S7.MemoryRange) : Nat :=
  (ranges.map readResponseContribution).sum

@[simp] theorem readResponseContributions_reverse (ranges : List S7.MemoryRange) :
    readResponseContributions ranges.reverse = readResponseContributions ranges := by
  simp [readResponseContributions, List.map_reverse, List.sum_reverse]

/-- The response size represented by a selected read batch stays within the
    negotiated PDU budget. -/
theorem takeReadBatch_response_size_le (pduLength base : Nat)
    (pending : List S7.MemoryRange) (count requestSize responseSize : Nat)
    (selected : List S7.MemoryRange)
    (hresponse : responseSize = base + readResponseContributions selected)
    (hresponseLe : responseSize ≤ pduLength) :
    let result := takeReadBatch pduLength pending count requestSize responseSize selected
    base + readResponseContributions result.1 ≤ pduLength := by
  induction pending generalizing count requestSize responseSize selected with
  | nil => simpa [takeReadBatch, hresponse] using hresponseLe
  | cons range rest ih =>
      simp only [takeReadBatch]
      split
      case isTrue hcondition =>
        have hproperties := hcondition
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hproperties
        apply ih (count + 1) (requestSize + 12)
          (responseSize + readResponseContribution range) (range :: selected)
        · simp [readResponseContributions, hresponse]
          omega
        · exact hproperties.2
      case isFalse =>
        simpa [hresponse] using hresponseLe

/-- The read batch selected by the client fits both negotiated request and
    response budgets. -/
theorem takeReadBatch_fits (pduLength : Nat) (pending : List S7.MemoryRange)
    (hrequest : 12 ≤ pduLength) (hresponse : 14 ≤ pduLength) :
    let result := takeReadBatch pduLength pending 0 12 14 []
    12 + 12 * result.1.length ≤ pduLength ∧
      14 + readResponseContributions result.1 ≤ pduLength := by
  constructor
  · exact takeReadBatch_request_size_le pduLength 12 pending 0 12 14 []
      (by simp) (by simp) hrequest
  · exact takeReadBatch_response_size_le pduLength 14 pending 0 12 14 []
      (by simp [readResponseContributions]) hresponse

/-- Every selected read has a positive element count. -/
theorem takeReadBatch_positive (pduLength : Nat)
    (pending : List S7.MemoryRange) (count requestSize responseSize : Nat)
    (selected : List S7.MemoryRange)
    (hselected : ∀ range ∈ selected, 0 < range.count) :
    ∀ range ∈ (takeReadBatch pduLength pending count requestSize responseSize selected).1,
      0 < range.count := by
  induction pending generalizing count requestSize responseSize selected with
  | nil => simpa [takeReadBatch] using hselected
  | cons range rest ih =>
    simp only [takeReadBatch]
    split
    case isTrue hcondition =>
      have hproperties := hcondition
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hproperties
      apply ih (count + 1) (requestSize + 12)
        (responseSize + readResponseContribution range) (range :: selected)
      intro item hitem
      rcases List.mem_cons.mp hitem with heq | hmem
      · subst item
        exact hproperties.1.1.1.1
      · exact hselected item hmem
    case isFalse => simpa using hselected

/-- Every selected read can represent its successful response's length field. -/
theorem takeReadBatch_lengths (pduLength : Nat)
    (pending : List S7.MemoryRange) (count requestSize responseSize : Nat)
    (selected : List S7.MemoryRange)
    (hselected : ∀ range ∈ selected, MultiValidation.readLengthRepresentable range = true) :
    ∀ range ∈ (takeReadBatch pduLength pending count requestSize responseSize selected).1,
      MultiValidation.readLengthRepresentable range = true := by
  induction pending generalizing count requestSize responseSize selected with
  | nil => simpa [takeReadBatch] using hselected
  | cons range rest ih =>
    simp only [takeReadBatch]
    split
    case isTrue hcondition =>
      have hproperties := hcondition
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hproperties
      apply ih (count + 1) (requestSize + 12)
        (responseSize + readResponseContribution range) (range :: selected)
      intro item hitem
      rcases List.mem_cons.mp hitem with heq | hmem
      · subst item
        exact hproperties.1.1.1.2
      · exact hselected item hmem
    case isFalse => simpa using hselected

/-- A certificate for the exact read planner used by the client, including its
    unprocessed suffix. Budget accounting conservatively includes final padding. -/
structure ReadBatchPlan (pduLength : Nat) (pending : List S7.MemoryRange) where
  selected : List S7.MemoryRange
  remaining : List S7.MemoryRange
  partition : selected ++ remaining = pending
  countBound : selected.length ≤ S7.maxItemCount
  positive : ∀ range ∈ selected, 0 < range.count
  lengths : ∀ range ∈ selected, MultiValidation.readLengthRepresentable range = true
  budgets : 14 ≤ pduLength →
    12 + 12 * selected.length ≤ pduLength ∧
      14 + readResponseContributions selected ≤ pduLength

def planReadBatch (pduLength : Nat) (pending : List S7.MemoryRange) :
    ReadBatchPlan pduLength pending :=
  let result := takeReadBatch pduLength pending 0 12 14 []
  { selected := result.1, remaining := result.2
    partition := by simpa using takeReadBatch_preserves_order pduLength pending 0 12 14 []
    countBound := takeReadBatch_count_le pduLength pending 0 12 14 [] (by simp)
      (by decide)
    positive := takeReadBatch_positive pduLength pending 0 12 14 [] (by simp)
    lengths := takeReadBatch_lengths pduLength pending 0 12 14 [] (by simp)
    budgets := fun h => takeReadBatch_fits pduLength pending (by omega) h }

def writeRequestContribution (item : S7.WriteItem) : Nat :=
  12 + 4 + item.payload.size + item.payload.size % 2

def takeWriteBatch (pduLength : Nat) : List S7.WriteItem →
    Nat → Nat → Nat → List S7.WriteItem → List S7.WriteItem × List S7.WriteItem
  | [], _, _, _, selected => (selected.reverse, [])
  | pending@(item :: rest), count, requestSize, responseSize, selected =>
      let nextRequestSize := requestSize + writeRequestContribution item
      let nextResponseSize := responseSize + 1
      let expectedSize := item.range.count * item.range.area.elementSize
      if item.range.count > 0 && item.payload.size == expectedSize &&
          MultiValidation.readLengthRepresentable item.range &&
          count < S7.maxItemCount && nextRequestSize ≤ pduLength && nextResponseSize ≤ pduLength then
        takeWriteBatch pduLength rest (count + 1) nextRequestSize nextResponseSize (item :: selected)
      else
        (selected.reverse, pending)

/-- Write batching returns an order-preserving prefix and suffix partition: no
    requested item is lost, duplicated, or reordered. -/
theorem takeWriteBatch_preserves_order (pduLength : Nat)
    (pending : List S7.WriteItem) (count requestSize responseSize : Nat)
    (selected : List S7.WriteItem) :
    let result := takeWriteBatch pduLength pending count requestSize responseSize selected
    result.1 ++ result.2 = selected.reverse ++ pending := by
  induction pending generalizing count requestSize responseSize selected with
  | nil => simp [takeWriteBatch]
  | cons item rest ih =>
      simp only [takeWriteBatch]
      split
      · simpa [List.reverse_cons, List.append_assoc] using
          ih (count + 1) (requestSize + writeRequestContribution item)
            (responseSize + 1) (item :: selected)
      · simp

/-- A write batch never exceeds the classic S7 item-count limit. -/
theorem takeWriteBatch_count_le (pduLength : Nat)
    (pending : List S7.WriteItem) (count requestSize responseSize : Nat)
    (selected : List S7.WriteItem) (hselected : selected.length = count)
    (hcount : count ≤ S7.maxItemCount) :
    let result := takeWriteBatch pduLength pending count requestSize responseSize selected
    result.1.length ≤ S7.maxItemCount := by
  induction pending generalizing count requestSize responseSize selected with
  | nil => simpa [takeWriteBatch, hselected] using hcount
  | cons item rest ih =>
      simp only [takeWriteBatch]
      split
      case isTrue hcondition =>
        have hproperties := hcondition
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hproperties
        apply ih (count + 1) (requestSize + writeRequestContribution item)
          (responseSize + 1) (item :: selected)
        · simp [hselected]
        · exact Nat.add_one_le_iff.mpr hproperties.1.1.2
      case isFalse =>
        simpa [hselected] using hcount

def writeRequestContributions (items : List S7.WriteItem) : Nat :=
  (items.map writeRequestContribution).sum

@[simp] theorem writeRequestContributions_reverse (items : List S7.WriteItem) :
    writeRequestContributions items.reverse = writeRequestContributions items := by
  simp [writeRequestContributions, List.map_reverse, List.sum_reverse]

/-- The request size represented by a selected write batch stays within the
    negotiated PDU budget. -/
theorem takeWriteBatch_request_size_le (pduLength base : Nat)
    (pending : List S7.WriteItem) (count requestSize responseSize : Nat)
    (selected : List S7.WriteItem)
    (hrequest : requestSize = base + writeRequestContributions selected)
    (hrequestLe : requestSize ≤ pduLength) :
    let result := takeWriteBatch pduLength pending count requestSize responseSize selected
    base + writeRequestContributions result.1 ≤ pduLength := by
  induction pending generalizing count requestSize responseSize selected with
  | nil => simpa [takeWriteBatch, hrequest] using hrequestLe
  | cons item rest ih =>
      simp only [takeWriteBatch]
      split
      case isTrue hcondition =>
        have hproperties := hcondition
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hproperties
        apply ih (count + 1) (requestSize + writeRequestContribution item)
          (responseSize + 1) (item :: selected)
        · simp [writeRequestContributions, hrequest]
          omega
        · exact hproperties.1.2
      case isFalse =>
        simpa [hrequest] using hrequestLe

/-- The response size represented by a selected write batch stays within the
    negotiated PDU budget. -/
theorem takeWriteBatch_response_size_le (pduLength base : Nat)
    (pending : List S7.WriteItem) (count requestSize responseSize : Nat)
    (selected : List S7.WriteItem) (hselected : selected.length = count)
    (hresponse : responseSize = base + count)
    (hresponseLe : responseSize ≤ pduLength) :
    let result := takeWriteBatch pduLength pending count requestSize responseSize selected
    base + result.1.length ≤ pduLength := by
  induction pending generalizing count requestSize responseSize selected with
  | nil => simpa [takeWriteBatch, hselected, hresponse] using hresponseLe
  | cons item rest ih =>
      simp only [takeWriteBatch]
      split
      case isTrue hcondition =>
        have hproperties := hcondition
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hproperties
        apply ih (count + 1) (requestSize + writeRequestContribution item)
          (responseSize + 1) (item :: selected)
        · simp [hselected]
        · rw [hresponse]
          omega
        · exact hproperties.2
      case isFalse =>
        simpa [hselected, hresponse] using hresponseLe

/-- The write batch selected by the client fits both negotiated request and
    response budgets. -/
theorem takeWriteBatch_fits (pduLength : Nat) (pending : List S7.WriteItem)
    (hrequest : 12 ≤ pduLength) (hresponse : 14 ≤ pduLength) :
    let result := takeWriteBatch pduLength pending 0 12 14 []
    12 + writeRequestContributions result.1 ≤ pduLength ∧
      14 + result.1.length ≤ pduLength := by
  constructor
  · exact takeWriteBatch_request_size_le pduLength 12 pending 0 12 14 []
      (by simp [writeRequestContributions]) hrequest
  · exact takeWriteBatch_response_size_le pduLength 14 pending 0 12 14 []
      (by simp) (by simp) hresponse

/-- Every selected write has a positive count and an exactly matching payload. -/
theorem takeWriteBatch_payloads (pduLength : Nat)
    (pending : List S7.WriteItem) (count requestSize responseSize : Nat)
    (selected : List S7.WriteItem)
    (hselected : ∀ item ∈ selected, 0 < item.range.count ∧
      item.payload.size = item.range.count * item.range.area.elementSize) :
    ∀ item ∈ (takeWriteBatch pduLength pending count requestSize responseSize selected).1,
      0 < item.range.count ∧
        item.payload.size = item.range.count * item.range.area.elementSize := by
  induction pending generalizing count requestSize responseSize selected with
  | nil => simpa [takeWriteBatch] using hselected
  | cons item rest ih =>
    simp only [takeWriteBatch]
    split
    case isTrue hcondition =>
      have hproperties := hcondition
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hproperties
      apply ih (count + 1) (requestSize + writeRequestContribution item)
        (responseSize + 1) (item :: selected)
      intro next hnext
      rcases List.mem_cons.mp hnext with heq | hmem
      · subst next
        exact hproperties.1.1.1.1
      · exact hselected next hmem
    case isFalse => simpa using hselected

/-- Every selected write has a representable data-length field. -/
theorem takeWriteBatch_lengths (pduLength : Nat)
    (pending : List S7.WriteItem) (count requestSize responseSize : Nat)
    (selected : List S7.WriteItem)
    (hselected : ∀ item ∈ selected, MultiValidation.readLengthRepresentable item.range = true) :
    ∀ item ∈ (takeWriteBatch pduLength pending count requestSize responseSize selected).1,
      MultiValidation.readLengthRepresentable item.range = true := by
  induction pending generalizing count requestSize responseSize selected with
  | nil => simpa [takeWriteBatch] using hselected
  | cons item rest ih =>
    simp only [takeWriteBatch]
    split
    case isTrue hcondition =>
      have hproperties := hcondition
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hproperties
      apply ih (count + 1) (requestSize + writeRequestContribution item)
        (responseSize + 1) (item :: selected)
      intro next hnext
      rcases List.mem_cons.mp hnext with heq | hmem
      · subst next
        exact hproperties.1.1.1.2
      · exact hselected next hmem
    case isFalse => simpa using hselected

/-- A certificate for the exact write planner used by the client. -/
structure WriteBatchPlan (pduLength : Nat) (pending : List S7.WriteItem) where
  selected : List S7.WriteItem
  remaining : List S7.WriteItem
  partition : selected ++ remaining = pending
  countBound : selected.length ≤ S7.maxItemCount
  payloads : ∀ item ∈ selected, 0 < item.range.count ∧
    item.payload.size = item.range.count * item.range.area.elementSize
  lengths : ∀ item ∈ selected, MultiValidation.readLengthRepresentable item.range = true
  budgets : 14 ≤ pduLength →
    12 + writeRequestContributions selected ≤ pduLength ∧
      14 + selected.length ≤ pduLength

def planWriteBatch (pduLength : Nat) (pending : List S7.WriteItem) :
    WriteBatchPlan pduLength pending :=
  let result := takeWriteBatch pduLength pending 0 12 14 []
  { selected := result.1, remaining := result.2
    partition := by simpa using takeWriteBatch_preserves_order pduLength pending 0 12 14 []
    countBound := takeWriteBatch_count_le pduLength pending 0 12 14 [] (by simp)
      (by decide)
    payloads := takeWriteBatch_payloads pduLength pending 0 12 14 [] (by simp)
    lengths := takeWriteBatch_lengths pduLength pending 0 12 14 [] (by simp)
    budgets := fun h => takeWriteBatch_fits pduLength pending (by omega) h }

end LeanS7
