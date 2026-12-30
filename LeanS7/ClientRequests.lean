import LeanS7.Chunking
import LeanS7.DataTypes
import LeanS7.SzlRecords

/-!
# How python-snap7's client splits and matches requests

`Client.read_area` and `Client.write_area` (`snap7/client.py`) send a transfer that does not fit
one PDU as several requests. `read_multi_vars` sends several requests at once and gives each its own
reply by the sequence number (`_send_receive_parallel`). `read_szl_list` and
`read_process_image_partitions` read a system status list whose header says how many records follow.
-/

namespace LeanS7.ClientRequests

open LeanS7.DataTypes (WordLen rangeFits)
open LeanS7.Partner (be16)

/-! ## Splitting a transfer -/

/-- `_read_chunk_count`: the elements one reply holds. -/
def readChunk (pdu : Nat) (w : WordLen) : Option Nat :=
  let count := min (pdu - 18) 8191 / w.size
  if pdu < 24 ∨ count < 1 then none else some (if w = .bit then 1 else count)

/-- `_write_chunk_bytes`, in elements. -/
def writeChunk (pdu : Nat) (w : WordLen) : Option Nat :=
  let count := min (pdu - 35) 8191 / w.size
  if count < 1 then none else some (if w = .bit then 1 else count)

/-- `_element_address_step`: how far apart two elements are in a request's start. -/
def step (w : WordLen) : Nat := if w = .bit ∨ w = .timer ∨ w = .counter then 1 else w.size

/-- Requests of the given counts, one after the other. -/
def consecutive (w : WordLen) : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | start, count :: rest => (start, count) :: consecutive w (start + count * step w) rest

/-- The start and count of the requests of `read_area`; `none` where it raises. -/
def readRequests (pdu : Nat) (w : WordLen) (start size : Nat) : Option (List (Nat × Nat)) := do
  let most ← readChunk pdu w
  if ¬ rangeFits start w size then none
  if size ≤ most then pure [(start, size)] else pure (consecutive w start (Chunking.counts size most))

/-- Data in pieces of the given lengths. -/
def pieces (data : List UInt8) : List Nat → List (List UInt8)
  | [] => []
  | n :: rest => data.take n :: pieces (data.drop n) rest

/-- The start and data of the requests of `write_area`; `none` where it raises. -/
def writeRequests (pdu : Nat) (w : WordLen) (start : Nat) (data : List UInt8) : Option (List (Nat × List UInt8)) := do
  if data.length % w.size ≠ 0 then none
  let most ← writeChunk pdu w
  let size := data.length / w.size
  if ¬ rangeFits start w size then none
  if size ≤ most then pure [(start, data)]
  else
    let counts := Chunking.counts size most
    pure (((consecutive w start counts).map (·.1)).zip (pieces data (counts.map (· * w.size))))

/-- Where the elements of a request are. -/
def elements (w : WordLen) (request : Nat × Nat) : List Nat :=
  (List.range request.2).map fun i => request.1 + i * step w

theorem consecutive_elements (w : WordLen) : ∀ (counts : List Nat) (start : Nat),
    (consecutive w start counts).flatMap (elements w) = elements w (start, counts.sum)
  | [], _ => rfl
  | c :: cs, start => by
    rw [consecutive, List.flatMap_cons, consecutive_elements w cs]
    simp only [elements, List.sum_cons, List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, Nat.add_mul]
    omega

theorem consecutive_counts (w : WordLen) : ∀ (counts : List Nat) (start : Nat),
    (consecutive w start counts).map (·.2) = counts
  | [], _ => rfl
  | c :: cs, start => by rw [consecutive, List.map_cons, consecutive_counts w cs]

theorem size_pos (w : WordLen) : 0 < w.size := by cases w <;> decide

theorem readChunk_fits {pdu most : Nat} {w : WordLen} (h : readChunk pdu w = some most) :
    0 < most ∧ 18 + most * w.size ≤ pdu := by
  unfold readChunk at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hc
    cases h
    have hd := Nat.div_mul_le_self (min (pdu - 18) 8191) w.size
    split
    · rename_i hb
      subst hb
      simp only [WordLen.size]
      omega
    · omega

theorem writeChunk_fits {pdu most : Nat} {w : WordLen} (h : writeChunk pdu w = some most) :
    0 < most ∧ 35 + most * w.size ≤ pdu := by
  unfold writeChunk at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hc
    cases h
    have hd := Nat.div_mul_le_self (min (pdu - 35) 8191) w.size
    have hp : ∀ n, 1 ≤ n → w.size ≤ n * w.size := fun n hn => by simpa using Nat.mul_le_mul_right w.size hn
    have := hp (min (pdu - 35) 8191 / w.size) (by omega)
    have := size_pos w
    split
    · rename_i hb
      subst hb
      simp only [WordLen.size] at *
      omega
    · omega

/-- **A long read asks for every element once, in order, and each reply fits the PDU.** -/
theorem readRequests_spec {pdu start size : Nat} {w : WordLen} {requests : List (Nat × Nat)}
    (h : readRequests pdu w start size = some requests) :
    requests.flatMap (elements w) = elements w (start, size) ∧ ∀ r ∈ requests, 18 + r.2 * w.size ≤ pdu := by
  unfold readRequests at h
  cases hm : readChunk pdu w with
  | none => simp [hm] at h
  | some most =>
    obtain ⟨hpos, hfit⟩ := readChunk_fits hm
    have fits : ∀ c ≤ most, 18 + c * w.size ≤ pdu := fun c hc => by
      have := Nat.mul_le_mul_right w.size hc
      omega
    simp only [hm, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · simp at h
    · simp only [Option.pure_def] at h
      split at h
      · rename_i hs
        cases h
        exact ⟨by simp, fun r hr => by rw [List.mem_singleton.mp hr]; exact fits _ hs⟩
      · cases h
        refine ⟨by rw [consecutive_elements, Chunking.counts_sum _ _ (by omega)], fun r hr => fits _ ?_⟩
        have hc : r.2 ∈ Chunking.counts size most := by
          rw [← consecutive_counts w (Chunking.counts size most) start]
          exact List.mem_map_of_mem hr
        exact (Chunking.counts_bounds _ _ _ (by omega) hc).2

theorem pieces_flatten : ∀ (lengths : List Nat) (data : List UInt8), data.length ≤ lengths.sum →
    (pieces data lengths).flatten = data
  | [], data, h => by simp at h; simp [pieces, h]
  | n :: rest, data, h => by
    rw [pieces, List.flatten_cons, pieces_flatten rest _ (by simp at h ⊢; omega), List.take_append_drop]

theorem pieces_length : ∀ (lengths : List Nat) (data : List UInt8), (pieces data lengths).length = lengths.length
  | [], _ => rfl
  | _ :: rest, _ => by rw [pieces, List.length_cons, List.length_cons, pieces_length rest]

theorem pieces_bound (most : Nat) : ∀ (lengths : List Nat) (data : List UInt8), (∀ n ∈ lengths, n ≤ most) →
    ∀ p ∈ pieces data lengths, p.length ≤ most
  | [], _, _, p, hp => by simp [pieces] at hp
  | n :: rest, data, h, p, hp => by
    rw [pieces, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rw [List.length_take]
      have := h n (by simp)
      omega
    · exact pieces_bound most rest _ (fun m hm => h m (by simp [hm])) p hp

/-- **A long write sends every byte once, in order, and each request fits the PDU.** The starts are
    those of a read of the same elements, split the same way. -/
theorem writeRequests_spec {pdu start : Nat} {w : WordLen} {data : List UInt8} {requests : List (Nat × List UInt8)}
    (h : writeRequests pdu w start data = some requests) :
    (requests.map (·.2)).flatten = data ∧ ∀ r ∈ requests, 35 + r.2.length ≤ pdu := by
  unfold writeRequests at h
  split at h
  · simp at h
  · rename_i hmod
    have hmod : data.length % w.size = 0 := by omega
    have hlen : data.length / w.size * w.size = data.length := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    cases hm : writeChunk pdu w with
    | none => simp [hm] at h
    | some most =>
      obtain ⟨hpos, hfit⟩ := writeChunk_fits hm
      simp only [hm, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · simp at h
      · split at h
        · rename_i hs
          cases h
          refine ⟨by simp, fun r hr => ?_⟩
          rw [List.mem_singleton.mp hr]
          have := Nat.mul_le_mul_right w.size hs
          simp only
          omega
        · cases h
          have hz : (((consecutive w start (Chunking.counts (data.length / w.size) most)).map (·.1)).zip
              (pieces data ((Chunking.counts (data.length / w.size) most).map (· * w.size)))).map (·.2) =
              pieces data ((Chunking.counts (data.length / w.size) most).map (· * w.size)) := by
            apply List.map_snd_zip
            have := congrArg List.length (consecutive_counts w (Chunking.counts (data.length / w.size) most) start)
            rw [List.length_map] at this
            rw [pieces_length, List.length_map, List.length_map, this]
            exact Nat.le_refl _
          constructor
          · rw [hz]
            apply pieces_flatten
            rw [Chunking.counts_byte_sum _ _ _ (by omega), hlen]
            exact Nat.le_refl _
          · intro r hr
            have hp : r.2 ∈ pieces data ((Chunking.counts (data.length / w.size) most).map (· * w.size)) := by
              rw [← hz]; exact List.mem_map_of_mem hr
            have := pieces_bound (most * w.size) _ _ (fun n hn => by
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
              exact Nat.mul_le_mul_right _ (Chunking.counts_bounds _ _ _ (by omega) hc).2) _ hp
            omega

/-! ## Several requests at once -/

/-- `_auto_tune_parallel`: how many requests are under way together. -/
def maxParallel (pdu : Nat) : Nat := if 960 ≤ pdu then 8 else if 480 ≤ pdu then 4 else if 240 ≤ pdu then 2 else 1

/-- What arrives while replies are awaited. -/
inductive Reply (α : Type) where
  /-- A reply that was accepted, with its sequence number. -/
  | ok (sequence : Nat) (response : α)
  /-- A reply that was refused, with the sequence number in its header. -/
  | refused (sequence : Nat)
  /-- Too few bytes for a sequence number. -/
  | short
  deriving DecidableEq, Repr

inductive Outcome (α : Type) where
  /-- Each request's place with its reply, in the order of arrival. -/
  | replies (results : List (Nat × α))
  /-- It raises; the connection stays usable only when every request was answered. -/
  | raises (usable : Bool)
  deriving DecidableEq, Repr

/-- `_send_receive_parallel` after sending: `pending` holds the sequence number and place of each
    request without its reply. When nothing more arrives it times out. -/
def gather (results : List (Nat × α)) (failed : Bool) : List (Nat × Nat) → List (Reply α) → Outcome α
  | [], _ => if failed then .raises true else .replies results
  | _ :: _, [] => .raises false
  | p :: pending, .ok sequence response :: rest =>
    match (p :: pending).lookup sequence with
    | some place => gather (results ++ [(place, response)]) failed ((p :: pending).filter (·.1 ≠ sequence)) rest
    | none => gather results failed (p :: pending) rest
  | p :: pending, .refused sequence :: rest =>
    match (p :: pending).lookup sequence with
    | some _ => gather results true ((p :: pending).filter (·.1 ≠ sequence)) rest
    | none => .raises false
  | _ :: _, .short :: _ => .raises false

theorem lookup_mem {sequence place : Nat} : ∀ {pending : List (Nat × Nat)}, pending.lookup sequence = some place →
    (sequence, place) ∈ pending
  | [], h => by simp at h
  | (s, i) :: rest, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i he
      cases h
      rw [beq_iff_eq] at he
      simp [he]
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem gather_failed : ∀ (replies : List (Reply α)) (pending : List (Nat × Nat))
    (results out : List (Nat × α)), gather results true pending replies ≠ .replies out := by
  intro replies
  induction replies with
  | nil => intro pending _ _; cases pending <;> simp [gather]
  | cons r rest ih =>
    intro pending _ _
    cases pending with
    | nil => simp [gather]
    | cons p pending =>
      cases r <;> simp only [gather] <;> (try split) <;> first | exact ih _ _ _ | simp

/-- **Every request gets the reply with its own sequence number**, whatever arrives between and in
    whatever order: a reply returned for a place carries that request's number, and no request is
    left without one. -/
theorem gather_replies : ∀ (replies : List (Reply α)) (pending : List (Nat × Nat)) (results out : List (Nat × α)),
    (pending.map (·.1)).Nodup → gather results false pending replies = .replies out →
    (∀ r ∈ results, r ∈ out) ∧
    (∀ r ∈ out, r ∈ results ∨ ∃ sequence, (sequence, r.1) ∈ pending ∧ .ok sequence r.2 ∈ replies) ∧
    ∀ q ∈ pending, ∃ response, (q.2, response) ∈ out ∧ .ok q.1 response ∈ replies := by
  intro replies
  induction replies with
  | nil =>
    intro pending results out _ h
    cases pending with
    | nil => simp only [gather, Bool.false_eq_true, ite_false, Outcome.replies.injEq] at h; subst h; simp
    | cons p pending => simp [gather] at h
  | cons r rest ih =>
    intro pending results out hn h
    cases pending with
    | nil => simp only [gather, Bool.false_eq_true, ite_false, Outcome.replies.injEq] at h; subst h; simp
    | cons p pending =>
      cases r with
      | short => simp [gather] at h
      | refused s =>
        simp only [gather] at h
        split at h
        · exact absurd h (gather_failed _ _ _ _)
        · cases h
      | ok s response =>
        simp only [gather] at h
        generalize p :: pending = all at hn h ⊢
        split at h
        · rename_i place hl
          have hmem := lookup_mem hl
          have hn' : ((all.filter (·.1 ≠ s)).map (·.1)).Nodup := hn.sublist (List.filter_sublist.map _)
          obtain ⟨h1, h2, h3⟩ := ih _ _ _ hn' h
          refine ⟨fun r hr => h1 r (by simp [hr]), fun r hr => ?_, fun q hq => ?_⟩
          · rcases h2 r hr with h | ⟨q, hq, hr⟩
            · rw [List.mem_append, List.mem_singleton] at h
              rcases h with h | rfl
              · exact .inl h
              · exact .inr ⟨s, hmem, by simp⟩
            · exact .inr ⟨q, (List.mem_filter.mp hq).1, by simp [hr]⟩
          · by_cases hs : q.1 = s
            · have : q = (s, place) := by
                have key : ∀ (l : List (Nat × Nat)), (l.map (·.1)).Nodup → ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b := by
                  intro l
                  induction l with
                  | nil => simp
                  | cons x xs ihx =>
                    intro hx a ha b hb hab
                    rw [List.map_cons, List.nodup_cons] at hx
                    rw [List.mem_cons] at ha hb
                    rcases ha with rfl | ha <;> rcases hb with rfl | hb
                    · rfl
                    · exact absurd (hab ▸ List.mem_map_of_mem hb) hx.1
                    · exact absurd (hab ▸ List.mem_map_of_mem ha) hx.1
                    · exact ihx hx.2 a ha b hb hab
                exact key all hn q hq (s, place) hmem hs
              subst this
              exact ⟨response, h1 _ (by simp), by simp⟩
            · obtain ⟨b, hb, hr⟩ := h3 q (List.mem_filter.mpr ⟨hq, by simpa using hs⟩)
              exact ⟨b, hb, by simp [hr]⟩
        · obtain ⟨h1, h2, h3⟩ := ih _ _ _ hn h
          refine ⟨h1, fun r hr => ?_, fun q hq => ?_⟩
          · rcases h2 r hr with h | ⟨q, hq, hr⟩
            · exact .inl h
            · exact .inr ⟨q, hq, by simp [hr]⟩
          · obtain ⟨b, hb, hr⟩ := h3 q hq
            exact ⟨b, hb, by simp [hr]⟩

/-! ## System status lists with a header -/

/-- Records of `size` bytes after the header that names their size and number. -/
def szlBody (size : Nat) (data : List UInt8) : Option (List UInt8) :=
  if data.length < 4 ∨ SzlRecords.u16 data 0 ≠ size then none
  else if data.length < 4 + SzlRecords.u16 data 2 * size then none
  else some ((data.drop 4).take (SzlRecords.u16 data 2 * size))

/-- `szl_list_ids`: the bytes of the IDs in SZL 0x0000. -/
def szlListIds (data : List UInt8) : Option (List UInt8) := szlBody 2 data

/-- A process image partition: its number, usage bits and OB. -/
def partitionsOf : List UInt8 → List (UInt8 × UInt8 × UInt8)
  | partition :: usage :: ob :: _ :: rest => (partition, usage, ob) :: partitionsOf rest
  | _ => []

/-- `parse_process_image_partitions_szl`. -/
def partitions (data : List UInt8) : Option (List (UInt8 × UInt8 × UInt8)) := (szlBody 4 data).map partitionsOf

theorem szlBody_records (size count : Nat) (body tail : List UInt8) (hs : size < 65536) (hc : count < 65536)
    (hb : body.length = count * size) : szlBody size (be16 size ++ be16 count ++ body ++ tail) = some body := by
  have h0 : SzlRecords.u16 (be16 size ++ be16 count ++ body ++ tail) 0 = size := by
    have := SzlRecords.u16_be16 [] (be16 count ++ body ++ tail) size hs
    simpa [List.append_assoc] using this
  have h2 : SzlRecords.u16 (be16 size ++ be16 count ++ body ++ tail) 2 = count := by
    have := SzlRecords.u16_be16 (be16 size) (body ++ tail) count hc
    simpa [List.append_assoc, be16] using this
  have hl : (be16 size ++ be16 count).length = 4 := rfl
  unfold szlBody
  rw [h0, h2, ite_eq_right (by simp only [List.length_append] at hl ⊢; omega),
    ite_eq_right (by simp only [List.length_append] at hl ⊢; omega)]
  rw [List.append_assoc, List.drop_left' hl, List.take_left' hb]

/-- **The partitions a list was written from are read back**, whatever follows the announced records. -/
theorem partitions_records (records : List (UInt8 × UInt8 × UInt8 × UInt8)) (tail : List UInt8)
    (h : records.length < 65536) :
    partitions (be16 4 ++ be16 records.length ++ (records.flatMap fun r => [r.1, r.2.1, r.2.2.1, r.2.2.2]) ++ tail) =
      some (records.map fun r => (r.1, r.2.1, r.2.2.1)) := by
  have hb : (records.flatMap fun r => [r.1, r.2.1, r.2.2.1, r.2.2.2]).length = records.length * 4 := by
    induction records with
    | nil => rfl
    | cons r rest ih =>
      rw [List.flatMap_cons, List.length_append, ih (by simp at h; omega)]
      simp only [List.length_cons, List.length_nil]; omega
  unfold partitions
  rw [szlBody_records 4 _ _ _ (by decide) h hb, Option.map_some]
  congr 1
  clear h hb
  induction records with
  | nil => rfl
  | cons r rest ih =>
    rw [List.flatMap_cons, List.map_cons, ← ih]
    rfl

end LeanS7.ClientRequests
