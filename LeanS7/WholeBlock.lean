import LeanS7.DateTime

/-!
# Block info from a whole block

python-snap7's `get_pg_block_info` (`snap7/client_base.py`, native Snap7's `Cli_GetPgBlockInfo`)
reads a block as a full upload returns it: a 36-byte header, the MC7 code and a 56-byte footer.
`blockInfo` is that function. `blockInfo_encodeBlock` proves that every field comes from its own
place in the block and `blockInfo_size` that nothing is read past the end of one that is accepted.

`transferSize` is the size `db_get` and `db_fill` take for a data block.
-/

namespace LeanS7.WholeBlock

open LeanS7.DateTime (beN beVal beVal_beN beN_length daysInMonth validDate)

def headerSize : Nat := 36
def footerSize : Nat := 56

/-! ## Dates -/

structure Date where
  year : Nat
  month : Nat
  day : Nat
  deriving DecidableEq, Repr

def Date.next (d : Date) : Date :=
  if d.day < daysInMonth d.year d.month then { d with day := d.day + 1 }
  else if d.month < 12 then { d with month := d.month + 1, day := 1 }
  else ⟨d.year + 1, 1, 1⟩

/-- `_block_date`: the day a number of days after 1984-01-01. -/
def dayDate (days : Nat) : Date := Nat.repeat Date.next days ⟨1984, 1, 1⟩

def Date.Valid (d : Date) : Prop := 1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ daysInMonth d.year d.month

theorem daysInMonth_pos (year month : Nat) : 1 ≤ daysInMonth year month := by
  unfold daysInMonth
  repeat' split
  all_goals omega

theorem Date.next_valid {d : Date} (h : d.Valid) : d.next.Valid := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Date.next
  split
  · exact ⟨h1, h2, by simp, by simpa using by omega⟩
  · split
    · exact ⟨by simp, by simpa using by omega, by simp, daysInMonth_pos _ _⟩
    · exact ⟨by simp, by simp, by simp, daysInMonth_pos _ _⟩

/-- Every number of days gives a date of the calendar. -/
theorem dayDate_valid (days : Nat) : (dayDate days).Valid := by
  induction days with
  | zero => exact ⟨by decide, by decide, by decide, by decide⟩
  | succ n ih => exact Date.next_valid ih

/-! ## The block -/

structure Info where
  flags : UInt8
  language : UInt8
  subType : UInt8
  number : Nat
  loadSize : Nat
  mc7Size : Nat
  localData : Nat
  sbbLength : Nat
  codeDate : Date
  interfaceDate : Date
  author : List UInt8
  family : List UInt8
  name : List UInt8
  deriving DecidableEq, Repr

/-- The big-endian number of `size` bytes at `offset`. -/
def numberAt (block : List UInt8) (offset size : Nat) : Nat := beVal ((block.drop offset).take size)

/-- `get_pg_block_info`: `none` where python-snap7 refuses the block. -/
def blockInfo (block : List UInt8) : Option Info :=
  match block with
  | _ :: _ :: _ :: flags :: language :: subType :: _ =>
    let loadSize := numberAt block 8 4
    let mc7Size := numberAt block 34 2
    let footer := block.drop (block.length - footerSize)
    if headerSize ≤ block.length ∧ loadSize = block.length ∧ headerSize + mc7Size + footerSize ≤ block.length then
      some { flags, language, subType, number := numberAt block 6 2, loadSize, mc7Size
             localData := numberAt block 32 2, sbbLength := numberAt block 28 2
             codeDate := dayDate (numberAt block 20 2), interfaceDate := dayDate (numberAt block 26 2)
             author := (footer.drop 20).take 8, family := (footer.drop 28).take 8, name := (footer.drop 36).take 8 }
    else none
  | _ => none

/-- A block that is accepted has the size its header gives, and holds a header, its code and a
    footer. -/
theorem blockInfo_size {block : List UInt8} {i : Info} (h : blockInfo block = some i) :
    i.loadSize = block.length ∧ headerSize + i.mc7Size + footerSize ≤ block.length ∧
      i.author.length = 8 ∧ i.family.length = 8 ∧ i.name.length = 8 := by
  unfold blockInfo at h
  split at h
  · dsimp only at h
    split at h
    · rename_i hc
      obtain ⟨_, h2, h3⟩ := hc
      injection h with h
      subst h
      refine ⟨h2, h3, ?_, ?_, ?_⟩ <;>
        · simp only [List.length_take, List.length_drop, footerSize, headerSize] at h3 ⊢
          omega
    · cases h
  · cases h

/-- What a block says, with the MC7 code (and what else is between header and footer) apart. -/
structure Parts where
  flags : UInt8
  language : UInt8
  subType : UInt8
  number : Nat
  codeDays : Nat
  interfaceDays : Nat
  sbbLength : Nat
  localData : Nat
  mc7Size : Nat
  body : List UInt8
  author : List UInt8
  family : List UInt8
  name : List UInt8

/-- A block of those parts; `0x7070` starts one, and what `blockInfo` does not read is zero. -/
def encodeBlock (p : Parts) : List UInt8 :=
  [0x70, 0x70, 0x01, p.flags, p.language, p.subType] ++ beN 2 p.number ++
    beN 4 (headerSize + p.body.length + footerSize) ++ List.replicate 8 0 ++ beN 2 p.codeDays ++
    List.replicate 4 0 ++ beN 2 p.interfaceDays ++ beN 2 p.sbbLength ++ [0, 0] ++ beN 2 p.localData ++
    beN 2 p.mc7Size ++ p.body ++
    (List.replicate 20 0 ++ p.author ++ p.family ++ p.name ++ List.replicate 12 0)

/-- **Every field is read from its own place.** -/
theorem blockInfo_encodeBlock (p : Parts) (h1 : p.number < 65536) (h2 : p.codeDays < 65536)
    (h3 : p.interfaceDays < 65536) (h4 : p.sbbLength < 65536) (h5 : p.localData < 65536)
    (h6 : p.mc7Size ≤ p.body.length) (h7 : p.mc7Size < 65536) (h8 : p.body.length + 92 < 4294967296)
    (ha : p.author.length = 8) (hf : p.family.length = 8) (hn : p.name.length = 8) :
    blockInfo (encodeBlock p) = some
      { flags := p.flags, language := p.language, subType := p.subType, number := p.number
        loadSize := p.body.length + 92, mc7Size := p.mc7Size, localData := p.localData, sbbLength := p.sbbLength
        codeDate := dayDate p.codeDays, interfaceDate := dayDate p.interfaceDays
        author := p.author, family := p.family, name := p.name } := by
  have two : ∀ n, n < 65536 → beVal (beN 2 n) = n := fun n hn => by rw [beVal_beN]; exact Nat.mod_eq_of_lt hn
  have hsize : headerSize + p.body.length + footerSize = p.body.length + 92 := by
    simp only [headerSize, footerSize]; omega
  have four : beVal (beN 4 (p.body.length + 92)) = p.body.length + 92 := by
    rw [beVal_beN]; exact Nat.mod_eq_of_lt h8
  have hlen : (encodeBlock p).length = p.body.length + 92 := by
    simp only [encodeBlock, List.length_append, beN_length, List.length_replicate, List.length_cons, List.length_nil,
      ha, hf, hn]
    omega
  have foot : (encodeBlock p).drop ((encodeBlock p).length - footerSize) =
      List.replicate 20 0 ++ p.author ++ p.family ++ p.name ++ List.replicate 12 0 := by
    rw [hlen, encodeBlock]
    apply List.drop_left'
    simp only [List.length_append, beN_length, List.length_replicate, List.length_cons, List.length_nil, footerSize]
    omega
  have piece : ∀ (pre x post : List UInt8) (offset size : Nat), encodeBlock p = pre ++ (x ++ post) →
      pre.length = offset → x.length = size → numberAt (encodeBlock p) offset size = beVal x := by
    intro pre x post offset size he hp hx
    rw [numberAt, he, List.drop_left' hp, List.take_left' hx]
  have n6 := (piece [0x70, 0x70, 0x01, p.flags, p.language, p.subType] (beN 2 p.number) _ 6 2
    (by simp only [encodeBlock, List.append_assoc]; rfl) rfl (beN_length _ _)).trans (two _ h1)
  have n8 := (piece ([0x70, 0x70, 0x01, p.flags, p.language, p.subType] ++ beN 2 p.number)
    (beN 4 (p.body.length + 92)) _ 8 4
    (by simp only [encodeBlock, hsize, List.append_assoc]; rfl) (by simp [beN_length]) (beN_length _ _)).trans four
  have n20 := (piece ([0x70, 0x70, 0x01, p.flags, p.language, p.subType] ++ beN 2 p.number ++
    beN 4 (headerSize + p.body.length + footerSize) ++ List.replicate 8 0) (beN 2 p.codeDays) _ 20 2
    (by simp only [encodeBlock, List.append_assoc]; rfl) (by simp [beN_length]) (beN_length _ _)).trans (two _ h2)
  have n26 := (piece ([0x70, 0x70, 0x01, p.flags, p.language, p.subType] ++ beN 2 p.number ++
    beN 4 (headerSize + p.body.length + footerSize) ++ List.replicate 8 0 ++ beN 2 p.codeDays ++
    List.replicate 4 0) (beN 2 p.interfaceDays) _ 26 2
    (by simp only [encodeBlock, List.append_assoc]; rfl) (by simp [beN_length]) (beN_length _ _)).trans (two _ h3)
  have n28 := (piece ([0x70, 0x70, 0x01, p.flags, p.language, p.subType] ++ beN 2 p.number ++
    beN 4 (headerSize + p.body.length + footerSize) ++ List.replicate 8 0 ++ beN 2 p.codeDays ++
    List.replicate 4 0 ++ beN 2 p.interfaceDays) (beN 2 p.sbbLength) _ 28 2
    (by simp only [encodeBlock, List.append_assoc]; rfl) (by simp [beN_length]) (beN_length _ _)).trans (two _ h4)
  have n32 := (piece ([0x70, 0x70, 0x01, p.flags, p.language, p.subType] ++ beN 2 p.number ++
    beN 4 (headerSize + p.body.length + footerSize) ++ List.replicate 8 0 ++ beN 2 p.codeDays ++
    List.replicate 4 0 ++ beN 2 p.interfaceDays ++ beN 2 p.sbbLength ++ [0, 0]) (beN 2 p.localData) _ 32 2
    (by simp only [encodeBlock, List.append_assoc]; rfl) (by simp [beN_length]) (beN_length _ _)).trans (two _ h5)
  have n34 := (piece ([0x70, 0x70, 0x01, p.flags, p.language, p.subType] ++ beN 2 p.number ++
    beN 4 (headerSize + p.body.length + footerSize) ++ List.replicate 8 0 ++ beN 2 p.codeDays ++
    List.replicate 4 0 ++ beN 2 p.interfaceDays ++ beN 2 p.sbbLength ++ [0, 0] ++ beN 2 p.localData)
    (beN 2 p.mc7Size) _ 34 2
    (by simp only [encodeBlock, List.append_assoc]; rfl) (by simp [beN_length]) (beN_length _ _)).trans (two _ h7)
  have ea : ((List.replicate 20 (0 : UInt8) ++ p.author ++ p.family ++ p.name ++ List.replicate 12 0).drop 20).take 8 =
      p.author := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.drop_left' (by simp), List.take_left' ha]
  have ef : ((List.replicate 20 (0 : UInt8) ++ p.author ++ p.family ++ p.name ++ List.replicate 12 0).drop 28).take 8 =
      p.family := by
    rw [List.append_assoc, List.append_assoc, List.drop_left' (by simp [ha]), List.take_left' hf]
  have en : ((List.replicate 20 (0 : UInt8) ++ p.author ++ p.family ++ p.name ++ List.replicate 12 0).drop 36).take 8 =
      p.name := by
    rw [List.append_assoc, List.drop_left' (by simp [ha, hf]), List.take_left' hn]
  have hcons : ∃ t, encodeBlock p = 0x70 :: 0x70 :: 0x01 :: p.flags :: p.language :: p.subType :: t := by
    simp only [encodeBlock, List.append_assoc, List.cons_append, List.nil_append]
    exact ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := hcons
  unfold blockInfo
  rw [ht]
  dsimp only
  rw [← ht, foot, n6, n8, n20, n26, n28, n32, n34, ea, ef, en, hlen]
  refine ite_eq_left ⟨by simp only [headerSize]; omega, rfl, by simp only [headerSize, footerSize]; omega⟩

/-! ## The size of a data block -/

/-- The bytes `db_get` reads and `db_fill` writes: the size asked for, or else the one the PLC
    gives for the block, or else 65536. -/
def transferSize (asked : Int) (mc7Size : Nat) : Nat :=
  if 0 < asked then asked.toNat else if 0 < mc7Size then mc7Size else 65536

theorem transferSize_pos (asked : Int) (mc7Size : Nat) : 0 < transferSize asked mc7Size := by
  unfold transferSize
  repeat' split
  all_goals omega

end LeanS7.WholeBlock
