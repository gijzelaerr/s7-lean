import LeanS7.TagValue

/-!
# python-snap7's low-level data types

`S7DataTypes` in `snap7/datatypes.py`, under python-snap7's reads and writes: the ranges the
24-bit address field can hold (`check_address_range`), the item address of a request
(`encode_address`), the elements of a word length (`encode_s7_data`, `decode_s7_data`) and its
address text (`parse_address`).

Numbers in an address are read as Python's `int()` reads ASCII text (`pyInt`); text with a
character outside ASCII is refused, although Python takes other scripts' digits. A REAL is its
bits. `encode_s7_data` cuts an unsigned number to its size and refuses a signed one out of range;
so does `encodeElement`.
-/

namespace LeanS7.DataTypes

open LeanS7.DateTime
open LeanS7.TagAddress (isAsciiDigit isSpace digitValue digits strip upper splitOn splitFirst)
open LeanS7.TagValue (Scalar)

/-! ## Python's `int()` -/

/-- Digits with single underscores between them; `afterDigit` says whether one was just read. -/
def pyDigits : Nat → Bool → List Char → Option Nat
  | n, afterDigit, [] => if afterDigit then some n else none
  | n, afterDigit, c :: rest =>
    if isAsciiDigit c then pyDigits (10 * n + digitValue c) true rest
    else if c = '_' ∧ afterDigit = true then pyDigits n false rest
    else none

/-- `int(text)`, `none` where Python raises and for text outside ASCII. -/
def pyInt (text : List Char) : Option Int :=
  if text.any (·.toNat ≥ 128) then none else
  match strip text with
  | '-' :: rest => (pyDigits 0 false rest).map fun n => -(n : Int)
  | '+' :: rest => (pyDigits 0 false rest).map fun n => (n : Int)
  | rest => (pyDigits 0 false rest).map fun n => (n : Int)

theorem pyDigits_all : ∀ (s : List Char) (n : Nat) (a : Bool), s ≠ [] → (∀ c ∈ s, isAsciiDigit c = true) →
    pyDigits n a s = some (s.foldl (fun n c => 10 * n + digitValue c) n)
  | [], _, _, h, _ => absurd rfl h
  | [c], n, a, _, h => by simp [pyDigits, h c]
  | c :: d :: rest, n, a, _, h => by
    rw [pyDigits, ite_eq_left (h c (by simp)), pyDigits_all (d :: rest) _ true (by simp) fun x hx => h x (by simp_all)]
    rfl

theorem digit_facts (c : Char) (h : isAsciiDigit c = true) : c.toNat < 128 ∧ isSpace c = false ∧ c ≠ '-' ∧ c ≠ '+' := by
  simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : 48 ≤ c.toNat := h.1
  have h2 : c.toNat ≤ 57 := h.2
  have hne : ∀ d : Char, (d.toNat < 48 ∨ 57 < d.toNat) → c ≠ d := by
    intro d hd e; subst e; omega
  refine ⟨by omega, ?_, hne _ (by decide), hne _ (by decide)⟩
  simp [isSpace, hne ' ' (by decide), hne '\t' (by decide), hne '\n' (by decide), hne '\r' (by decide),
    hne '\x0b' (by decide), hne '\x0c' (by decide), hne '\x1c' (by decide), hne '\x1d' (by decide),
    hne '\x1e' (by decide), hne '\x1f' (by decide)]

/-- `int(str(n))` is `n`. -/
theorem pyInt_digits (n : Nat) : pyInt (digits n) = some (n : Int) := by
  have hd := TagAddress.digits_digit n
  have hne := TagAddress.digits_ne_nil n
  have hstrip : strip (digits n) = digits n := TagAddress.strip_of_ends _
    (fun c hc => (digit_facts c (hd c (List.mem_of_mem_head? hc))).2.1)
    (fun c hc => (digit_facts c (hd c (List.mem_reverse.mp (List.mem_of_mem_head? hc)))).2.1)
  have hany : (digits n).any (·.toNat ≥ 128) = false := by
    rw [List.any_eq_false]
    intro c hc
    have := (digit_facts c (hd c hc)).1
    simp only [ge_iff_le, decide_eq_true_eq]
    omega
  have hval : pyDigits 0 false (digits n) = some n := by
    rw [pyDigits_all _ _ _ hne hd]
    exact congrArg some (TagAddress.digitsValue_digits n)
  unfold pyInt
  rw [hany, hstrip]
  cases hs : digits n with
  | nil => exact absurd hs hne
  | cons c rest =>
    have hc := digit_facts c (hd c (by rw [hs]; simp))
    rw [hs] at hval
    simp only [Bool.false_eq_true, ite_false]
    split
    · rename_i heq; exact absurd (List.cons.inj heq).1 hc.2.2.1
    · rename_i heq; exact absurd (List.cons.inj heq).1 hc.2.2.2
    · rw [hval]; rfl

/-! ## Word lengths -/

/-- `S7WordLen`. -/
inductive WordLen where
  | bit | byte | char | word | int | dword | dint | real | counter | timer | counter200 | timer200
  deriving DecidableEq, Repr

def WordLen.code : WordLen → UInt8
  | .bit => 0x01 | .byte => 0x02 | .char => 0x03 | .word => 0x04 | .int => 0x05 | .dword => 0x06
  | .dint => 0x07 | .real => 0x08 | .counter => 0x1C | .timer => 0x1D | .counter200 => 0x1E | .timer200 => 0x1F

/-- `WORD_LEN_SIZE`. -/
def WordLen.size : WordLen → Nat
  | .bit | .byte | .char => 1
  | .dword | .dint | .real => 4
  | _ => 2

/-- `is_element_addressed`: the start counts bits or elements, not bytes. -/
def WordLen.elementAddressed : WordLen → Bool
  | .bit | .counter | .timer | .counter200 | .timer200 => true
  | _ => false

/-! ## Item addresses -/

/-- The last bit, element or byte of a range. -/
def lastAddress (start : Int) (w : WordLen) (count : Int) : Int :=
  if w.elementAddressed then start + max count 1 - 1 else start + max count 1 * w.size - 1

/-- `check_address_range`. -/
def rangeFits (start : Int) (w : WordLen) (count : Int) : Bool :=
  0 ≤ start && lastAddress start w count ≤ if w.elementAddressed then 0xFFFFFF else 0x1FFFFF

/-- The start as the 24-bit field holds it: a bit address or an element number. -/
def wireStart (start : Int) (w : WordLen) : Int := if w.elementAddressed then start else start * 8

/-- `encode_address`; `none` where Python raises (a range that does not fit, or a count or a DB
    number of more than 16 bits). `area` is the area's code, 0x84 a data block. -/
def encodeAddress (area : UInt8) (db start : Int) (w : WordLen) (count : Int) : Option (List UInt8) :=
  let db := if area = 0x84 then db else 0
  if rangeFits start w count = true ∧ 0 ≤ count ∧ count < 65536 ∧ 0 ≤ db ∧ db < 65536 then
    some ([0x12, 0x0A, 0x10, w.code] ++ beN 2 count.toNat ++ beN 2 db.toNat ++ [area] ++
      beN 3 (wireStart start w).toNat)
  else none

/-- What an item address says: word length code, count, DB number, area code and address field. -/
def decodeAddress : List UInt8 → Option (UInt8 × Nat × Nat × UInt8 × Nat)
  | [0x12, 0x0A, 0x10, w, c1, c0, d1, d0, area, a2, a1, a0] =>
    some (w, beVal [c1, c0], beVal [d1, d0], area, beVal [a2, a1, a0])
  | _ => none

/-- **The address sent is the one asked for**: nothing of the start, count or DB number is cut
    off, and neither does the end of the range pass the 24-bit field. -/
theorem decodeAddress_encodeAddress {area : UInt8} {db start : Int} {w : WordLen} {count : Int}
    {b : List UInt8} (h : encodeAddress area db start w count = some b) :
    ∃ c d a : Nat, decodeAddress b = some (w.code, c, d, area, a) ∧ (c : Int) = count ∧
      (d : Int) = (if area = 0x84 then db else 0) ∧ (a : Int) = wireStart start w ∧
      (if w.elementAddressed then lastAddress start w count else lastAddress start w count * 8 + 7) < 2 ^ 24 := by
  unfold encodeAddress at h
  generalize (if area = 0x84 then db else 0) = db' at h ⊢
  dsimp only at h
  split at h
  · rename_i hc
    obtain ⟨hr, h1, h2, h3, h4⟩ := hc
    simp only [Option.some.injEq] at h
    subst h
    simp only [rangeFits, Bool.and_eq_true, decide_eq_true_eq] at hr
    have hstart : 0 ≤ wireStart start w ∧ wireStart start w < 2 ^ 24 := by
      have := hr.2
      unfold wireStart
      unfold lastAddress at this
      cases he : w.elementAddressed <;> simp only [he, Bool.false_eq_true, ite_false, ite_true] at this ⊢
      · have hsize : (1 : Int) ≤ max count 1 * w.size := by
          have h5 : (1 : Int) ≤ w.size := by cases w <;> decide
          have := Int.mul_le_mul (show (1 : Int) ≤ max count 1 by omega) h5 (by omega) (by omega)
          omega
        omega
      · omega
    refine ⟨count.toNat, db'.toNat, (wireStart start w).toNat, ?_, by omega,
      Int.toNat_of_nonneg h3, by omega, ?_⟩
    · have e1 := beVal_beN 2 count.toNat
      have e2 := beVal_beN 2 db'.toNat
      have e3 := beVal_beN 3 (wireStart start w).toNat
      rw [Nat.mod_eq_of_lt (by omega)] at e1 e2 e3
      simp only [beN, List.nil_append, List.cons_append] at e1 e2 e3 ⊢
      simp only [decodeAddress, e1, e2, e3]
    · have := hr.2
      cases he : w.elementAddressed <;> simp only [he, Bool.false_eq_true, ite_false, ite_true] at this ⊢ <;> omega
  · cases h

/-! ## Elements -/

/-- One element, as `encode_s7_data` writes it: a bit as a byte, an unsigned number cut to its
    size, a signed one only when it fits. A REAL is given and sent as its bits. -/
def encodeElement (w : WordLen) (value : Int) : Option (List UInt8) :=
  match w with
  | .bit => some [if value = 0 then 0 else 1]
  | .int | .dint =>
    if -((256 ^ w.size : Nat) : Int) ≤ 2 * value ∧ 2 * value < ((256 ^ w.size : Nat) : Int) then
      some (encodeSigned w.size value)
    else none
  | _ => some (beN w.size (value % (256 ^ w.size : Nat)).toNat)

/-- One element, as `decode_s7_data` reads it. -/
def decodeElement (w : WordLen) (bytes : List UInt8) : Option Int :=
  if bytes.length ≠ w.size then none else
  match w with
  | .bit => some (if bytes = [0] then 0 else 1)
  | .int | .dint => decodeSigned w.size bytes
  | _ => some (beVal bytes)

/-- `encode_s7_data`. -/
def encodeData (w : WordLen) (values : List Int) : Option (List UInt8) :=
  (values.mapM (encodeElement w)).map List.flatten

/-- `decode_s7_data`: `count` elements from the start, `none` when the bytes are too few. -/
def decodeData (w : WordLen) : Nat → List UInt8 → Option (List Int)
  | 0, _ => some []
  | count + 1, bytes => do
    let value ← decodeElement w (bytes.take w.size)
    pure (value :: (← decodeData w count (bytes.drop w.size)))

/-- The values an element of the word length holds. -/
def InRange (w : WordLen) (value : Int) : Prop :=
  match w with
  | .bit => value = 0 ∨ value = 1
  | .int | .dint => -((256 ^ w.size : Nat) : Int) ≤ 2 * value ∧ 2 * value < ((256 ^ w.size : Nat) : Int)
  | _ => 0 ≤ value ∧ value < (256 ^ w.size : Nat)

theorem encodeElement_length {w : WordLen} {value : Int} {b : List UInt8} (h : encodeElement w value = some b) :
    b.length = w.size := by
  have cut : ∀ {p : Prop} [Decidable p] {x : List UInt8}, (if p then some x else none) = some b → x = b := by
    intro p _ x hx
    split at hx
    · exact Option.some.inj hx
    · cases hx
  cases w with
  | bit => cases h; rfl
  | int | dint => rw [← cut h]; exact beN_length _ _
  | _ => cases h; exact beN_length _ _

/-- An element that holds a value reads back as that value. -/
theorem decodeElement_encodeElement {w : WordLen} {value : Int} (hr : InRange w value) :
    ∃ b, encodeElement w value = some b ∧ decodeElement w b = some value := by
  have unsigned : ∀ k : Nat, 0 ≤ value → value < (256 ^ k : Nat) →
      (beN k (value % (256 ^ k : Nat)).toNat).length = k ∧
        (beVal (beN k (value % (256 ^ k : Nat)).toNat) : Int) = value := by
    intro k h0 h1
    refine ⟨beN_length _ _, ?_⟩
    rw [beVal_beN, Int.emod_eq_of_lt h0 h1, Nat.mod_eq_of_lt (by omega)]
    omega
  cases w with
  | bit =>
    rcases hr with rfl | rfl
    · exact ⟨[0], rfl, by decide⟩
    · exact ⟨[1], rfl, by decide⟩
  | int =>
    refine ⟨_, ite_eq_left hr, ?_⟩
    have hl : (encodeSigned WordLen.int.size value).length = WordLen.int.size := beN_length _ _
    simp only [decodeElement, hl, ne_eq, not_true_eq_false, ite_false]
    exact decodeSigned_encodeSigned _ value hr.1 hr.2
  | dint =>
    refine ⟨_, ite_eq_left hr, ?_⟩
    have hl : (encodeSigned WordLen.dint.size value).length = WordLen.dint.size := beN_length _ _
    simp only [decodeElement, hl, ne_eq, not_true_eq_false, ite_false]
    exact decodeSigned_encodeSigned _ value hr.1 hr.2
  | _ =>
    obtain ⟨hl, hv⟩ := unsigned _ hr.1 hr.2
    refine ⟨_, rfl, ?_⟩
    simp only [decodeElement, hl, ne_eq, not_true_eq_false, ite_false, hv]

/-- **Values written read back as themselves**, whatever follows them. -/
theorem decodeData_encodeData {w : WordLen} : ∀ (values : List Int) (rest : List UInt8),
    (∀ v ∈ values, InRange w v) →
      ∃ b, encodeData w values = some b ∧ b.length = values.length * w.size ∧
        decodeData w values.length (b ++ rest) = some values
  | [], rest, _ => ⟨[], rfl, by simp, rfl⟩
  | v :: vs, rest, h => by
    obtain ⟨e, he, hd⟩ := decodeElement_encodeElement (h v (by simp))
    obtain ⟨b, hb, hl, hr⟩ := decodeData_encodeData vs rest fun x hx => h x (by simp [hx])
    have hlen := encodeElement_length he
    unfold encodeData at hb ⊢
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨parts, hp, rfl⟩ := hb
    refine ⟨e ++ parts.flatten, by simp [List.mapM_cons, he, hp], ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, hl, hlen, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [List.length_cons, decodeData, List.append_assoc]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), hd,
        List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append, hr]
      rfl

/-! ## Address text -/

/-- The area of an address: data block, markers, inputs or outputs. -/
inductive Area where
  | db | mk | pe | pa
  deriving DecidableEq, Repr

/-- `byte.bit` as a bit number; exactly one point, and a bit from 0 to 7. -/
def bitOffset (text : List Char) : Option Int :=
  match splitOn '.' text with
  | [byte, bit] => do
    let bit ← pyInt bit
    if 0 ≤ bit ∧ bit ≤ 7 then pure ((← pyInt byte) * 8 + bit) else none
  | _ => none

/-- The address after an area letter: `10.5`, `W20`, `D20` or `10`. -/
def areaOffset (rest : List Char) : Option Int :=
  if '.' ∈ rest then bitOffset rest else
  match rest with
  | 'W' :: number | 'D' :: number => pyInt number
  | number => pyInt number

/-- `parse_address` on text that is stripped and in upper case. -/
def parseUpper : List Char → Option (Area × Int × Int)
  | 'D' :: 'B' :: rest => do
    let (number, part) ← splitFirst '.' rest
    let number ← pyInt number
    match part with
    | 'D' :: 'B' :: 'X' :: offset =>
      if '.' ∈ offset then return (.db, number, ← bitOffset offset)
      return (.db, number, (← pyInt offset) * 8)
    | 'D' :: 'B' :: 'B' :: offset | 'D' :: 'B' :: 'W' :: offset | 'D' :: 'B' :: 'D' :: offset =>
      return (.db, number, ← pyInt offset)
    | _ => none
  | 'M' :: rest => (areaOffset rest).map (.mk, 0, ·)
  | 'I' :: rest => (areaOffset rest).map (.pe, 0, ·)
  | 'Q' :: rest => (areaOffset rest).map (.pa, 0, ·)
  | _ => none

/-- `parse_address`: the area, the DB number and the offset, in bits for a bit address and in
    bytes otherwise. -/
def parseAddress (text : List Char) : Option (Area × Int × Int) :=
  if text.any (·.toNat ≥ 128) then none else parseUpper (strip (text.map upper))

theorem parseAddress_examples :
    parseAddress "DB1.DBX0.0".toList = some (.db, 1, 0) ∧ parseAddress "m10.5".toList = some (.mk, 0, 85) ∧
    parseAddress " IW20 ".toList = some (.pe, 0, 20) ∧ parseAddress "QD-4".toList = some (.pa, 0, -4) ∧
    parseAddress "DB1.DBX0.8".toList = none ∧ parseAddress "MB20".toList = none ∧
    parseAddress "DB1".toList = none := by decide

theorem dot_not_mem_digits (n : Nat) : '.' ∉ digits n := TagAddress.not_mem_digits n '.' (by decide)

theorem bitOffset_digits (byte bit : Nat) (h : bit ≤ 7) :
    bitOffset (digits byte ++ '.' :: digits bit) = some ((byte * 8 + bit : Nat) : Int) := by
  unfold bitOffset
  rw [TagAddress.splitOn_append '.' _ _ (dot_not_mem_digits byte),
    TagAddress.splitOn_of_not_mem '.' _ (dot_not_mem_digits bit)]
  have : (0 : Int) ≤ bit ∧ (bit : Int) ≤ 7 := by omega
  simp [pyInt_digits, this]

/-- Every bit of every data block has an address that is read back, as do its bytes, words and
    double words. -/
theorem parseUpper_db (number byte bit : Nat) (h : bit ≤ 7) :
    parseUpper ("DB".toList ++ digits number ++ ".DBX".toList ++ digits byte ++ '.' :: digits bit) =
      some (Area.db, (number : Int), ((byte * 8 + bit : Nat) : Int)) := by
  have hs : splitFirst '.' (digits number ++ '.' :: ("DBX".toList ++ (digits byte ++ '.' :: digits bit))) = _ :=
    TagAddress.splitFirst_append '.' _ _ (dot_not_mem_digits number)
  have e1 : "DB".toList = ['D', 'B'] := by decide
  have e2 : "DBX".toList = ['D', 'B', 'X'] := by decide
  have e3 : ".DBX".toList = ['.', 'D', 'B', 'X'] := by decide
  simp only [e1, e2, e3, List.append_assoc, List.cons_append, List.nil_append] at hs ⊢
  simp [parseUpper, hs, pyInt_digits, bitOffset_digits byte bit h]

theorem parseUpper_dbWide (number offset : Nat) (width : Char) (h : width ∈ ['B', 'W', 'D']) :
    parseUpper ("DB".toList ++ digits number ++ ".DB".toList ++ width :: digits offset) =
      some (Area.db, (number : Int), (offset : Int)) := by
  have hs : splitFirst '.' (digits number ++ '.' :: ("DB".toList ++ width :: digits offset)) = _ :=
    TagAddress.splitFirst_append '.' _ _ (dot_not_mem_digits number)
  have e1 : "DB".toList = ['D', 'B'] := by decide
  have e2 : ".DB".toList = ['.', 'D', 'B'] := by decide
  simp only [e1, e2, List.append_assoc, List.cons_append, List.nil_append] at hs ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [parseUpper, hs, pyInt_digits]

/-- The same for the markers, inputs and outputs. -/
theorem areaOffset_text (byte bit : Nat) (h : bit ≤ 7) :
    areaOffset (digits byte ++ '.' :: digits bit) = some ((byte * 8 + bit : Nat) : Int) ∧
      areaOffset ('W' :: digits byte) = some (byte : Int) ∧ areaOffset ('D' :: digits byte) = some (byte : Int) ∧
      areaOffset (digits byte) = some (byte : Int) := by
  have hd := dot_not_mem_digits byte
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [areaOffset, bitOffset_digits byte bit h]
  · simp [areaOffset, hd, pyInt_digits]
  · simp [areaOffset, hd, pyInt_digits]
  · unfold areaOffset
    rw [ite_eq_right hd]
    split
    · rename_i heq
      have := TagAddress.digits_digit byte 'W' (by rw [heq]; simp)
      exact absurd this (by decide)
    · rename_i heq
      have := TagAddress.digits_digit byte 'D' (by rw [heq]; simp)
      exact absurd this (by decide)
    · exact pyInt_digits byte

end LeanS7.DataTypes
