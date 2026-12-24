import LeanS7.TagAddress
import LeanS7.DbLayout

/-!
# python-snap7's DB specification text

`snap7.util.db.parse_specification` reads a data block's layout from text, one member a line:
the byte index (`4` or `4.0`, `0.3` for a BOOL), the name, and the type, as TIA Portal's data
block view lists them:

```
0.0    running     BOOL
2      speed       INT
4.0    name        STRING[20]
```

`parseSpecification` is that function on ASCII text: lines split at `\n`; empty lines and
lines whose first non-blank character is `#` are skipped; the rest must match
`(\d+(\.\d+)?)\s+(.*?)\s+(TYPE(?=\s*#)|\S+$)` after `strip()`, and a later line with the same name
replaces the earlier one in place, as a Python `dict` does. `TYPE` is one of the types `Row` handles, in
upper case: a `#` after one starts a comment, any other `#` is part of the name (python-snap7 since
gijzelaerr/python-snap7#1070). `rowOffset` is where `Row.get_value` then
reads: the bit of a BOOL from `byte.bit`, anything else at the integer part of the index.

`parseSpecification_renderSpec` proves that a specification with distinct, well-formed lines
reads back from its text, `splitNameType_comment` that a comment after the type is dropped, and `parseSpecification_specOfLeaves` that the text written for the
leaves of a `DbLayout` data block reads back with every leaf at its STEP 7 byte and bit.
-/

namespace LeanS7.DbSpec

open LeanS7.TagAddress

/-- One member: `parse_specification`'s key and value `(index, type)`. -/
structure Entry where
  name : List Char
  index : List Char
  type : List Char
  deriving DecidableEq, Repr

/-- `\d+(\.\d+)?`: the index and what follows it. -/
def splitIndex (s : List Char) : Option (List Char × List Char) :=
  let a := s.takeWhile isAsciiDigit
  if a = [] then none
  else match s.dropWhile isAsciiDigit with
    | '.' :: r =>
      let b := r.takeWhile isAsciiDigit
      if b = [] then none else some (a ++ '.' :: b, r.dropWhile isAsciiDigit)
    | r => some (a, r)

/-- The types `Row` handles, but for the strings with a length: snap7.util.db's `_TYPES`. -/
def typeWords : List (List Char) :=
  ["BOOL", "BYTE", "WORD", "DWORD", "LWORD", "SINT", "USINT", "INT", "UINT", "DINT", "UDINT", "LINT", "ULINT",
    "REAL", "LREAL", "CHAR", "WCHAR", "S5TIME", "TIME", "LTIME", "DATE", "TIME_OF_DAY", "TOD", "LTOD",
    "DATE_AND_TIME", "DT", "LDT", "DTL"].map String.toList

/-- `(?=\s*#)` -/
def startsComment (s : List Char) : Bool := (s.dropWhile isSpace).head? == some '#'

/-- `word\[\d+\](?=\s*#)` -/
def stringComment (s word : List Char) : Option (List Char) :=
  if word.isPrefixOf s then
    match s.drop word.length with
    | '[' :: r =>
      match r.dropWhile isAsciiDigit with
      | ']' :: rest =>
        if r.takeWhile isAsciiDigit ≠ [] ∧ startsComment rest then
          some (word ++ '[' :: (r.takeWhile isAsciiDigit ++ [']']))
        else none
      | _ => none
    | _ => none
  else none

/-- The type at the start of `s`, if a comment follows it. -/
def commentType (s : List Char) : Option (List Char) :=
  match typeWords.find? fun w => w.isPrefixOf s && startsComment (s.drop w.length) with
  | some w => some w
  | none => ["STRING", "FSTRING", "WSTRING"].findSome? fun w => stringComment s w.toList

/-- `TYPE(?=\s*#)|\S+$` at the start of `s`. -/
def typeAt (s : List Char) : Option (List Char) :=
  match commentType s with
  | some t => some t
  | none => if s.all (fun c => !isSpace c) then some s else none

/-- `(.*?)\s+(TYPE(?=\s*#)|\S+$)`: the type starts at the first word that `typeAt` accepts, and the
    name is what comes before it. `seen` holds the characters already passed, last first. -/
def scan (seen : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if !isSpace c && seen.head?.any isSpace then
      match typeAt (c :: cs) with
      | some t => some (strip seen.reverse, t)
      | none => scan (c :: seen) cs
    else scan (c :: seen) cs

/-- The name, stripped, and the type in what follows the index (which starts with a blank). With
    nothing but blanks before the type the name is empty, if there are two of them. -/
def splitNameType (r : List Char) : Option (List Char × List Char) :=
  match scan [] (r.dropWhile isSpace) with
  | some x => some x
  | none =>
    if 2 ≤ (r.takeWhile isSpace).length ∧ r.dropWhile isSpace ≠ [] then
      (typeAt (r.dropWhile isSpace)).map fun t => ([], t)
    else none

/-- One line of the specification. -/
def parseLine (line : List Char) : Option Entry :=
  if line = [] ∨ (line.dropWhile isSpace).head? = some '#' then none
  else match splitIndex (strip line) with
    | some (index, r) =>
      if r.head?.any isSpace then (splitNameType r).map fun (name, type) => { name, index, type }
      else none
    | none => none

/-- `dict[name] = (index, type)`: a new name goes last, a known one keeps its place. -/
def insert (e : Entry) : List Entry → List Entry
  | [] => [e]
  | x :: xs => if x.name = e.name then e :: xs else x :: insert e xs

def step (acc : List Entry) (line : List Char) : List Entry :=
  match parseLine line with
  | some e => insert e acc
  | none => acc

/-- `parse_specification`, on ASCII text. -/
def parseSpecification (text : List Char) : List Entry :=
  (splitOn '\n' text).foldl step []

/-! ## Where `Row.get_value` reads -/

/-- The integer part of an index, `int(float(index))` (python-snap7 goes through a float, which
    rounds an index of 16 or more digits; the model does not). -/
def intPart (index : List Char) : Nat := digitsValue (index.takeWhile isAsciiDigit)

/-- `Row.get_value`'s byte and, for a BOOL, bit (the row and layout offsets left at 0): a BOOL
    needs `byte.bit`, other types read at the integer part of the index. -/
def rowOffset (e : Entry) : Option (Nat × Option Nat) :=
  if e.type.map upper = boolType then
    match splitOn '.' e.index with
    | [a, b] => some (digitsValue a, some (digitsValue b))
    | _ => none
  else some (intPart e.index, none)

/-! ## Writing a specification -/

def renderLine (e : Entry) : List Char := e.index ++ ' ' :: (e.name ++ ' ' :: e.type)

/-- One line per entry. -/
def renderSpec (es : List Entry) : List Char := ['\n'].intercalate (es.map renderLine)

/-- No word of `name` but the first reads as a type with a comment after it, on a line where `tail`
    follows the name: `Valve TIME #1` is such a name, `Valve Time #1` is not. -/
def NameClear (name tail : List Char) : Prop :=
  ∀ a c b, name = a ++ c :: b → isSpace c = true → commentType (b ++ ' ' :: tail) = none

/-- What a line needs to read back as itself: an index of digits, optionally `.` and digits; a
    name without line breaks or blanks at its ends (it may be empty); a type without blanks; and no
    type before a `#`, which would start a comment. -/
structure LineForm (e : Entry) : Prop where
  intPart : e.index.takeWhile isAsciiDigit ≠ []
  index : e.index = e.index.takeWhile isAsciiDigit ∨
    ∃ b, b ≠ [] ∧ b.all isAsciiDigit ∧ e.index = e.index.takeWhile isAsciiDigit ++ '.' :: b
  nameNewline : '\n' ∉ e.name
  nameHead : ∀ c, e.name.head? = some c → isSpace c = false
  nameLast : ∀ c, e.name.getLast? = some c → isSpace c = false
  type : e.type ≠ []
  typeChars : ∀ c ∈ e.type, isSpace c = false
  nameClear : NameClear e.name e.type
  typeClear : commentType e.type = none

/-! ## Lemmas -/

theorem takeDrop (p : Char → Bool) (a rest : List Char) (ha : ∀ c ∈ a, p c = true)
    (hr : ∀ c, rest.head? = some c → p c = false) :
    (a ++ rest).takeWhile p = a ∧ (a ++ rest).dropWhile p = rest := by
  induction a with
  | nil =>
    cases rest with
    | nil => simp
    | cons x xs => simp [hr x rfl]
  | cons x xs ih =>
    have hx := ha x (by simp)
    obtain ⟨h1, h2⟩ := ih (fun c h => ha c (by simp [h]))
    simp [hx, h1, h2]

theorem takeWhile_all (p : Char → Bool) : ∀ (s : List Char), ∀ c ∈ s.takeWhile p, p c = true
  | [] => by simp
  | x :: xs => by
    intro c hc
    cases hx : p x
    · simp [hx] at hc
    · simp only [List.takeWhile_cons, hx, ite_true, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hx
      · exact takeWhile_all p xs c hc

theorem space_not_digit : isAsciiDigit ' ' = false ∧ isAsciiDigit '.' = false ∧ isSpace ' ' = true ∧
    isSpace '\n' = true ∧ isAsciiDigit '\n' = false := by decide

theorem digit_not_space (c : Char) (h : isAsciiDigit c = true) : isSpace c = false := by
  simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at h
  have h0 : ('0' : Char).val.toNat = 48 := rfl
  have h9 : ('9' : Char).val.toNat = 57 := rfl
  rw [h0, h9] at h
  cases hs : isSpace c
  · rfl
  · simp only [isSpace, Bool.or_eq_true, beq_iff_eq] at hs
    exfalso
    rcases hs with (((((((((h' | h') | h') | h') | h') | h') | h') | h') | h') | h') <;>
      (subst h'; simp at h)

/-- The text after the index. -/
theorem splitIndex_render (e : Entry) (hf : LineForm e) (tail : List Char) (ht : tail.head? = some ' ') :
    splitIndex (e.index ++ tail) = some (e.index, tail) := by
  have htail : ∀ c, tail.head? = some c → isAsciiDigit c = false := by
    intro c hc; rw [ht] at hc; cases hc; decide
  have hsp : ∀ c, tail.head? = some c → c ≠ '.' := by
    intro c hc; rw [ht] at hc; cases hc; decide
  obtain ⟨a, ha_def⟩ : ∃ a, e.index.takeWhile isAsciiDigit = a := ⟨_, rfl⟩
  have ha := takeWhile_all isAsciiDigit e.index
  have hfi := hf.intPart
  have hfx := hf.index
  rw [ha_def] at ha hfi hfx
  rcases hfx with h | ⟨b, hb, hball, h⟩
  · rw [h]
    obtain ⟨h1, h2⟩ := takeDrop isAsciiDigit a tail ha htail
    unfold splitIndex
    simp only [h1, h2, hfi, ite_false]
    cases tail with
    | nil => simp at ht
    | cons x xs =>
      simp at ht
      subst ht
      simp
  · rw [h]
    have hb' := List.all_eq_true.mp hball
    obtain ⟨h1, h2⟩ := takeDrop isAsciiDigit a ('.' :: b ++ tail) ha (by intro c hc; simp at hc; subst hc; decide)
    obtain ⟨h3, h4⟩ := takeDrop isAsciiDigit b tail hb' htail
    unfold splitIndex
    simp only [List.append_assoc, List.cons_append] at h1 h2 ⊢
    simp only [h1, h2, hfi, ite_false, h3, h4, hb]

theorem strip_padded (name : List Char) (hne : name ≠ [])
    (hh : ∀ c, name.head? = some c → isSpace c = false)
    (hl : ∀ c, name.getLast? = some c → isSpace c = false) :
    strip (' ' :: (name ++ [' '])) = name := by
  have h1 : (' ' :: (name ++ [' '])).dropWhile isSpace = name ++ [' '] := by
    rw [List.dropWhile_cons_of_pos (by decide)]
    exact dropWhile_of_head _ _ (by
      intro c hc
      cases name with
      | nil => exact absurd rfl hne
      | cons x xs => simp at hc; subst hc; exact hh _ rfl)
  have h2 : (name ++ [' ']).reverse.dropWhile isSpace = name.reverse := by
    rw [List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    rw [List.dropWhile_cons_of_pos (by decide)]
    exact dropWhile_of_head _ _ (by
      intro c hc
      rw [List.head?_reverse] at hc
      exact hl c hc)
  have h3 : (' ' :: name.reverse).dropWhile isSpace = name.reverse := by
    rw [List.dropWhile_cons_of_pos (by decide)]
    exact dropWhile_of_head _ _ (by intro c hc; rw [List.head?_reverse] at hc; exact hl c hc)
  simp [strip, h1, h3]

theorem scan_solid : ∀ (s seen : List Char), (∀ c ∈ s, isSpace c = false) → seen.head?.any isSpace = false →
    scan seen s = none
  | [], _, _, _ => rfl
  | c :: cs, seen, h, hs => by
    have hc := h c (by simp)
    simp only [scan, hs, Bool.and_false, Bool.false_eq_true, ite_false]
    exact scan_solid cs (c :: seen) (fun x hx => h x (by simp [hx])) (by simp [hc])

theorem typeAt_blank (a b : List Char) (h : commentType (a ++ ' ' :: b) = none) : typeAt (a ++ ' ' :: b) = none := by
  have hs : isSpace ' ' = true := by decide
  simp [typeAt, h, hs]

/-- The scan passes over the name. -/
theorem scan_name (tail : List Char) : ∀ (n seen : List Char), NameClear (seen.reverse ++ n) tail →
    scan seen (n ++ ' ' :: tail) = scan (' ' :: (n.reverse ++ seen)) tail
  | [], seen, _ => by
    have hs : isSpace ' ' = true := by decide
    simp [scan, hs]
  | c :: cs, seen, h => by
    have ih := scan_name tail cs (c :: seen) (by simpa using h)
    have hstep : scan seen (c :: (cs ++ ' ' :: tail)) = scan (c :: seen) (cs ++ ' ' :: tail) := by
      by_cases hc : (!isSpace c && seen.head?.any isSpace) = true
      · cases hseen : seen with
        | nil => rw [hseen] at hc; simp at hc
        | cons x xs =>
          rw [hseen] at hc h
          simp only [List.head?_cons, Option.any_some, Bool.and_eq_true] at hc
          have := h xs.reverse x (c :: cs) (by simp) hc.2
          have ht := typeAt_blank (c :: cs) tail this
          simp only [List.cons_append] at ht
          simp only [scan, ht]
          simp
      · simp only [scan, hc]
        simp
    simp only [List.cons_append]
    rw [hstep, ih]
    simp

/-- The name and the type, when `typeAt` finds the type after the name. -/
theorem splitNameType_found (name tail t : List Char) (hne : name ≠ [])
    (hh : ∀ c, name.head? = some c → isSpace c = false) (hl : ∀ c, name.getLast? = some c → isSpace c = false)
    (hclear : NameClear name tail) (ht : ∃ c, tail.head? = some c ∧ isSpace c = false) (hat : typeAt tail = some t) :
    splitNameType (' ' :: (name ++ ' ' :: tail)) = some (name, t) := by
  have hdrop : (' ' :: (name ++ ' ' :: tail)).dropWhile isSpace = name ++ ' ' :: tail := by
    rw [List.dropWhile_cons_of_pos (by decide)]
    exact dropWhile_of_head _ _ (by
      intro c hc
      cases name with
      | nil => exact absurd rfl hne
      | cons x xs => simp at hc; subst hc; exact hh _ rfl)
  have hstrip : strip (name ++ [' ']) = name := by
    have h := strip_padded name hne hh hl
    unfold strip at h ⊢
    rwa [List.dropWhile_cons_of_pos (by decide)] at h
  have hscan : scan [] (name ++ ' ' :: tail) = some (name, t) := by
    rw [scan_name tail name [] (by simpa using hclear)]
    obtain ⟨c, hc, hsp⟩ := ht
    cases tail with
    | nil => simp at hc
    | cons x xs =>
      simp at hc; subst hc
      have hs : isSpace ' ' = true := by decide
      simp [scan, hsp, hs, hat, hstrip]
  simp only [splitNameType, hdrop, hscan]

theorem splitNameType_render (e : Entry) (hf : LineForm e) :
    splitNameType (' ' :: (e.name ++ ' ' :: e.type)) = some (e.name, e.type) := by
  have hall : e.type.all (fun c => !isSpace c) = true :=
    List.all_eq_true.mpr fun c hc => by simp [hf.typeChars c hc]
  have hat : typeAt e.type = some e.type := by simp only [typeAt, hf.typeClear, hall, ite_true]
  have hhead : ∃ c, e.type.head? = some c ∧ isSpace c = false := by
    cases h : e.type with
    | nil => exact absurd h hf.type
    | cons x xs => exact ⟨x, rfl, hf.typeChars x (by simp [h])⟩
  by_cases hn : e.name = []
  · have h0 : ∀ c, e.type.head? = some c → isSpace c = false := by
      intro c hc; obtain ⟨d, hd, hs⟩ := hhead; rw [hd] at hc; cases hc; exact hs
    obtain ⟨h1, h2⟩ := takeDrop isSpace [' ', ' '] e.type (by simp; decide) h0
    simp only [List.cons_append, List.nil_append] at h1 h2
    simp only [hn, List.nil_append, splitNameType, h1, h2, scan_solid e.type [] hf.typeChars rfl, hat]
    simp [hf.type]
  · exact splitNameType_found _ _ _ hn hf.nameHead hf.nameLast hf.nameClear hhead hat

/-- A `#` comment after a type that `Row` handles is dropped. -/
theorem splitNameType_comment (name type rest : List Char) (hne : name ≠ [])
    (hh : ∀ c, name.head? = some c → isSpace c = false) (hl : ∀ c, name.getLast? = some c → isSpace c = false)
    (hclear : NameClear name (type ++ rest)) (hw : type ∈ typeWords) (hc : commentType (type ++ rest) = some type) :
    splitNameType (' ' :: (name ++ ' ' :: (type ++ rest))) = some (name, type) := by
  refine splitNameType_found _ _ _ hne hh hl hclear ?_ (by simp only [typeAt, hc])
  have : ∀ w ∈ typeWords, ∃ c, w.head? = some c ∧ isSpace c = false := by decide
  obtain ⟨c, h1, h2⟩ := this type hw
  refine ⟨c, ?_, h2⟩
  cases type with
  | nil => simp at h1
  | cons x xs => simpa using h1

/-! ### Text without a `#` holds no comment -/

theorem startsComment_mem (s : List Char) (h : startsComment s = true) : '#' ∈ s := by
  simp only [startsComment, beq_iff_eq] at h
  exact (List.dropWhile_sublist _).mem (List.mem_of_mem_head? h)

theorem stringComment_none (s w : List Char) (h : '#' ∉ s) : stringComment s w = none := by
  unfold stringComment
  split
  · split
    · rename_i r hr
      split
      · rename_i rest hrest
        have hnot : startsComment rest = false := by
          cases hs : startsComment rest
          · rfl
          · exfalso
            apply h
            have h1 := startsComment_mem rest hs
            have h2 : '#' ∈ r := (List.dropWhile_sublist isAsciiDigit).mem (by rw [hrest]; simp [h1])
            exact List.mem_of_mem_drop (by rw [hr]; simp [h2])
        simp [hnot]
      · rfl
    · rfl
  · rfl

theorem commentType_none (s : List Char) (h : '#' ∉ s) : commentType s = none := by
  have h1 : (typeWords.find? fun w => w.isPrefixOf s && startsComment (s.drop w.length)) = none := by
    rw [List.find?_eq_none]
    intro w _ hw
    simp only [Bool.and_eq_true] at hw
    exact h (List.mem_of_mem_drop (startsComment_mem _ hw.2))
  simp only [commentType, h1, List.findSome?_cons, stringComment_none s _ h, List.findSome?_nil]

/-- A name and a type without a `#` are clear. -/
theorem nameClear_of_no_hash (name tail : List Char) (hn : '#' ∉ name) (ht : '#' ∉ tail) : NameClear name tail := by
  intro a c b h _
  apply commentType_none
  subst h
  simp only [List.mem_append, List.mem_cons, not_or] at hn ⊢
  exact ⟨hn.2.2, by decide, ht⟩

theorem renderLine_head (e : Entry) (hf : LineForm e) :
    ∃ c, (renderLine e).head? = some c ∧ isAsciiDigit c = true := by
  have hne := hf.intPart
  have ha := takeWhile_all isAsciiDigit e.index
  cases h : e.index.takeWhile isAsciiDigit with
  | nil => exact absurd h hne
  | cons x xs =>
    refine ⟨x, ?_, ha x (by rw [h]; simp)⟩
    have hx : e.index.head? = some x := by
      have := List.takeWhile_append_dropWhile (p := isAsciiDigit) (l := e.index)
      rw [h] at this
      rw [← this]; simp
    cases hi : e.index with
    | nil => rw [hi] at hx; simp at hx
    | cons y ys => rw [hi] at hx; simp at hx; subst hx; simp [renderLine, hi]

theorem parseLine_render (e : Entry) (hf : LineForm e) : parseLine (renderLine e) = some e := by
  obtain ⟨c, hc, hd⟩ := renderLine_head e hf
  have hsp := digit_not_space c hd
  have hne : renderLine e ≠ [] := by intro h; rw [h] at hc; simp at hc
  have hdrop : (renderLine e).dropWhile isSpace = renderLine e := dropWhile_of_head _ _ (by
    intro x hx; rw [hc] at hx; cases hx; exact hsp)
  have hhash : (renderLine e).head? ≠ some '#' := by
    rw [hc]; intro h; cases h; revert hd; decide
  have hstrip : strip (renderLine e) = renderLine e := by
    apply strip_of_ends
    · intro x hx; rw [hc] at hx; cases hx; exact hsp
    · intro x hx
      have : (renderLine e).reverse = e.type.reverse ++ ' ' :: (e.name.reverse ++ ' ' :: e.index.reverse) := by
        simp [renderLine]
      rw [this] at hx
      cases ht : e.type.reverse with
      | nil => simp at ht; exact absurd ht hf.type
      | cons y ys =>
        rw [ht] at hx; simp at hx; subst hx
        exact hf.typeChars _ (List.mem_reverse.mp (by rw [ht]; simp))
  unfold parseLine
  simp only [hne, hdrop, hhash, false_or, ite_false, hstrip]
  rw [show renderLine e = e.index ++ ' ' :: (e.name ++ ' ' :: e.type) from rfl,
    splitIndex_render e hf _ rfl]
  simp [splitNameType_render e hf, isSpace]

/-! ## The whole specification -/

theorem insert_new (e : Entry) : ∀ (acc : List Entry), e.name ∉ acc.map Entry.name → insert e acc = acc ++ [e]
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [insert, Ne.symm h.1, insert_new e xs h.2]

theorem renderLine_newline (e : Entry) (hf : LineForm e) : '\n' ∉ renderLine e := by
  intro h
  simp only [renderLine, List.mem_append, List.mem_cons] at h
  rcases h with h | h | h | h | h
  · have := (List.takeWhile_append_dropWhile (p := isAsciiDigit) (l := e.index))
    rcases hf.index with hi | ⟨b, _, hb, hi⟩
    · rw [hi] at h; have := takeWhile_all isAsciiDigit e.index _ h; revert this; decide
    · rw [hi] at h
      simp only [List.mem_append, List.mem_cons] at h
      rcases h with h | h | h
      · have := takeWhile_all isAsciiDigit e.index _ h; revert this; decide
      · cases h
      · have := List.all_eq_true.mp hb _ h; revert this; decide
  · cases h
  · exact hf.nameNewline h
  · cases h
  · have := hf.typeChars _ h; simp [isSpace] at this

theorem foldl_render (es : List Entry) (hf : ∀ e ∈ es, LineForm e) (hne : es ≠ []) :
    ∀ (acc : List Entry), (acc ++ es).map Entry.name |>.Nodup →
      (splitOn '\n' (renderSpec es)).foldl step acc = acc ++ es := by
  induction es with
  | nil => exact absurd rfl hne
  | cons e rest ih =>
    intro acc hnd
    have he := hf e (by simp)
    have hstep : step acc (renderLine e) = acc ++ [e] := by
      have hnot : e.name ∉ acc.map Entry.name := by
        intro h
        simp only [List.map_append, List.map_cons, List.nodup_append, List.mem_cons] at hnd
        exact hnd.2.2 _ h _ (Or.inl rfl) rfl
      simp [step, parseLine_render e he, insert_new e acc hnot]
    cases rest with
    | nil =>
      simp [renderSpec, splitOn_of_not_mem _ _ (renderLine_newline e he), hstep]
    | cons e2 rest2 =>
      have hsplit : renderSpec (e :: e2 :: rest2) = renderLine e ++ '\n' :: renderSpec (e2 :: rest2) := by
        simp [renderSpec, List.intercalate_cons_cons]
      rw [hsplit, splitOn_append _ _ _ (renderLine_newline e he), List.foldl_cons, hstep]
      have := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) (by simp) (acc ++ [e]) (by simpa using hnd)
      simpa using this

/-- A specification with distinct names and well-formed lines reads back from its text. -/
theorem parseSpecification_renderSpec (es : List Entry) (hf : ∀ e ∈ es, LineForm e)
    (hnd : (es.map Entry.name).Nodup) : parseSpecification (renderSpec es) = es := by
  cases es with
  | nil => rfl
  | cons e rest =>
    have := foldl_render (e :: rest) hf (by simp) [] (by simpa using hnd)
    simpa [parseSpecification] using this

/-! ## From a `DbLayout` data block -/

/-- The type name python-snap7 reads, as TIA Portal writes it. -/
def elemName : DbLayout.Elem → List Char
  | .bool => "BOOL".toList | .byte => "BYTE".toList | .char => "CHAR".toList | .sint => "SINT".toList
  | .usint => "USINT".toList | .uaMask => "OPC_UA_LOCALIZEDTEXTENCODINGMASK".toList
  | .word => "WORD".toList | .int => "INT".toList | .uint => "UINT".toList | .wchar => "WCHAR".toList
  | .s5time => "S5TIME".toList | .date => "DATE".toList | .hwIo => "HW_IO".toList
  | .dbAny => "DB_ANY".toList | .obAny => "OB_ANY".toList | .dword => "DWORD".toList
  | .dint => "DINT".toList | .udint => "UDINT".toList | .real => "REAL".toList | .time => "TIME".toList
  | .tod => "TIME_OF_DAY".toList | .connRId => "CONN_R_ID".toList | .eventAny => "EVENT_ANY".toList
  | .uaLen => "OPC_UA_BYTESTRINGACTUALLENGTH".toList | .lword => "LWORD".toList | .lint => "LINT".toList
  | .ulint => "ULINT".toList | .lreal => "LREAL".toList | .ltime => "LTIME".toList | .ltod => "LTOD".toList
  | .ldt => "LDT".toList | .dateAndTime => "DATE_AND_TIME".toList | .dtl => "DTL".toList
  | .string n => stringType ++ '[' :: (digits n ++ [']'])
  | .wstring n => wstringType ++ '[' :: (digits n ++ [']'])

/-- A leaf's line: `byte.bit` and BOOL, or `byte.0` and its type, as TIA Portal lists offsets. -/
def entryOfLeaf (l : DbLayout.Leaf) : Entry :=
  { name := l.path.toList, index := digits l.byte ++ '.' :: digits (l.bit.getD 0), type := elemName l.elem }

def specOfLeaves (ls : List DbLayout.Leaf) : List Entry := ls.map entryOfLeaf

/-- A path that fits on a line: no line break, no blank at either end. -/
def PathForm (p : String) : Prop :=
  '\n' ∉ p.toList ∧ (∀ c, p.toList.head? = some c → isSpace c = false) ∧
    (∀ c, p.toList.getLast? = some c → isSpace c = false)

theorem elemName_spec (e : DbLayout.Elem) : elemName e ≠ [] ∧ (∀ c ∈ elemName e, isSpace c = false) ∧
    (elemName e).map upper = elemName e ∧ (elemName e = boolType ↔ e = .bool) := by
  have hd : ∀ n, ∀ c ∈ digits n, isSpace c = false ∧ upper c = c := by
    intro n c hc
    have h := digits_digit n c hc
    refine ⟨digit_not_space c h, ?_⟩
    have := renderChar_spec c (by simp [renderChar, h])
    simp only [upper]
    have : ('a' ≤ c && c ≤ 'z') = false := by simpa [Bool.and_eq_true] using this.2.2
    simp [this]
  have hmap : ∀ n, (digits n).map upper = digits n := fun n =>
    (List.map_congr_left (fun c hc => (hd n c hc).2)).trans (List.map_id _)
  have htext : ∀ (k : List Char) n, (∀ c ∈ k, isSpace c = false) → k.map upper = k → k ≠ boolType.take k.length →
      (k ++ '[' :: (digits n ++ [']'])) ≠ [] ∧ (∀ c ∈ k ++ '[' :: (digits n ++ [']']), isSpace c = false) ∧
      (k ++ '[' :: (digits n ++ [']'])).map upper = k ++ '[' :: (digits n ++ [']']) ∧
      (k ++ '[' :: (digits n ++ [']']) = boolType ↔ False) := by
    intro k n hk hku hkb
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with hc | hc | hc | hc | hc
      · exact hk c hc
      · subst hc; decide
      · exact (hd n c hc).1
      · subst hc; decide
      · simp at hc
    · simp [hku, hmap]; decide
    · simp only [iff_false]
      intro h
      apply hkb
      have := congrArg (List.take k.length) h
      simpa using this
  cases e
  case string n =>
    have := htext stringType n (by decide) (by decide) (by decide)
    exact ⟨this.1, this.2.1, this.2.2.1, by simpa [elemName] using this.2.2.2⟩
  case wstring n =>
    have := htext wstringType n (by decide) (by decide) (by decide)
    exact ⟨this.1, this.2.1, this.2.2.1, by simpa [elemName] using this.2.2.2⟩
  all_goals (refine ⟨by simp [elemName], ?_, ?_, ?_⟩ <;> decide)

theorem elemName_no_hash (e : DbLayout.Elem) : '#' ∉ elemName e := by
  have hd : ∀ n, '#' ∉ digits n := fun n h => by
    have := digits_digit n _ h; revert this; decide
  cases e
  case string n => simp [elemName, stringType, hd n]
  case wstring n => simp [elemName, wstringType, hd n]
  all_goals decide

theorem lineForm_leaf (l : DbLayout.Leaf) (hp : PathForm l.path)
    (hc : NameClear l.path.toList (elemName l.elem)) : LineForm (entryOfLeaf l) := by
  have ⟨htne, hts, _, _⟩ := elemName_spec l.elem
  have hdig := digits_digit l.byte
  obtain ⟨h1, _⟩ := takeDrop isAsciiDigit (digits l.byte) ('.' :: digits (l.bit.getD 0)) hdig
    (by intro c hc; simp at hc; subst hc; decide)
  refine ⟨?_, ?_, hp.1, hp.2.1, hp.2.2, htne, hts, hc, commentType_none _ (elemName_no_hash _)⟩
  · simp [entryOfLeaf, h1, digits_ne_nil]
  · right
    exact ⟨digits (l.bit.getD 0), digits_ne_nil _, List.all_eq_true.mpr (digits_digit _), by simp [entryOfLeaf, h1]⟩

theorem rowOffset_leaf (l : DbLayout.Leaf) (hv : l.Valid) : rowOffset (entryOfLeaf l) = some (l.byte, l.bit) := by
  have ⟨_, _, hup, hbool⟩ := elemName_spec l.elem
  have hb := sep_not_mem_digits l.byte
  have hbit := sep_not_mem_digits (l.bit.getD 0)
  obtain ⟨h1, _⟩ := takeDrop isAsciiDigit (digits l.byte) ('.' :: digits (l.bit.getD 0)) (digits_digit _)
    (by intro c hc; simp at hc; subst hc; decide)
  unfold DbLayout.Leaf.Valid at hv
  cases hl : l.bit with
  | some b =>
    rw [hl] at hv
    obtain ⟨he, _⟩ := hv
    have hn : elemName l.elem = boolType := hbool.mpr he
    have hbu : boolType.map upper = boolType := by decide
    simp only [rowOffset, entryOfLeaf, hn, hbu, ite_true, hl, Option.getD_some]
    rw [splitOn_append _ _ _ hb.2.1, splitOn_of_not_mem _ _ (sep_not_mem_digits b).2.1]
    simp [digitsValue_digits]
  | none =>
    rw [hl] at hv
    have hn : elemName l.elem ≠ boolType := fun h => by
      rw [hbool.mp h] at hv; simp [DbLayout.Elem.isBool] at hv
    simp only [hl, Option.getD_none] at h1
    simp only [rowOffset, entryOfLeaf, hup, hn, ite_false, hl, Option.getD_none, intPart]
    simp [h1, digitsValue_digits]

/-- The specification written for a data block's leaves reads back, and python-snap7's `Row`
    reads each leaf at its STEP 7 byte and bit. A path without a `#` is clear (`nameClear_of_no_hash`). -/
theorem parseSpecification_specOfLeaves (ls : List DbLayout.Leaf) (hp : ∀ l ∈ ls, PathForm l.path)
    (hc : ∀ l ∈ ls, NameClear l.path.toList (elemName l.elem))
    (hv : ∀ l ∈ ls, l.Valid) (hnd : (ls.map DbLayout.Leaf.path).Nodup) :
    (parseSpecification (renderSpec (specOfLeaves ls))).map rowOffset = ls.map fun l => some (l.byte, l.bit) := by
  have hnames : ((specOfLeaves ls).map Entry.name).Nodup := by
    simp only [specOfLeaves, List.map_map]
    have : (Entry.name ∘ entryOfLeaf) = (String.toList ∘ DbLayout.Leaf.path) := rfl
    rw [this, ← List.map_map]
    exact List.Pairwise.map String.toList (fun a b h heq => h (by simpa using congrArg String.ofList heq)) hnd
  rw [parseSpecification_renderSpec _ (by
    intro e he
    simp only [specOfLeaves, List.mem_map] at he
    obtain ⟨l, hl, rfl⟩ := he
    exact lineForm_leaf l (hp l hl) (hc l hl)) hnames]
  simp only [specOfLeaves, List.map_map]
  exact List.map_congr_left fun l hl => rowOffset_leaf l (hv l hl)

end LeanS7.DbSpec
