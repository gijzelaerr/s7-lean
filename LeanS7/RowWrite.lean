import LeanS7.DbSpec
import LeanS7.TagValue
import LeanS7.WholeBlock
import LeanS7.Server

/-!
# Writing a DB row

`Row.set_value` in python-snap7's `snap7/util/db.py`: a value is written over the bytes of a DB at
a member's place, by the member's type. `Row.write` and `Row.read` move the row between those
bytes and the PLC.

A `Value` is what the application gives: a Python `bool`, `int`, `float`, `str`, `date`, `datetime`
or `timedelta`. A float is given as its bits in both sizes, so REAL and LREAL take only a float
here, where python-snap7 also takes numbers and text that Python's `float()` reads. Digits are
ASCII, and a place before the start of the bytes is refused.
-/

namespace LeanS7.RowWrite

open LeanS7.DateTime
open LeanS7.TagAddress (isAsciiDigit digits digitChar digitsValue splitOn strip upper boolType stringType wstringType fstringType)
open LeanS7.TagValue (Scalar Codec codecs)
open LeanS7.Server (replaceAt)

/-! ## Values -/

structure Moment where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  microsecond : Nat
  deriving DecidableEq, Repr

inductive Value where
  | bool (b : Bool)
  | int (i : Int)
  /-- A `float`: its bits as a REAL, if it is not too large for one, and as an LREAL. -/
  | float (single : Option Nat) (double : Nat)
  /-- A `str`, as code points. -/
  | text (points : List Nat)
  | date (year month day : Nat)
  | moment (m : Moment)
  /-- A `timedelta`, in microseconds. -/
  | span (microseconds : Int)
  deriving DecidableEq, Repr

/-- `date.toordinal()`: the days since the last day of the year 0. -/
def ordinal (year month day : Nat) : Nat :=
  let y := year - 1
  let before := [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334].getD (month - 1) 0
  365 * y + y / 4 - y / 100 + y / 400 + before + (if 2 < month ∧ isLeap year then 1 else 0) + day

/-- A CPU's day of the week, 1 for a Sunday. -/
def weekday (year month day : Nat) : Nat := ordinal year month day % 7 + 1

/-! ## Times as text -/

/-- One to three digits after a point, as thousandths; `"5"` is 500. -/
def fraction (places : Nat) (s : List Char) : Option Nat :=
  if s ≠ [] ∧ s.length ≤ places ∧ s.all isAsciiDigit then
    some (digitsValue (s ++ List.replicate (places - s.length) '0'))
  else none

/-- A number of at most `width` digits up to `most`, with a zero in front only when `zero`. -/
def smallNumber (width most : Nat) (s : List Char) : Option Nat :=
  if s ≠ [] ∧ s.length ≤ width ∧ s.all isAsciiDigit ∧ digitsValue s ≤ most then some (digitsValue s) else none

/-- `set_time`'s text `[-]days:hours:minutes:seconds.ms`, in milliseconds. Minutes and seconds
    take no zero in front. -/
def parseTime (s : List Char) : Option Int := do
  let (negative, s) := match s with
    | '-' :: rest => (true, rest)
    | _ => (false, s)
  match splitOn ':' s with
  | [days, hours, minutes, rest] =>
    match splitOn '.' rest with
    | [seconds, ms] =>
      if (hours.length = 2 ∧ hours.head? = some '0') ∨ (minutes.length = 2 ∧ minutes.head? = some '0') ∨ (seconds.length = 2 ∧ seconds.head? = some '0') then none
      let d ← smallNumber 2 99 days
      let h ← smallNumber 2 23 hours
      let m ← smallNumber 2 59 minutes
      let sec ← smallNumber 2 59 seconds
      let total : Nat := (((d * 24 + h) * 60 + m) * 60 + sec) * 1000 + (← fraction 3 ms)
      pure (if negative then -(total : Int) else total)
    | _ => none
  | _ => none

/-- `set_s5time`'s text `H:MM:SS[.ffffff]`, in microseconds. -/
def parseS5Time (s : List Char) : Option Nat := do
  let two (s : List Char) : Option Nat := if s.length = 2 then smallNumber 2 59 s else none
  match splitOn ':' (strip s) with
  | [hours, minutes, rest] =>
    let h ← if hours ≠ [] ∧ hours.all isAsciiDigit then some (digitsValue hours) else none
    let m ← two minutes
    let (sec, us) ← match splitOn '.' rest with
      | [seconds] => pure (← two seconds, 0)
      | [seconds, part] => pure (← two seconds, ← fraction 6 part)
      | _ => none
    pure (((h * 60 + m) * 60 + sec) * 1000000 + us)
  | _ => none

/-- `get_time`'s text of a TIME, in milliseconds. -/
def timeText (ms : Int) : List Char :=
  let n := ms.natAbs
  let d (k : Nat) := digitChar (k % 10)
  (if ms < 0 then ['-'] else []) ++ (digits (n / 86400000) ++ ':' :: (digits (n / 3600000 % 24) ++ ':' ::
    (digits (n / 60000 % 60) ++ ':' :: (digits (n / 1000 % 60) ++ '.' :: [d (n / 100), d (n / 10), d n]))))

/-- A duration as Python's `str(timedelta)` writes it, in microseconds; the same text for less
    than a day. -/
def spanText (us : Nat) : List Char :=
  let d (k : Nat) := digitChar (k % 10)
  digits (us / 3600000000) ++ ':' :: (d (us / 600000000 % 6) :: d (us / 60000000) :: ':' ::
    d (us / 10000000 % 6) :: d (us / 1000000) :: (if us % 1000000 = 0 then [] else
      '.' :: [d (us / 100000), d (us / 10000), d (us / 1000), d (us / 100), d (us / 10), d us]))

/-! ## The bytes of a value -/

/-- `re.search(r"\d+", type_)`: the size in `STRING[20]`. -/
def firstNumber (type : List Char) : Option Nat :=
  let digits := (type.dropWhile (fun c => !isAsciiDigit c)).takeWhile isAsciiDigit
  if digits = [] then none else some (digitsValue digits)

/-- A signed or an unsigned number. -/
def number (type : List Char) (i : Int) : Option Scalar :=
  if type ∈ ["SINT", "INT", "DINT", "LINT"].map String.toList then some (.int i)
  else if type ∈ ["BYTE", "USINT", "WORD", "UINT", "DWORD", "UDINT", "LWORD", "ULINT"].map String.toList then
    if 0 ≤ i then some (.nat i.toNat) else none
  else none

/-- An S5TIME's milliseconds as the CPU holds them: down to the unit that fits. -/
def s5Round (ms : Int) : Option Scalar :=
  if 0 ≤ ms ∧ ms ≤ 9990000 then
    let unit := s5BaseMs (s5Base ms.toNat)
    some (.nat (ms.toNat / unit * unit))
  else none

/-- The type name and the element a value of a fixed-size type is written as, when the type takes
    a value of that kind. -/
def scalarOf (type : List Char) (value : Value) : Option (List Char × Scalar) :=
  let named (name : String) (s : Scalar) := some (name.toList, s)
  match value with
  | .bool b => (number type (if b then 1 else 0)).map (type, ·)
  | .int i => (number type i).map (type, ·)
  | .float single double =>
    if type = "REAL".toList then single.bind fun bits => named "REAL" (.nat bits)
    else if type = "LREAL".toList then named "LREAL" (.nat double) else none
  | .text points =>
    if type = "CHAR".toList ∨ type = "WCHAR".toList then
      match points with
      | [c] => some (type, .nat c)
      | _ => none
    else if type = "TIME".toList then (parseTime (points.map Char.ofNat)).bind fun ms => named "TIME" (.int ms)
    else if type = "S5TIME".toList then do
      named "S5TIME" (← s5Round ((← parseS5Time (points.map Char.ofNat)) / 1000 : Nat))
    else none
  | .date y m d =>
    if type = "DATE".toList ∧ ordinal 1990 1 1 ≤ ordinal y m d then
      named "DATE" (.nat (ordinal y m d - ordinal 1990 1 1)) else none
  | .span us =>
    if type = "S5TIME".toList then (s5Round (us / 1000)).bind (named "S5TIME")
    else if type = "TOD".toList ∨ type = "TIME_OF_DAY".toList then
      if 0 ≤ us then named "TOD" (.nat (us / 1000).toNat) else none
    else if type = "LTIME".toList then named "LTIME" (.int (us * 1000))
    else if type = "LTOD".toList ∧ 0 ≤ us then named "LTOD" (.nat (us * 1000).toNat)
    else none
  | .moment m =>
    if type = "DT".toList ∨ type = "DATE_AND_TIME".toList then
      named "DT" (.dt ⟨m.year, m.month, m.day, m.hour, m.minute, m.second, m.microsecond / 1000,
        weekday m.year m.month m.day⟩)
    else none

/-- The nanoseconds an LDT holds: since 1970. -/
def ldtNanoseconds (m : Moment) : Option Nat :=
  if m.year < 1970 then none else
  some (((((ordinal m.year m.month m.day - ordinal 1970 1 1) * 24 + m.hour) * 60 + m.minute) * 60 + m.second) *
    1000000000 + m.microsecond * 1000)

/-- `set_wstring`: the maximum, the length and the characters; bytes after the text stay. -/
def wstringBytes (n : Nat) (points : List Nat) : Option (List UInt8) :=
  if n ≤ 16382 ∧ points.length ≤ n ∧ points.all (fun u => u < 65536 && TagValue.notSurrogate u) then
    some (beN 2 n ++ beN 2 points.length ++ points.flatMap (beN 2))
  else none

/-- The bytes `Row.set_value` writes for every type but BOOL; `none` where it raises. -/
def valueBytes (type : List Char) (value : Value) : Option (List UInt8) :=
  match value with
  | .text points =>
    if fstringType.isPrefixOf type then do
      let n ← firstNumber type
      if points.all (· < 256) ∧ points.length ≤ n then
        some (points.map UInt8.ofNat ++ List.replicate (n - points.length) 0x20) else none
    else if stringType.isPrefixOf type then do
      let n ← firstNumber type
      if points.all (· < 256) then TagValue.encodeStr n (.chars (points.map UInt8.ofNat)) else none
    else if wstringType.isPrefixOf type then do wstringBytes (← firstNumber type) points
    else fixed
  | .moment m =>
    if type = "DTL".toList then
      if m.year < 2555 then
        some (encodeDtl ⟨m.year, m.month, m.day, weekday m.year m.month m.day, m.hour, m.minute, m.second,
          m.microsecond * 1000⟩)
      else none
    else if type = "LDT".toList then do
      let ns ← ldtNanoseconds m
      if ns < 256 ^ 8 then some (beN 8 ns) else none
    else fixed
  | _ => fixed
where
  fixed : Option (List UInt8) := do
    let (name, scalar) ← scalarOf type value
    (← codecs.lookup name).encode scalar

/-! ## The row -/

/-- `Row.get_offset`: the byte part of an index, moved by where the row starts and where its
    layout does. -/
def place (dbOffset layoutOffset : Nat) (byte : List Char) : Option Nat :=
  if byte ≠ [] ∧ byte.all isAsciiDigit ∧ layoutOffset ≤ digitsValue byte + dbOffset then
    some (digitsValue byte + dbOffset - layoutOffset)
  else none

/-- The byte with one bit changed, as `set_bool` leaves it. -/
def writeBool (data : List UInt8) (start bit : Nat) (b : Bool) : Option (List UInt8) :=
  match data[start]? with
  | some current => if bit ≤ 7 then some (replaceAt data start [Server.setBit current bit b]) else none
  | none => none

/-- Bytes written at a place where they fit (`_check_space`). -/
def splice (data : List UInt8) (start : Nat) (bytes : List UInt8) : Option (List UInt8) :=
  if start + bytes.length ≤ data.length then some (replaceAt data start bytes) else none

/-- `Row.set_value`: the DB's bytes after it, or `none` where it raises. A BOOL is at `byte.bit`,
    another type at the byte part of its index. -/
def setValue (data : List UInt8) (dbOffset layoutOffset : Nat) (index type : List Char) (value : Value) :
    Option (List UInt8) :=
  let type := type.map upper
  let parts := splitOn '.' index
  if type = boolType then
    match value, parts with
    | .bool b, [byte, bit] => do
      if bit = [] ∨ ¬ bit.all isAsciiDigit then none
      writeBool data (← place dbOffset layoutOffset byte) (digitsValue bit) b
    | _, _ => none
  else do splice data (← place dbOffset layoutOffset (parts.headD [])) (← valueBytes type value)

/-- `Row.write`: where in the PLC's DB the row is written, and the bytes: those of the row from
    its writable part on. -/
def writeRange (data : List UInt8) (dbOffset rowSize rowOffset : Nat) : Nat × List UInt8 :=
  (dbOffset + rowOffset, ((data.drop dbOffset).take rowSize).drop rowOffset)

/-- `Row.read` and `DB.read`: the DB's bytes after those from `dbOffset` on were read from the PLC. -/
def readRow (data : List UInt8) (dbOffset : Nat) (read : List UInt8) : Option (List UInt8) :=
  if read = [] then some data else splice data dbOffset read

/-! ## A DB of rows -/

/-- Where row `i` of a `DB` starts. -/
def rowStart (dbOffset rowSize rowOffset i : Nat) : Nat := i * (rowSize + rowOffset) + dbOffset

/-- Keeping a row under its key: a key seen before keeps its place and gets the new row. -/
def putRow (row : List Char × Nat) : List (List Char × Nat) → List (List Char × Nat)
  | [] => [row]
  | r :: rows => if r.1 = row.1 then row :: rows else r :: putRow row rows

/-- `DB.make_rows`: the rows and where each starts, from the rows' keys in order (the text of each
    row's `id_field`, or of its number). -/
def tableRows (dbOffset rowSize rowOffset : Nat) (keys : List (List Char)) : List (List Char × Nat) :=
  (keys.zip ((List.range keys.length).map (rowStart dbOffset rowSize rowOffset))).foldl (fun rows r => putRow r rows) []

/-- `DB.write`: the writes sent. Rows with a part that is not written go one by one. -/
def tableWrites (data : List UInt8) (dbOffset rowSize rowOffset : Nat) (keys : List (List Char)) :
    List (Nat × List UInt8) :=
  if rowOffset = 0 then [(dbOffset, (data.drop dbOffset).take (keys.length * rowSize))]
  else (tableRows dbOffset rowSize rowOffset keys).map fun r => writeRange data r.2 rowSize rowOffset

/-! ## Proofs -/

theorem digitChar_facts : ∀ d < 10, isAsciiDigit (digitChar d) = true ∧ TagAddress.digitValue (digitChar d) = d ∧
    digitChar d ≠ ':' ∧ digitChar d ≠ '.' ∧ TagAddress.isSpace (digitChar d) = false := by decide

theorem digits_small (n : Nat) (h : n < 100) : (digits n).length ≤ 2 ∧ digits n ≠ [] ∧
    ¬ ((digits n).length = 2 ∧ (digits n).head? = some '0') := by
  rw [digits]
  split
  · simp
  · rw [digits, ite_eq_left (by omega)]
    refine ⟨by simp, by simp, ?_⟩
    have key : ∀ d < 10, d ≠ 0 → digitChar d ≠ '0' := by decide
    intro e
    exact key (n / 10) (by omega) (by omega) (by simpa using e.2)

theorem smallNumber_digits {n most : Nat} (h : n ≤ most) (hn : n < 100) : smallNumber 2 most (digits n) = some n := by
  unfold smallNumber
  rw [TagAddress.digitsValue_digits]
  exact ite_eq_left ⟨(digits_small n hn).2.1, (digits_small n hn).1,
    List.all_eq_true.mpr (TagAddress.digits_digit n), h⟩

/-- **Every TIME's text reads back as the TIME**: `set_time` takes what `get_time` gives. -/
theorem parseTime_timeText (ms : Int) (h : ms.natAbs < 100 * 86400000) : parseTime (timeText ms) = some ms := by
  have colon : ∀ n, ':' ∉ digits n := fun n => TagAddress.not_mem_digits n _ (by decide)
  have dot : ∀ n, '.' ∉ digits n := fun n => TagAddress.not_mem_digits n _ (by decide)
  have dc : ∀ k, ':' ≠ digitChar (k % 10) := fun k => (digitChar_facts _ (Nat.mod_lt _ (by decide))).2.2.1.symm
  have dd : ∀ k, '.' ≠ digitChar (k % 10) := fun k => (digitChar_facts _ (Nat.mod_lt _ (by decide))).2.2.2.1.symm
  have da : ∀ k, isAsciiDigit (digitChar (k % 10)) = true := fun k => (digitChar_facts _ (Nat.mod_lt _ (by decide))).1
  have dv : ∀ k, TagAddress.digitValue (digitChar (k % 10)) = k % 10 := fun k =>
    (digitChar_facts _ (Nat.mod_lt _ (by decide))).2.1
  have body : ∀ negative : Bool, parseTime (if negative then '-' :: timeText ms.natAbs else timeText ms.natAbs) =
      some (if negative then -(ms.natAbs : Int) else ms.natAbs) := by
    generalize ms.natAbs = n at h
    have hpos : ¬ ((n : Int) < 0) := by omega
    have strip : ∀ rest : List Char, (match digits (n / 86400000) ++ rest with
        | '-' :: rest => (true, rest)
        | _ => (false, digits (n / 86400000) ++ rest)) = (false, digits (n / 86400000) ++ rest) := by
      intro rest
      obtain ⟨c, tail, hc, hd⟩ := Logo.digits_head (n / 86400000)
      rw [hc, List.cons_append]
      split
      · rename_i e
        cases e
        exact absurd hd (by decide)
      · rfl
    intro negative
    have last : ':' ∉ digits (n / 1000 % 60) ++
        '.' :: [digitChar (n / 100 % 10), digitChar (n / 10 % 10), digitChar (n % 10)] := by
      simp [colon, dc]
    have frac : fraction 3 [digitChar (n / 100 % 10), digitChar (n / 10 % 10), digitChar (n % 10)] = some (n % 1000) := by
      simp [fraction, da, digitsValue, dv]
      omega
    have h1 := smallNumber_digits (n := n / 86400000) (most := 99) (by omega) (by omega)
    have h2 := smallNumber_digits (n := n / 3600000 % 24) (most := 23) (by omega) (by omega)
    have h3 := smallNumber_digits (n := n / 60000 % 60) (most := 59) (by omega) (by omega)
    have h4 := smallNumber_digits (n := n / 1000 % 60) (most := 59) (by omega) (by omega)
    have z2 := (digits_small (n / 3600000 % 24) (by omega)).2.2
    have z3 := (digits_small (n / 60000 % 60) (by omega)).2.2
    have z4 := (digits_small (n / 1000 % 60) (by omega)).2.2
    have total : (((n / 86400000 * 24 + n / 3600000 % 24) * 60 + n / 60000 % 60) * 60 + n / 1000 % 60) * 1000 + n % 1000 =
        n := by omega
    have noDot : '.' ∉ [digitChar (n / 100 % 10), digitChar (n / 10 % 10), digitChar (n % 10)] := by simp [dd]
    cases negative <;>
      simp only [timeText, Int.natAbs_natCast, hpos, ite_false, ite_true, Bool.false_eq_true, List.nil_append, parseTime,
        strip, TagAddress.splitOn_append _ _ _ (colon _), TagAddress.splitOn_of_not_mem _ _ last,
        TagAddress.splitOn_append _ _ _ (dot _), TagAddress.splitOn_of_not_mem _ _ noDot, z2, z3, z4, or_self,
        h1, h2, h3, h4, frac, Option.bind_eq_bind, Option.bind_some, Option.pure_def, total]
  by_cases hneg : ms < 0
  · have := body true
    simp only [ite_true] at this
    have e : timeText ms = '-' :: timeText ms.natAbs := by
      have hpos : ¬ ((ms.natAbs : Int) < 0) := by omega
      simp only [timeText, Int.natAbs_natCast, hneg, hpos, ite_true, ite_false, List.nil_append, List.cons_append]
    rw [e, this]
    congr 1; omega
  · have := body false
    simp only [Bool.false_eq_true, ite_false] at this
    rw [show ((ms.natAbs : Int)) = ms by omega] at this
    exact this

/-- **A duration's text reads back as the duration**, to the microsecond. -/
theorem parseS5Time_spanText (us : Nat) : parseS5Time (spanText us) = some us := by
  have facts : ∀ k, isAsciiDigit (digitChar (k % 10)) = true ∧ TagAddress.digitValue (digitChar (k % 10)) = k % 10 ∧
      digitChar (k % 10) ≠ ':' ∧ digitChar (k % 10) ≠ '.' ∧ TagAddress.isSpace (digitChar (k % 10)) = false :=
    fun k => digitChar_facts _ (Nat.mod_lt _ (by decide))
  have two : ∀ a b, a % 6 * 10 + b % 10 ≤ 59 →
      (if [digitChar (a % 6 % 10), digitChar (b % 10)].length = 2 then
        smallNumber 2 59 [digitChar (a % 6 % 10), digitChar (b % 10)] else none) = some (a % 6 * 10 + b % 10) := by
    intro a b hab
    have hv : digitsValue [digitChar (a % 6 % 10), digitChar (b % 10)] = a % 6 * 10 + b % 10 := by
      simp [digitsValue, facts]
      omega
    simp only [List.length_cons, List.length_nil, ite_true, smallNumber, hv]
    exact ite_eq_left ⟨by simp, by simp, by simp [facts], hab⟩
  have hall : ∀ c ∈ spanText us, TagAddress.isSpace c = false := by
    intro c hc
    have hd : ∀ n, ∀ c ∈ digits n, TagAddress.isSpace c = false := fun n c h => by
      obtain ⟨d, hd, rfl⟩ := TagAddress.digits_char n c h
      exact (digitChar_facts d hd).2.2.2.2
    unfold spanText at hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with h | h | h | h | h | h | h | h
    · exact hd _ _ h
    · subst h; decide
    · subst h; exact (facts _).2.2.2.2
    · subst h; exact (facts _).2.2.2.2
    · subst h; decide
    · subst h; exact (facts _).2.2.2.2
    · subst h; exact (facts _).2.2.2.2
    · split at h
      · cases h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h | h
        · subst h; decide
        all_goals subst h; exact (facts _).2.2.2.2
  have hstrip : strip (spanText us) = spanText us :=
    TagAddress.strip_of_ends _ (fun c h => hall c (List.mem_of_mem_head? h))
      (fun c h => hall c (List.mem_reverse.mp (List.mem_of_mem_head? h)))
  have hh : ':' ∉ digits (us / 3600000000) := TagAddress.not_mem_digits _ _ (by decide)
  have hm : ':' ∉ [digitChar (us / 600000000 % 6 % 10), digitChar (us / 60000000 % 10)] := by
    simp [(facts _).2.2.1.symm]
  have hours : digits (us / 3600000000) ≠ [] ∧ (digits (us / 3600000000)).all isAsciiDigit :=
    ⟨TagAddress.digits_ne_nil _, List.all_eq_true.mpr (TagAddress.digits_digit _)⟩
  have h1 := two (us / 600000000) (us / 60000000) (by omega)
  have h2 := two (us / 10000000) (us / 1000000) (by omega)
  have nd : '.' ∉ [digitChar (us / 10000000 % 6 % 10), digitChar (us / 1000000 % 10)] := by
    simp [(facts _).2.2.2.1.symm]
  unfold parseS5Time
  rw [hstrip]
  unfold spanText
  dsimp only
  rw [TagAddress.splitOn_append _ _ _ hh]
  rw [show ∀ rest, digitChar (us / 600000000 % 6 % 10) :: digitChar (us / 60000000 % 10) :: ':' :: rest =
    [digitChar (us / 600000000 % 6 % 10), digitChar (us / 60000000 % 10)] ++ ':' :: rest from fun _ => rfl,
    TagAddress.splitOn_append _ _ _ hm]
  by_cases hz : us % 1000000 = 0
  · rw [ite_eq_left hz]
    have hs : ':' ∉ [digitChar (us / 10000000 % 6 % 10), digitChar (us / 1000000 % 10)] := by
      simp [(facts _).2.2.1.symm]
    rw [TagAddress.splitOn_of_not_mem _ _ hs]
    dsimp only
    rw [TagAddress.splitOn_of_not_mem _ _ nd]
    simp only [hours, h1, h2, ne_eq, not_false_eq_true, and_self, ite_true, TagAddress.digitsValue_digits, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some]
    congr 1; omega
  · rw [ite_eq_right hz]
    have hs : ':' ∉ digitChar (us / 10000000 % 6 % 10) :: digitChar (us / 1000000 % 10) :: '.' ::
        [digitChar (us / 100000 % 10), digitChar (us / 10000 % 10), digitChar (us / 1000 % 10), digitChar (us / 100 % 10),
          digitChar (us / 10 % 10), digitChar (us % 10)] := by
      simp [(facts _).2.2.1.symm]
    have nf : '.' ∉ [digitChar (us / 100000 % 10), digitChar (us / 10000 % 10), digitChar (us / 1000 % 10),
        digitChar (us / 100 % 10), digitChar (us / 10 % 10), digitChar (us % 10)] := by
      simp [(facts _).2.2.2.1.symm]
    have frac : fraction 6 [digitChar (us / 100000 % 10), digitChar (us / 10000 % 10), digitChar (us / 1000 % 10),
        digitChar (us / 100 % 10), digitChar (us / 10 % 10), digitChar (us % 10)] = some (us % 1000000) := by
      simp [fraction, facts, digitsValue]
      omega
    rw [TagAddress.splitOn_of_not_mem _ _ hs]
    dsimp only
    rw [show ∀ rest, digitChar (us / 10000000 % 6 % 10) :: digitChar (us / 1000000 % 10) :: '.' :: rest =
      [digitChar (us / 10000000 % 6 % 10), digitChar (us / 1000000 % 10)] ++ '.' :: rest from fun _ => rfl,
      TagAddress.splitOn_append _ _ _ nd, TagAddress.splitOn_of_not_mem _ _ nf]
    simp only [hours, h1, h2, frac, ne_eq, not_false_eq_true, and_self, ite_true, TagAddress.digitsValue_digits,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    congr 1; omega

/-- The leap days before a year and before the next one. -/
theorem leapDays_succ (k : Nat) :
    365 * (k + 1) + (k + 1) / 4 - (k + 1) / 100 + (k + 1) / 400 =
      365 * k + k / 4 - k / 100 + k / 400 + 365 + (if isLeap (k + 1) then 1 else 0) := by
  have d4 : (k + 1) / 4 = k / 4 + if (k + 1) % 4 = 0 then 1 else 0 := by split <;> omega
  have d100 : (k + 1) / 100 = k / 100 + if (k + 1) % 100 = 0 then 1 else 0 := by split <;> omega
  have d400 : (k + 1) / 400 = k / 400 + if (k + 1) % 400 = 0 then 1 else 0 := by split <;> omega
  have le : k / 100 ≤ k / 4 := by omega
  have i100 : (k + 1) % 100 = 0 → (k + 1) % 4 = 0 := by omega
  have i400 : (k + 1) % 400 = 0 → (k + 1) % 100 = 0 := by omega
  rw [d4, d100, d400]
  by_cases h4 : (k + 1) % 4 = 0 <;> by_cases h100 : (k + 1) % 100 = 0 <;> by_cases h400 : (k + 1) % 400 = 0 <;>
    simp [isLeap, h4, h100, h400] <;> first
      | exact absurd (i100 h100) h4
      | exact absurd (i400 h400) h100
      | (generalize k / 4 = a at *; generalize k / 100 = b at *; generalize k / 400 = c at *; clear d4 d100 d400; omega)

/-- Days follow each other: the day after a date of the calendar has the next number. -/
theorem ordinal_next (d : WholeBlock.Date) (hv : d.Valid) (hy : 1 ≤ d.year) :
    ordinal d.next.year d.next.month d.next.day = ordinal d.year d.month d.day + 1 := by
  obtain ⟨y, m, day⟩ := d
  obtain ⟨h1, h2, h3, h4⟩ := hv
  simp only at h1 h2 h3 h4 hy
  unfold WholeBlock.Date.next
  simp only
  split
  · simp only [ordinal]
    omega
  · rename_i hday
    have hend : day = daysInMonth y m := by omega
    subst hend
    split
    · rename_i hm
      have hc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
      simp only [ordinal]
      generalize 365 * (y - 1) + (y - 1) / 4 - (y - 1) / 100 + (y - 1) / 400 = years
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases hl : isLeap y <;> simp [daysInMonth, hl]
    · rename_i hm
      have hm12 : m = 12 := by omega
      subst hm12
      obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
      have h := leapDays_succ k
      simp only [ordinal, Nat.add_sub_cancel, h]
      cases hl : isLeap (k + 1) <;> simp [daysInMonth]

/-- **Nothing but the value's own bytes changes.** -/
theorem splice_spec {data bytes after : List UInt8} {start : Nat} (h : splice data start bytes = some after) :
    after.length = data.length ∧ (after.drop start).take bytes.length = bytes ∧ after.take start = data.take start ∧
      after.drop (start + bytes.length) = data.drop (start + bytes.length) := by
  unfold splice at h
  split at h
  · rename_i hfit
    cases h
    have hl : (data.take start).length = start := by rw [List.length_take]; omega
    unfold replaceAt
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_take, List.length_drop]; omega
    · rw [List.append_assoc, List.drop_left' hl, List.take_left' rfl]
    · rw [List.append_assoc, List.take_left' hl]
    · rw [List.drop_left' (by rw [List.length_append, hl])]
  · cases h

theorem valueBytes_fixed {type : List Char} {value : Value} {bytes : List UInt8}
    (h : valueBytes.fixed type value = some bytes) :
    ∃ name scalar codec, scalarOf type value = some (name, scalar) ∧ codecs.lookup name = some codec ∧
      codec.encode scalar = some bytes := by
  unfold valueBytes.fixed at h
  cases hs : scalarOf type value with
  | none => simp [hs] at h
  | some p =>
    obtain ⟨name, scalar⟩ := p
    cases hc : codecs.lookup name with
    | none => simp [hs, hc] at h
    | some codec => exact ⟨name, scalar, codec, rfl, hc, by simpa [hs, hc] using h⟩

/-- **A number, date, time or character that is written reads back as itself**: as the element
    `scalarOf` gives, from exactly the bytes its type has. -/
theorem setValue_fixed {data after : List UInt8} {dbOffset layoutOffset : Nat} {index type : List Char} {value : Value}
    (hb : type.map upper ≠ boolType) (hf : valueBytes (type.map upper) value = valueBytes.fixed (type.map upper) value)
    (h : setValue data dbOffset layoutOffset index type value = some after) :
    ∃ start name scalar codec, place dbOffset layoutOffset ((splitOn '.' index).headD []) = some start ∧
      scalarOf (type.map upper) value = some (name, scalar) ∧ codecs.lookup name = some codec ∧
      codec.decode ((after.drop start).take codec.width) = some scalar := by
  unfold setValue at h
  simp only [hb, ite_false] at h
  cases hp : place dbOffset layoutOffset ((splitOn '.' index).headD []) with
  | none => simp only [hp, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
  | some start =>
    cases hv : valueBytes (type.map upper) value with
    | none => simp only [hp, hv, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
    | some bytes =>
      have hs : splice data start bytes = some after := by
        simpa only [hp, hv, Option.bind_eq_bind, Option.bind_some] using h
      obtain ⟨name, scalar, codec, h1, h2, h3⟩ := valueBytes_fixed (hf ▸ hv)
      refine ⟨start, name, scalar, codec, rfl, h1, h2, ?_⟩
      rw [← codec.encode_length _ _ h3, (splice_spec hs).2.1]
      exact codec.decode_encode _ _ h3

/-- A STRING reads back as the text written. -/
theorem valueBytes_string {n : Nat} {type : List Char} {points : List Nat} {bytes : List UInt8}
    (hf : fstringType.isPrefixOf type = false) (hs : stringType.isPrefixOf type = true) (hn : firstNumber type = some n)
    (h : valueBytes type (.text points) = some bytes) :
    TagValue.decodeStr n bytes = some (.chars (points.map UInt8.ofNat)) := by
  simp only [valueBytes, hf, Bool.false_eq_true, ite_false, hs, ite_true, hn, Option.bind_eq_bind, Option.bind_some] at h
  split at h
  · exact TagValue.decodeStr_encodeStr n _ _ h
  · cases h

theorem ordinal_dayDate (days : Nat) :
    ordinal (WholeBlock.dayDate days).year (WholeBlock.dayDate days).month (WholeBlock.dayDate days).day =
      ordinal 1984 1 1 + days ∧ 1984 ≤ (WholeBlock.dayDate days).year := by
  induction days with
  | zero => exact ⟨rfl, Nat.le_refl _⟩
  | succ n ih =>
    have hnext : WholeBlock.dayDate (n + 1) = (WholeBlock.dayDate n).next := rfl
    rw [hnext, ordinal_next _ (WholeBlock.dayDate_valid n) (by omega), ih.1]
    refine ⟨rfl, Nat.le_trans ih.2 ?_⟩
    unfold WholeBlock.Date.next
    repeat' split
    all_goals simp

/-- A BOOL changes its own bit, and no other bit of its byte or byte of the DB. -/
theorem writeBool_spec {data after : List UInt8} {start bit : Nat} {b : Bool}
    (h : writeBool data start bit b = some after) :
    ∃ before now : UInt8, data[start]? = some before ∧ after[start]? = some now ∧
      now.toNat / 2 ^ bit % 2 = (if b then 1 else 0) ∧
      (∀ j < 8, j ≠ bit → now.toNat / 2 ^ j % 2 = before.toNat / 2 ^ j % 2) ∧
      after.length = data.length ∧ after.take start = data.take start ∧ after.drop (start + 1) = data.drop (start + 1) := by
  unfold writeBool at h
  split at h
  · rename_i current hcur
    split at h
    · rename_i hbit
      cases h
      have hlt : start < data.length := (List.getElem?_eq_some_iff.mp hcur).1
      obtain ⟨h1, h2, h3, h4⟩ := splice_spec (data := data) (start := start) (bytes := [Server.setBit current bit b])
        (ite_eq_left (by rw [List.length_singleton]; omega))
      have hnow : (Server.setBit current bit b).toNat = Logo.setBit current.toNat bit b :=
        Logo.toNat_ofNat_lt _ (Logo.setBit_lt _ _ _ current.toNat_lt (by omega))
      refine ⟨current, Server.setBit current bit b, hcur, ?_, ?_, ?_, h1, h3, h4⟩
      · have := congrArg (·[0]?) h2
        simpa [List.getElem?_take, List.getElem?_drop] using this
      · rw [hnow]; exact Logo.setBit_bit _ _ _ current.toNat_lt (by omega)
      · intro j hj hne
        rw [hnow]; exact Logo.setBit_other _ _ _ _ current.toNat_lt (by omega) hj hne
    · cases h
  · cases h

/-- **`Row.set_value` keeps the DB's size and changes one stretch of it**: every byte before and
    after stays. -/
theorem setValue_outside {data after : List UInt8} {dbOffset layoutOffset : Nat} {index type : List Char} {value : Value}
    (h : setValue data dbOffset layoutOffset index type value = some after) :
    ∃ start size, after.length = data.length ∧ after.take start = data.take start ∧
      after.drop (start + size) = data.drop (start + size) ∧
      place dbOffset layoutOffset ((splitOn '.' index).headD []) = some start := by
  unfold setValue at h
  dsimp only at h
  split at h
  · split at h
    · rename_i b byte bit hparts
      split at h
      · cases h
      · rw [hparts]
        cases hp : place dbOffset layoutOffset byte with
        | none => simp only [hp, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
        | some start =>
          simp only [hp, Option.bind_eq_bind, Option.bind_some] at h
          obtain ⟨_, _, _, _, _, _, h1, h2, h3⟩ := writeBool_spec h
          exact ⟨start, 1, h1, h2, h3, hp⟩
    · cases h
  · cases hp : place dbOffset layoutOffset ((splitOn '.' index).headD []) with
    | none => simp only [hp, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some start =>
      cases hv : valueBytes (type.map upper) value with
      | none => simp only [hp, hv, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
      | some bytes =>
        simp only [hp, hv, Option.bind_eq_bind, Option.bind_some] at h
        obtain ⟨h1, _, h2, h3⟩ := splice_spec h
        exact ⟨start, bytes.length, h1, h2, h3, rfl⟩

/-- What a row writes to the PLC lies within the row, and is what the DB's bytes hold there. -/
theorem writeRange_within (data : List UInt8) (dbOffset rowSize rowOffset : Nat) :
    let (start, bytes) := writeRange data dbOffset rowSize rowOffset
    dbOffset + rowOffset ≤ start ∧ (bytes = [] ∨ start + bytes.length ≤ dbOffset + rowSize) ∧
      bytes = (data.drop start).take bytes.length := by
  simp only [writeRange]
  refine ⟨Nat.le_refl _, ?_, ?_⟩
  · by_cases h : ((data.drop dbOffset).take rowSize).drop rowOffset = []
    · exact .inl h
    · right
      have h1 : 0 < (((data.drop dbOffset).take rowSize).drop rowOffset).length := List.length_pos_iff.mpr h
      simp only [List.length_drop, List.length_take] at h1 ⊢
      omega
  · rw [List.drop_take, List.drop_drop]
    simp

/-- Rows do not overlap: a row ends before the next one starts. -/
theorem rowStart_apart (dbOffset rowSize rowOffset : Nat) {i j : Nat} (h : i < j) :
    rowStart dbOffset rowSize rowOffset i + rowSize ≤ rowStart dbOffset rowSize rowOffset j := by
  have := Nat.mul_le_mul_right (rowSize + rowOffset) h
  rw [Nat.succ_mul] at this
  unfold rowStart
  omega

theorem putRow_new (row : List Char × Nat) : ∀ rows : List (List Char × Nat), row.1 ∉ rows.map (·.1) →
    putRow row rows = rows ++ [row]
  | [], _ => rfl
  | r :: rows, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [putRow, ite_eq_right (fun e => h.1 e.symm), putRow_new row rows h.2, List.cons_append]

/-- **Rows with different keys are all kept, in order, each at its own place**, so `DB.write`
    sends every one. (Of rows with the same key only the last is kept, and written.) -/
theorem tableRows_distinct (dbOffset rowSize rowOffset : Nat) (keys : List (List Char)) (h : keys.Nodup) :
    tableRows dbOffset rowSize rowOffset keys =
      keys.zip ((List.range keys.length).map (rowStart dbOffset rowSize rowOffset)) := by
  suffices ∀ (rest rows : List (List Char × Nat)), ((rows ++ rest).map (·.1)).Nodup →
      rest.foldl (fun rows r => putRow r rows) rows = rows ++ rest by
    refine this _ [] ?_
    rw [List.nil_append, List.map_fst_zip (by simp)]
    exact h
  intro rest
  induction rest with
  | nil => intro rows _; simp
  | cons r rest ih =>
    intro rows hn
    have hnew : r.1 ∉ rows.map (·.1) := by
      intro hm
      rw [List.map_append, List.nodup_append] at hn
      exact hn.2.2 _ hm _ (by simp) rfl
    rw [List.foldl_cons, putRow_new r rows hnew, ih _ (by simpa using hn)]
    simp

end LeanS7.RowWrite
