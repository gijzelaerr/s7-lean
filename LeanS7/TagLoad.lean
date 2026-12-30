import LeanS7.DataTypes

/-!
# Tag lists

The loaders of `snap7/tags.py`, which make a dict of tags by name from a CSV file (`load_csv`), a
JSON file (`load_json`), a list of browsed variables (`from_browse`) or a TIA Portal XML export
(`load_tia_xml`).

Python's own `csv`, `json` and `xml.etree` parse the files; what is modelled is python-snap7's code
on what they return: the rows' fields, the JSON values and the element tree. A CSV row has every
column python-snap7 asks for; a JSON number is a whole number. Only ASCII text is modelled where a
number is read or a type is put in upper case.
-/

namespace LeanS7.TagLoad

open LeanS7.TagAddress (strip upper boolType parseOffset digits)
open LeanS7.DataTypes (pyInt)

/-- A tag of a data block, as the loaders make it. -/
structure LoadedTag where
  name : List Char
  db : Int
  offset : Int
  datatype : List Char
  bit : Int := 0
  count : Int := 1
  /-- The LID of a symbolic tag; 0 for none. -/
  lid : Int := 0
  crc : Int := 0
  deriving DecidableEq, Repr

/-- `Tag.__post_init__`. -/
def checked (t : LoadedTag) : Option LoadedTag :=
  if t.datatype.map upper = boolType ∧ ¬ (0 ≤ t.bit ∧ t.bit ≤ 7) then none else some t

/-- `_make_tag`: the bit given apart is used unless it is 0. -/
def makeTag (name : List Char) (db : Int) (offset datatype : List Char) (bit : Int) : Option LoadedTag :=
  match parseOffset (strip offset) with
  | .ok (byte, parsedBit) => checked { name, db, offset := byte, datatype, bit := if bit = 0 then parsedBit else bit }
  | .error _ => none

/-! ## The dict of tags -/

/-- `tags[name] = tag`: a new name goes last, a known one keeps its place. -/
def put (t : LoadedTag) : List LoadedTag → List LoadedTag
  | [] => [t]
  | x :: xs => if x.name = t.name then t :: xs else x :: put t xs

def collect (tags : List LoadedTag) : List LoadedTag := tags.foldl (fun acc t => put t acc) []

def named (name : List Char) (tags : List LoadedTag) : Option LoadedTag := tags.find? (·.name = name)

theorem named_put (name : List Char) (t : LoadedTag) : ∀ acc : List LoadedTag,
    named name (put t acc) = if t.name = name then some t else named name acc
  | [] => by by_cases h : t.name = name <;> simp [put, named, h]
  | x :: xs => by
    have ih := named_put name t xs
    unfold named at ih ⊢
    unfold put
    by_cases hx : x.name = t.name
    · by_cases h : t.name = name
      · simp [hx, h]
      · simp [hx, h]
    · by_cases h : t.name = name
      · have : x.name ≠ name := fun e => hx (e.trans h.symm)
        simp [this, ih, h]
      · by_cases hxn : x.name = name
        · subst hxn
          simp [hx, h]
        · simp [hx, hxn, ih, h]

theorem named_foldl (name : List Char) : ∀ (tags acc : List LoadedTag),
    named name (tags.foldl (fun acc t => put t acc) acc) = (named name tags.reverse).or (named name acc)
  | [], acc => by simp [named]
  | t :: ts, acc => by
    rw [List.foldl_cons, named_foldl name ts, named_put]
    simp only [named, List.reverse_cons, List.find?_append]
    by_cases h : t.name = name <;> cases ts.reverse.find? (·.name = name) <;> simp [h]

/-- **A name gives the last tag of that name.** -/
theorem named_collect (name : List Char) (tags : List LoadedTag) :
    named name (collect tags) = named name tags.reverse := by
  rw [collect, named_foldl]
  simp [named]

theorem put_names (t : LoadedTag) : ∀ acc : List LoadedTag, (acc.map (·.name)).Nodup →
    ((put t acc).map (·.name)).Nodup ∧ ∀ n ∈ (put t acc).map (·.name), n = t.name ∨ n ∈ acc.map (·.name)
  | [], _ => by simp [put]
  | x :: xs, h => by
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨h1, h2⟩ := put_names t xs h.2
    unfold put
    split
    · rename_i hx
      refine ⟨by rw [List.map_cons, List.nodup_cons, ← hx]; exact h, ?_⟩
      intro n hn
      simp only [List.map_cons, List.mem_cons] at hn ⊢
      rcases hn with hn | hn
      · exact .inl hn
      · exact .inr (.inr hn)
    · rename_i hx
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, h1⟩
        rcases h2 _ hm with e | e
        · exact hx e
        · exact h.1 e
      · intro n hn
        simp only [List.map_cons, List.mem_cons] at hn ⊢
        rcases hn with hn | hn
        · exact .inr (.inl hn)
        · rcases h2 n hn with e | e
          · exact .inl e
          · exact .inr (.inr e)

/-- No name is listed twice. -/
theorem collect_nodup (tags : List LoadedTag) : ((collect tags).map (·.name)).Nodup := by
  suffices ∀ (ts acc : List LoadedTag), (acc.map (·.name)).Nodup →
      ((ts.foldl (fun acc t => put t acc) acc).map (·.name)).Nodup from this tags [] (by simp)
  intro ts
  induction ts with
  | nil => exact fun _ h => h
  | cons t ts ih => exact fun acc h => ih _ (put_names t acc h).1

theorem put_new (t : LoadedTag) : ∀ acc : List LoadedTag, t.name ∉ acc.map (·.name) → put t acc = acc ++ [t]
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [put, ite_eq_right (fun e => h.1 e.symm), put_new t xs h.2]
    rfl

/-- Tags with different names are all kept, in order. -/
theorem collect_distinct (tags : List LoadedTag) (h : (tags.map (·.name)).Nodup) : collect tags = tags := by
  suffices ∀ (ts acc : List LoadedTag), ((acc ++ ts).map (·.name)).Nodup →
      ts.foldl (fun acc t => put t acc) acc = acc ++ ts from this tags [] h
  intro ts
  induction ts with
  | nil => intro acc _; simp
  | cons t ts ih =>
    intro acc hn
    have hnew : t.name ∉ acc.map (·.name) := by
      intro hm
      rw [List.map_append, List.nodup_append] at hn
      exact hn.2.2 _ hm _ (by simp) rfl
    rw [List.foldl_cons, put_new t acc hnew, ih _ (by simpa using hn)]
    simp

/-! ## CSV and JSON -/

/-- A row of `csv.DictReader`: `tag`, `db`, `offset`, `type` and, if there is one, `bit`. -/
structure Row where
  tag : List Char
  db : List Char
  offset : List Char
  type : List Char
  bit : Option (List Char) := none
  deriving DecidableEq, Repr

def rowTag (r : Row) : Option LoadedTag := do
  let bitText := strip (r.bit.getD [])
  let bit ← if bitText = [] then some 0 else pyInt bitText
  makeTag (strip r.tag) (← pyInt r.db) r.offset r.type bit

/-- `load_csv`, on the rows; `none` where python-snap7 raises. -/
def loadCsv (rows : List Row) : Option (List LoadedTag) := (rows.mapM rowTag).map collect

/-- A JSON value python-snap7 reads a number or an offset from. -/
inductive Field where
  | num (n : Int)
  | text (s : List Char)
  deriving DecidableEq, Repr

/-- `int(value)`. -/
def Field.int : Field → Option Int
  | .num n => some n
  | .text s => pyInt s

/-- `str(value)`. -/
def Field.str : Field → List Char
  | .num n => if n < 0 then '-' :: digits n.natAbs else digits n.natAbs
  | .text s => s

/-- One entry of the JSON object. -/
structure Item where
  name : List Char
  db : Field
  offset : Field
  type : List Char
  bit : Option Field := none
  deriving DecidableEq, Repr

def itemTag (i : Item) : Option LoadedTag := do
  let bit ← (i.bit.getD (.num 0)).int
  makeTag i.name (← i.db.int) i.offset.str i.type bit

/-- `load_json`, on the object's entries. -/
def loadJson (items : List Item) : Option (List LoadedTag) := (items.mapM itemTag).map collect

/-! ## Browsed variables -/

/-- What `from_browse` reads of a variable; the defaults are its own. -/
structure Variable where
  name : List Char := []
  lid : Int := 0
  crc : Int := 0
  db : Int := 0
  offset : Int := 0
  datatype : List Char := ['B', 'Y', 'T', 'E']
  count : Int := 1
  deriving DecidableEq, Repr

/-- `from_browse`: variables without a name are left out. -/
def fromBrowse (variables : List Variable) : Option (List LoadedTag) :=
  ((variables.filter (·.name ≠ [])).mapM fun v =>
    checked { name := v.name, db := v.db, offset := v.offset, datatype := v.datatype, count := v.count
              lid := v.lid, crc := v.crc }).map collect

/-! ## TIA Portal XML -/

/-- An element of the parsed XML; its text is empty when it has none. -/
inductive Element where
  | mk (tag : List Char) (attributes : List (List Char × List Char)) (text : List Char) (children : List Element)

def Element.tag : Element → List Char
  | mk t _ _ _ => t

def Element.attributes : Element → List (List Char × List Char)
  | mk _ a _ _ => a

def Element.text : Element → List Char
  | mk _ _ x _ => x

def Element.children : Element → List Element
  | mk _ _ _ c => c

mutual
/-- `root.iter()`: the element and all under it, in document order. -/
def Element.iter : Element → List Element
  | mk t a x cs => mk t a x cs :: iterAll cs
def Element.iterAll : List Element → List Element
  | [] => []
  | c :: cs => Element.iter c ++ Element.iterAll cs
end

/-- `tag.rsplit("}", 1)[-1]`: the name without its namespace. -/
def localName (tag : List Char) : List Char := (tag.reverse.takeWhile (· ≠ '}')).reverse

/-- The data block number: the first `...Number` child of the last `...AttributeList` that has
    one with a number in it. -/
def dbNumber (elements : List Element) : Int := elements.foldl numberStep 0
where
  numberStep (number : Int) (e : Element) : Int :=
    if "AttributeList".toList.isSuffixOf e.tag then
      match e.children.find? (fun c => "Number".toList.isSuffixOf c.tag) with
      | some child => (if child.text = [] then some 0 else pyInt child.text).getD number
      | none => number
    else number

/-- `dt_map`. -/
def tiaTypes : List (List Char × List Char) :=
  [("Bool", "BOOL"), ("Byte", "BYTE"), ("Char", "CHAR"), ("Int", "INT"), ("Word", "WORD"), ("DInt", "DINT"),
   ("DWord", "DWORD"), ("Real", "REAL"), ("LReal", "LREAL"), ("SInt", "SINT"), ("USInt", "USINT"), ("UInt", "UINT"),
   ("UDInt", "UDINT"), ("String", "STRING"), ("WString", "WSTRING"), ("Date", "DATE"), ("Time", "TIME"),
   ("Time_Of_Day", "TOD"), ("Date_And_Time", "DT"), ("DTL", "DTL"), ("LWord", "LWORD"), ("LInt", "LINT"),
   ("ULInt", "ULINT"), ("LTime", "LTIME")].map fun (a, b) => (a.toList, b.toList)

/-- The type of a member: TIA Portal's names as python-snap7 writes them, others in upper case. -/
def tiaType (datatype : List Char) : List Char := (tiaTypes.lookup datatype).getD (datatype.map upper)

/-- What is made of an element: `none` when it is no member with a name and a type, `some none`
    where python-snap7 raises. -/
def memberTag (number : Int) (e : Element) : Option (Option LoadedTag) :=
  if localName e.tag ≠ "Member".toList then none else
  let name := (e.attributes.lookup "Name".toList).getD []
  let datatype := (e.attributes.lookup "Datatype".toList).getD []
  if name = [] ∨ datatype = [] then none
  else some (makeTag name number ((e.attributes.lookup "Offset".toList).getD ['0']) (tiaType datatype) 0)

/-- `load_tia_xml`, on the element tree. -/
def loadTia (root : Element) : Option (List LoadedTag) :=
  ((root.iter.filterMap (memberTag (dbNumber root.iter))).mapM id).map collect

/-! ## What a list of tags is loaded as -/

/-- An offset as text: `byte.bit` of a BOOL, the byte of another type. -/
def offsetText (byte bit : Nat) (datatype : List Char) : List Char :=
  if datatype = boolType then digits byte ++ '.' :: digits bit else digits byte

theorem strip_digits (n : Nat) : strip (digits n) = digits n := TagAddress.strip_of_ends _
  (fun c hc => (DataTypes.digit_facts c (TagAddress.digits_digit n c (List.mem_of_mem_head? hc))).2.1)
  (fun c hc => (DataTypes.digit_facts c
    (TagAddress.digits_digit n c (List.mem_reverse.mp (List.mem_of_mem_head? hc)))).2.1)

theorem strip_bitText (n b : Nat) : strip (digits n ++ '.' :: digits b) = digits n ++ '.' :: digits b := by
  apply TagAddress.strip_of_ends
  · intro c hc
    cases hd : digits n with
    | nil => exact absurd hd (TagAddress.digits_ne_nil n)
    | cons d ds =>
      rw [hd] at hc
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hc
      subst hc
      exact (DataTypes.digit_facts d (TagAddress.digits_digit n d (by rw [hd]; simp))).2.1
  · intro c hc
    have he : (digits n ++ '.' :: digits b).reverse = (digits b).reverse ++ '.' :: (digits n).reverse := by simp
    rw [he] at hc
    cases hd : (digits b).reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hd) (TagAddress.digits_ne_nil b)
    | cons d ds =>
      rw [hd] at hc
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hc
      subst hc
      refine (DataTypes.digit_facts d (TagAddress.digits_digit b d ?_)).2.1
      exact List.mem_reverse.mp (by rw [hd]; simp)

/-- A tag at `byte` and, when a BOOL, `bit` is made with that address. -/
theorem makeTag_offsetText (name datatype : List Char) (db : Int) (byte bit : Nat) (hb : bit ≤ 7)
    (h0 : datatype ≠ boolType → bit = 0) :
    makeTag name db (offsetText byte bit datatype) datatype 0 =
      some { name, db, offset := byte, datatype, bit := bit } := by
  unfold makeTag offsetText
  by_cases h : datatype = boolType
  · simp only [h, ite_true, strip_bitText, TagAddress.parseOffset_digits_bit, checked]
    exact ite_eq_right fun hc => hc.2 ⟨by omega, by omega⟩
  · simp only [h, ite_false, strip_digits, TagAddress.parseOffset_digits, checked, h0 h]
    exact ite_eq_right fun hc => hc.2 ⟨by decide, by decide⟩

/-- A tag as someone would list it. -/
structure Plain where
  name : List Char
  db : Nat
  byte : Nat
  bit : Nat := 0
  datatype : List Char

structure Plain.WellFormed (p : Plain) : Prop where
  name : strip p.name = p.name
  bit : p.bit ≤ 7
  noBit : p.datatype ≠ boolType → p.bit = 0

def Plain.loaded (p : Plain) : LoadedTag :=
  { name := p.name, db := p.db, offset := p.byte, datatype := p.datatype, bit := p.bit }

def Plain.row (p : Plain) : Row :=
  { tag := p.name, db := digits p.db, offset := offsetText p.byte p.bit p.datatype, type := p.datatype }

def Plain.item (p : Plain) : Item :=
  { name := p.name, db := .num p.db, offset := .text (offsetText p.byte p.bit p.datatype), type := p.datatype }

theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) : ∀ l : List α, (∀ x ∈ l, f x = some (g x)) →
    l.mapM f = some (l.map g)
  | [], _ => rfl
  | x :: xs, h => by simp [List.mapM_cons, h x (by simp), mapM_some f g xs fun y hy => h y (by simp [hy])]

theorem filterMap_some {α β : Type} (f : α → Option β) (g : α → β) : ∀ l : List α, (∀ x ∈ l, f x = some (g x)) →
    l.filterMap f = l.map g
  | [], _ => rfl
  | x :: xs, h => by
    simp [h x (by simp), filterMap_some f g xs fun y hy => h y (by simp [hy])]

theorem loaded_names (tags : List Plain) : (tags.map Plain.loaded).map (·.name) = tags.map (·.name) := by
  simp [Plain.loaded, Function.comp_def]

/-- **A CSV table of tags with different names loads as those tags**, each at its own data block,
    byte and bit. -/
theorem loadCsv_rows (tags : List Plain) (hw : ∀ p ∈ tags, p.WellFormed) (hn : (tags.map (·.name)).Nodup) :
    loadCsv (tags.map Plain.row) = some (tags.map Plain.loaded) := by
  have h : (tags.map Plain.row).mapM rowTag = some (tags.map Plain.loaded) := by
    rw [List.mapM_map]
    refine mapM_some _ _ _ fun p hp => ?_
    have hs : strip ([] : List Char) = [] := rfl
    simp [rowTag, Plain.row, hs, DataTypes.pyInt_digits, (hw p hp).name,
      makeTag_offsetText _ _ _ _ _ (hw p hp).bit (hw p hp).noBit, Plain.loaded]
  rw [loadCsv, h, Option.map_some, collect_distinct _ (by rw [loaded_names]; exact hn)]

/-- The same for a JSON object. -/
theorem loadJson_items (tags : List Plain) (hw : ∀ p ∈ tags, p.WellFormed) (hn : (tags.map (·.name)).Nodup) :
    loadJson (tags.map Plain.item) = some (tags.map Plain.loaded) := by
  have h : (tags.map Plain.item).mapM itemTag = some (tags.map Plain.loaded) := by
    rw [List.mapM_map]
    refine mapM_some _ _ _ fun p hp => ?_
    simp [itemTag, Plain.item, Field.int, Field.str,
      makeTag_offsetText _ _ _ _ _ (hw p hp).bit (hw p hp).noBit, Plain.loaded]
  rw [loadJson, h, Option.map_some, collect_distinct _ (by rw [loaded_names]; exact hn)]

/-- A member of a TIA Portal export with the type written as TIA Portal does. -/
def Plain.member (p : Plain) (tiaName : List Char) : Element :=
  .mk "Member".toList [("Name".toList, p.name), ("Datatype".toList, tiaName),
    ("Offset".toList, offsetText p.byte p.bit p.datatype)] [] []

/-- An export: the attribute list with the number, then the members. -/
def tiaDocument (number : Nat) (members : List Element) : Element :=
  .mk "SW.Blocks.GlobalDB".toList [] []
    [.mk "AttributeList".toList [] [] [.mk "Number".toList [] (digits number) []],
     .mk "Section".toList [] [] members]

theorem iterAll_leaves : ∀ es : List Element, (∀ e ∈ es, e.children = []) → Element.iterAll es = es
  | [], _ => rfl
  | .mk t a x cs :: es, h => by
    have hc : cs = [] := h _ (List.mem_cons_self ..)
    subst hc
    simp [Element.iterAll, Element.iter, iterAll_leaves es fun e he => h e (by simp [he])]

theorem dbNumber_members (n : Int) (members : List Element) (h : ∀ e ∈ members, e.tag = "Member".toList) :
    members.foldl dbNumber.numberStep n = n := by
  induction members with
  | nil => rfl
  | cons e es ih =>
    have he : "AttributeList".toList.isSuffixOf e.tag = false := by rw [h e (by simp)]; decide
    rw [List.foldl_cons, dbNumber.numberStep, he]
    exact ih fun x hx => h x (by simp [hx])

/-- **The members of an export load as tags of its data block**, each at its own byte and bit and
    with its type's python-snap7 name. -/
theorem loadTia_document (number : Nat) (tags : List (Plain × List Char))
    (hw : ∀ p ∈ tags, p.1.WellFormed ∧ p.1.name ≠ [] ∧ p.2 ≠ [] ∧ tiaType p.2 = p.1.datatype ∧ p.1.db = number)
    (hn : (tags.map (·.1.name)).Nodup) :
    loadTia (tiaDocument number (tags.map fun p => p.1.member p.2)) = some (tags.map (·.1.loaded)) := by
  have hleaf : ∀ e ∈ tags.map (fun p => p.1.member p.2), e.children = [] ∧ e.tag = "Member".toList := by
    intro e he
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
    exact ⟨rfl, rfl⟩
  have hiter : (tiaDocument number (tags.map fun p => p.1.member p.2)).iter =
      [tiaDocument number (tags.map fun p => p.1.member p.2),
       .mk "AttributeList".toList [] [] [.mk "Number".toList [] (digits number) []],
       .mk "Number".toList [] (digits number) [],
       .mk "Section".toList [] [] (tags.map fun p => p.1.member p.2)] ++ tags.map fun p => p.1.member p.2 := by
    simp only [tiaDocument, Element.iter, Element.iterAll, iterAll_leaves _ fun e he => (hleaf e he).1]
    simp
  have hnum : dbNumber (tiaDocument number (tags.map fun p => p.1.member p.2)).iter = number := by
    rw [hiter, dbNumber, List.foldl_append]
    refine Eq.trans (congrArg (fun n => List.foldl dbNumber.numberStep n _) ?_)
      (dbNumber_members number _ fun e he => (hleaf e he).2)
    have t1 : "AttributeList".toList.isSuffixOf "SW.Blocks.GlobalDB".toList = false := by decide
    have t2 : "AttributeList".toList.isSuffixOf "AttributeList".toList = true := by decide
    have t3 : "AttributeList".toList.isSuffixOf "Number".toList = false := by decide
    have t4 : "AttributeList".toList.isSuffixOf "Section".toList = false := by decide
    have t5 : "Number".toList.isSuffixOf "Number".toList = true := by decide
    simp only [List.foldl_cons, List.foldl_nil, dbNumber.numberStep, Element.tag, tiaDocument, t1, t2, t3, t4, Element.children,
      List.find?_cons, t5, Element.text, TagAddress.digits_ne_nil, DataTypes.pyInt_digits]
    simp
  have hmem : (tiaDocument number (tags.map fun p => p.1.member p.2)).iter.filterMap (memberTag number) =
      tags.map fun p => some p.1.loaded := by
    rw [hiter, List.filterMap_append]
    have m1 : localName "SW.Blocks.GlobalDB".toList ≠ "Member".toList := by decide
    have m2 : localName "AttributeList".toList ≠ "Member".toList := by decide
    have m3 : localName "Number".toList ≠ "Member".toList := by decide
    have m4 : localName "Section".toList ≠ "Member".toList := by decide
    have hhead : List.filterMap (memberTag number)
        [tiaDocument number (tags.map fun p => p.1.member p.2),
         .mk "AttributeList".toList [] [] [.mk "Number".toList [] (digits number) []],
         .mk "Number".toList [] (digits number) [],
         .mk "Section".toList [] [] (tags.map fun p => p.1.member p.2)] = [] := by
      simp only [List.filterMap_cons, List.filterMap_nil, memberTag, tiaDocument, Element.tag, m1, m2, m3, m4,
        ne_eq, not_false_eq_true, ite_true]
    rw [hhead, List.nil_append, List.filterMap_map]
    refine filterMap_some _ _ _ fun p hp => ?_
    obtain ⟨w, h1, h2, h3, h4⟩ := hw p hp
    have l1 : localName "Member".toList = "Member".toList := by decide
    have a1 : ([("Name".toList, p.1.name), ("Datatype".toList, p.2),
        ("Offset".toList, offsetText p.1.byte p.1.bit p.1.datatype)] : List (List Char × List Char)).lookup
          "Name".toList = some p.1.name := by simp [List.lookup]
    have a2 : ([("Name".toList, p.1.name), ("Datatype".toList, p.2),
        ("Offset".toList, offsetText p.1.byte p.1.bit p.1.datatype)] : List (List Char × List Char)).lookup
          "Datatype".toList = some p.2 := by
      rw [List.lookup, show ("Datatype".toList == "Name".toList) = false by decide]; simp [List.lookup]
    have a3 : ([("Name".toList, p.1.name), ("Datatype".toList, p.2),
        ("Offset".toList, offsetText p.1.byte p.1.bit p.1.datatype)] : List (List Char × List Char)).lookup
          "Offset".toList = some (offsetText p.1.byte p.1.bit p.1.datatype) := by
      rw [List.lookup, show ("Offset".toList == "Name".toList) = false by decide]
      simp only
      rw [List.lookup, show ("Offset".toList == "Datatype".toList) = false by decide]; simp [List.lookup]
    simp only [Function.comp_apply, memberTag, Plain.member, Element.tag, Element.attributes, l1, a1, a2, a3,
      Option.getD_some, h1, h2, h3, ne_eq, not_true_eq_false, or_self, ite_false]
    rw [makeTag_offsetText _ _ _ _ _ w.bit w.noBit, Plain.loaded, h4]
  have hall : (tags.map fun p => some p.1.loaded).mapM id = some (tags.map (·.1.loaded)) := by
    rw [List.mapM_map]
    exact mapM_some _ _ _ fun p _ => rfl
  rw [loadTia, hnum, hmem, hall, Option.map_some, collect_distinct]
  simpa [Plain.loaded, Function.comp_def] using hn

end LeanS7.TagLoad
