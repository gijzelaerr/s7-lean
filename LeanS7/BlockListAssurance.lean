import LeanS7.AdvancedDecoderAssurance

/-! # Block lists

`decodeBlockEntries_iff`: the decoder accepts exactly the encodings of entry lists, and gives
back the entries of the one it got. -/

namespace LeanS7.S7

/-- One entry's four bytes. -/
def encodeBlockEntry (entry : BlockEntry) : ByteArray :=
  uint16BE entry.number ++ bytes #[entry.flags] ++ bytes #[entry.language]

/-- The four-byte entries one after another, as a block-list reply holds them. -/
def encodeBlockEntries : List BlockEntry → ByteArray
  | [] => ByteArray.empty
  | entry :: rest => encodeBlockEntry entry ++ encodeBlockEntries rest

theorem encodeBlockEntry_size (entry : BlockEntry) : (encodeBlockEntry entry).size = 4 := by
  simp [encodeBlockEntry, uint16BE_size, bytes_size]

theorem encodeBlockEntries_size (entries : List BlockEntry) :
    (encodeBlockEntries entries).size = 4 * entries.length := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    simp only [encodeBlockEntries, ByteArray.size_append, encodeBlockEntry_size, ih, List.length_cons]
    omega

/-- Reading entries from the middle of a payload. -/
theorem decodeBlockEntriesFrom_encode (entries : List BlockEntry) (pre suffix : ByteArray) :
    decodeBlockEntriesFrom entries.length
        { data := pre ++ (encodeBlockEntries entries ++ suffix), offset := pre.size } =
      .ok (entries, { data := pre ++ (encodeBlockEntries entries ++ suffix),
                      offset := pre.size + 4 * entries.length }) := by
  induction entries generalizing pre with
  | nil => rfl
  | cons entry rest ih =>
    have h1 := Cursor.readUInt16BE_append_uint16BE pre
      (bytes #[entry.flags] ++ (bytes #[entry.language] ++ (encodeBlockEntries rest ++ suffix))) entry.number
    have h2 := Cursor.readUInt8_append_byte (pre ++ uint16BE entry.number)
      (bytes #[entry.language] ++ (encodeBlockEntries rest ++ suffix)) entry.flags
    have h3 := Cursor.readUInt8_append_byte (pre ++ uint16BE entry.number ++ bytes #[entry.flags])
      (encodeBlockEntries rest ++ suffix) entry.language
    have h4 := ih (pre ++ uint16BE entry.number ++ bytes #[entry.flags] ++ bytes #[entry.language])
    simp only [ByteArray.append_assoc, ByteArray.size_append, uint16BE_size, bytes_size, List.size_toArray,
      List.length_cons, List.length_nil] at h1 h2 h3 h4
    simp only [encodeBlockEntries, encodeBlockEntry, ByteArray.append_assoc, List.length_cons,
      decodeBlockEntriesFrom, h1, bind, Except.bind, h2, h3]
    simp only [Nat.zero_add, Nat.add_assoc, Nat.reduceAdd] at h2 h3 h4 ⊢
    simp only [h4, pure, Except.pure]
    congr 3
    omega

/-- What was read is the encoding of the entries returned. -/
theorem decodeBlockEntriesFrom_ok (count : Nat) (cursor next : Cursor) (entries : List BlockEntry)
    (h : decodeBlockEntriesFrom count cursor = .ok (entries, next)) (hc : cursor.offset ≤ cursor.data.size) :
    next = { cursor with offset := cursor.offset + 4 * count } ∧
      cursor.offset + 4 * count ≤ cursor.data.size ∧
      cursor.data.extract cursor.offset (cursor.offset + 4 * count) = encodeBlockEntries entries := by
  induction count generalizing cursor entries with
  | zero =>
    simp only [decodeBlockEntriesFrom, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [encodeBlockEntries, hc]
  | succ count ih =>
    simp only [decodeBlockEntriesFrom, bind, Except.bind, pure, Except.pure] at h
    repeat' (first | contradiction | split at h)
    rename_i a va ea b vb eb c vc ec d vd ed
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨la, da, na⟩ := Cursor.readUInt16BE_value _ _ _ ea
    rw [na] at eb
    obtain ⟨lb, db, nb⟩ := Cursor.readUInt8_value _ _ _ eb
    rw [nb] at ec
    obtain ⟨lc, dc, nc⟩ := Cursor.readUInt8_value _ _ _ ec
    rw [nc] at ed
    simp only at lb lc db dc
    obtain ⟨hn, hle, hx⟩ := ih _ _ ed (by simp only; omega)
    simp only at hn hle hx
    refine ⟨by rw [hn]; simp only [Cursor.mk.injEq, true_and]; omega, by omega, ?_⟩
    simp only [encodeBlockEntries, encodeBlockEntry]
    have e1 := ByteArray.extract_two_uint16BE cursor.data cursor.offset la
    have e2 : _ = bytes #[_] := ByteArray.extract_one cursor.data (cursor.offset + 2) lb
    have e3 : _ = bytes #[_] := ByteArray.extract_one cursor.data (cursor.offset + 2 + 1) lc
    rw [← hx, da, ← db, ← dc, ← e1, ← e2, ← e3,
      ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
      ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
      ByteArray.extract_append_extract_of_le _ (by omega) (by omega)]
    congr 1
    omega

/-- A block list decodes to the entries it encodes, and nothing but an encoding is accepted. -/
theorem decodeBlockEntries_iff (payload : ByteArray) (entries : List BlockEntry) :
    decodeBlockEntries payload = .ok entries.toArray ↔ payload = encodeBlockEntries entries := by
  constructor
  · intro h
    have halign := decodeBlockEntries_alignment _ _ h
    simp only [decodeBlockEntries, halign, bind, Except.bind, pure, Except.pure] at h
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at h
    repeat' (first | contradiction | split at h)
    rename_i a va ea b vb eb
    obtain ⟨hn, hle, hx⟩ := decodeBlockEntriesFrom_ok _ _ _ _ ea (by simp)
    have hv : va.1 = entries := by simpa using h
    simp only [Nat.zero_add] at hx
    rw [show 4 * (payload.size / 4) = payload.size by omega, ByteArray.extract_zero_size, hv] at hx
    exact hx
  · rintro rfl
    have h := decodeBlockEntriesFrom_encode entries ByteArray.empty ByteArray.empty
    simp only [ByteArray.empty_append, ByteArray.append_empty, ByteArray.size_empty, Nat.zero_add] at h
    simp only [decodeBlockEntries, encodeBlockEntries_size, Nat.mul_mod_right, bind, Except.bind,
      bne_self_eq_false, Bool.false_eq_true, ite_false, pure, Except.pure]
    rw [show 4 * entries.length / 4 = entries.length by omega, h]
    simp [Cursor.finish, encodeBlockEntries_size]

/-- Two payloads never give the same block list. -/
theorem decodeBlockEntries_injective (a b : ByteArray) (entries : Array BlockEntry)
    (ha : decodeBlockEntries a = .ok entries) (hb : decodeBlockEntries b = .ok entries) : a = b := by
  rw [← Array.toArray_toList (xs := entries)] at ha hb
  rw [(decodeBlockEntries_iff _ _).mp ha, (decodeBlockEntries_iff _ _).mp hb]

end LeanS7.S7
