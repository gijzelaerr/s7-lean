import LeanS7.Advanced

namespace LeanS7.S7

/-- Every supported block type has an unambiguous wire discriminator. -/
theorem BlockType.ofCode_code (blockType : BlockType) :
    BlockType.ofCode blockType.code = some blockType := by
  cases blockType <;> rfl

/-- Supported block-type discriminators are injective. -/
theorem BlockType.code_injective (left right : BlockType)
    (h : left.code = right.code) : left = right := by
  have := congrArg BlockType.ofCode h
  simpa only [BlockType.ofCode_code, Option.some.injEq] using this

/-- The supported correlated-client number profile fits the response field. -/
theorem validateBlockInfoNumber_bound (number : Nat)
    (h : validateBlockInfoNumber number = .ok ()) : number ≤ 65535 := by
  by_cases hn : number > 65535
  · simp [validateBlockInfoNumber, hn, throw] at h
  · omega

/-- Successful correlation never aliases a large requested number by truncation. -/
theorem correlateBlockInfo_number (number : Nat) (info result : BlockInfo)
    (h : correlateBlockInfo number info = .ok result) : result.number.toNat = number := by
  by_cases hn : info.number.toNat = number
  · simp [correlateBlockInfo, hn, pure, Except.pure] at h
    subst result
    exact hn
  · simp [correlateBlockInfo, hn, bind, Except.bind, throw] at h

/-- Numeric correlation does not normalize or erase either type field. -/
theorem correlateBlockInfo_identity (number : Nat) (info result : BlockInfo)
    (h : correlateBlockInfo number info = .ok result) : result = info := by
  unfold correlateBlockInfo at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · contradiction
  · exact (Except.ok.inj h).symm

/-- Successful decoding of arbitrary count payloads requires seven complete
    four-byte records. This theorem is not restricted to encoded fixtures. -/
theorem decodeBlockCounts_extent (payload : ByteArray) (result : BlockCounts)
    (h : decodeBlockCounts payload = .ok result) : payload.size = 28 := by
  by_cases hn : payload.size = 28
  · exact hn
  · simp [decodeBlockCounts, hn, bind, Except.bind, throw] at h

/-- A successful block-list payload has no incomplete trailing record. -/
theorem decodeBlockEntries_alignment (payload : ByteArray) (result : Array BlockEntry)
    (h : decodeBlockEntries payload = .ok result) : payload.size % 4 = 0 := by
  by_cases hn : payload.size % 4 = 0
  · exact hn
  · simp [decodeBlockEntries, hn, bind, Except.bind, throw] at h

/-- Block metadata success requires the entire exact 78-byte structure, not
    merely enough bytes to read its exposed fields. -/
theorem decodeBlockInfo_extent (payload : ByteArray) (result : BlockInfo)
    (h : decodeBlockInfo payload = .ok result) : payload.size = 78 := by
  by_cases hs : payload.size < 78
  · simp [decodeBlockInfo, hs, bind, Except.bind, throw] at h
  · by_cases hl : payload.size > 78
    · simp [decodeBlockInfo, hs, hl, bind, Except.bind, throw] at h
    · omega

set_option maxRecDepth 4096 in
/-- The two raw timestamp fields always retain their exact wire positions. -/
theorem decodeBlockInfo_date_order (payload : ByteArray) (result : BlockInfo)
    (h : decodeBlockInfo payload = .ok result) :
    result.codeDateRaw = payload.extract 22 28 ∧
      result.interfaceDateRaw = payload.extract 28 34 := by
  unfold decodeBlockInfo at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  repeat' (first | contradiction | split at h)
  simp only [Except.ok.injEq] at h
  subst result
  exact ⟨rfl, rfl⟩

/-- Every accepted block metadata packet exposes both complete six-byte dates. -/
theorem decodeBlockInfo_date_sizes (payload : ByteArray) (result : BlockInfo)
    (h : decodeBlockInfo payload = .ok result) :
    result.codeDateRaw.size = 6 ∧ result.interfaceDateRaw.size = 6 := by
  have hs := decodeBlockInfo_extent payload result h
  have ho := decodeBlockInfo_date_order payload result h
  rw [ho.1, ho.2]
  simp [ByteArray.size_extract, hs]

/-- Process-image-partition decoding accepts only SZL 0x0025, 0x0125 and 0x0225. -/
theorem decodeProcessImagePartitions_id (szl : Szl) (result : Array ProcessImagePartition)
    (h : decodeProcessImagePartitions szl = .ok result) :
    szl.id = 0x0025 ∨ szl.id = 0x0125 ∨ szl.id = 0x0225 := by
  by_cases hn : szl.id = 0x0025 ∨ szl.id = 0x0125 ∨ szl.id = 0x0225
  · exact hn
  · simp only [not_or] at hn
    obtain ⟨h1, h2, h3⟩ := hn
    simp [decodeProcessImagePartitions, validateSzlData, h1, h2, h3, bind, Except.bind, throw] at h
    split at h <;> contradiction

/-- Every accepted process-image-partition list declares four-byte records. -/
theorem decodeProcessImagePartitions_recordLength (szl : Szl) (result : Array ProcessImagePartition)
    (h : decodeProcessImagePartitions szl = .ok result) : szl.recordLength = 4 := by
  by_cases hl : szl.recordLength = 4
  · exact hl
  · have hid := decodeProcessImagePartitions_id szl result h
    simp [decodeProcessImagePartitions, validateSzlData, hl, bind, Except.bind, throw] at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · rcases hid with hid | hid | hid <;> simp_all

/-- Public process-image-partition decoding cannot bypass the SZL header/data extent. -/
theorem decodeProcessImagePartitions_extent (szl : Szl) (result : Array ProcessImagePartition)
    (h : decodeProcessImagePartitions szl = .ok result) :
    szl.data.size = szl.recordLength.toNat * szl.recordCount.toNat := by
  by_cases he : szl.data.size = szl.recordLength.toNat * szl.recordCount.toNat
  · exact he
  · simp [decodeProcessImagePartitions, validateSzlData, he, bind, Except.bind, throw] at h

/-- Typed parsers validate the public `Szl` structure even when callers do not
    obtain it through the transport-facing SZL decoder. -/
theorem parseOrderCode_extent (szl : Szl) (result : OrderCode)
    (h : parseOrderCode szl = .ok result) :
    szl.data.size = szl.recordLength.toNat * szl.recordCount.toNat := by
  by_cases he : szl.data.size = szl.recordLength.toNat * szl.recordCount.toNat
  · exact he
  · simp [parseOrderCode, validateSzlData, he, bind, Except.bind, throw] at h

theorem parseCpuInfo_extent (szl : Szl) (result : CpuInfo)
    (h : parseCpuInfo szl = .ok result) :
    szl.data.size = szl.recordLength.toNat * szl.recordCount.toNat := by
  by_cases he : szl.data.size = szl.recordLength.toNat * szl.recordCount.toNat
  · exact he
  · simp [parseCpuInfo, validateSzlData, he, bind, Except.bind, throw] at h

theorem parseCpInfo_extent (szl : Szl) (result : CpInfo)
    (h : parseCpInfo szl = .ok result) :
    szl.data.size = szl.recordLength.toNat * szl.recordCount.toNat := by
  by_cases he : szl.data.size = szl.recordLength.toNat * szl.recordCount.toNat
  · exact he
  · simp [parseCpInfo, validateSzlData, he, bind, Except.bind, throw] at h

theorem parseProtection_extent (szl : Szl) (result : Protection)
    (h : parseProtection szl = .ok result) :
    szl.data.size = szl.recordLength.toNat * szl.recordCount.toNat := by
  by_cases he : szl.data.size = szl.recordLength.toNat * szl.recordCount.toNat
  · exact he
  · simp [parseProtection, validateSzlData, he, bind, Except.bind, throw] at h

theorem parseCpuState_extent (szl : Szl) (result : CpuState)
    (h : parseCpuState szl = .ok result) :
    szl.data.size = szl.recordLength.toNat * szl.recordCount.toNat := by
  by_cases he : szl.data.size = szl.recordLength.toNat * szl.recordCount.toNat
  · exact he
  · simp [parseCpuState, validateSzlData, he, bind, Except.bind, throw] at h

/-- What one four-byte process-image-partition record at `start` pins down: its first three
    bytes are exactly the partition, usage and OB number. The fourth (reserved) byte is not read. -/
def PartitionRecordBytes (data : ByteArray) (start : Nat) (record : ProcessImagePartition) : Prop :=
  ∃ h : start + 4 ≤ data.size,
    data[start] = record.partition ∧ data[start + 1] = record.usage ∧ data[start + 2] = record.ob

/-- Canonical form of the process-image-partition list: the SZL data holds exactly one
    four-byte record per decoded record, in order, and each decoded record is what its bytes say. -/
theorem decodeProcessImagePartitions_canonical (szl : Szl) (records : Array ProcessImagePartition)
    (h : decodeProcessImagePartitions szl = .ok records) :
    szl.data.size = 4 * records.size ∧
      ∀ i (hi : i < records.size), PartitionRecordBytes szl.data (4 * i) records[i] := by
  have hlen4 := decodeProcessImagePartitions_recordLength szl records h
  have hext := decodeProcessImagePartitions_extent szl records h
  unfold decodeProcessImagePartitions at h
  simp only [validateSzlData, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw, Std.Legacy.Range.forIn_eq_forIn_range'] at h
  repeat' (first | contradiction | split at h)
  rename_i x0 v0 e0 hid hrec x1 v1 hloop x2 v2 hfin
  injection h with h
  subst h
  generalize hl : List.range' _ _ _ = l at hloop
  generalize hc0 : ({ data := szl.data } : Cursor) = c0 at hloop
  generalize hr0 : (#[] : Array ProcessImagePartition) = r0 at hloop
  -- The loop invariant: each iteration consumes four bytes and appends their record.
  have inv : v1.fst.data = c0.data ∧ v1.fst.offset = c0.offset + 4 * l.length ∧
      ∃ added : Array ProcessImagePartition, v1.snd = r0 ++ added ∧ added.size = l.length ∧
        ∀ j (hj : j < added.size), PartitionRecordBytes c0.data (c0.offset + 4 * j) added[j] := by
    clear hc0 hr0 hl hfin
    induction l generalizing c0 r0 with
    | nil =>
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hloop
      subst hloop
      exact ⟨rfl, by simp, #[], by simp, rfl, by simp⟩
    | cons index rest ih =>
      simp only [List.forIn_cons, bind, Except.bind] at hloop
      repeat' (first | contradiction | split at hloop)
      all_goals
        rename_i step result hbody
        repeat' (first | contradiction | split at hbody)
      all_goals first
        | (simp at hbody; done)
        | skip
      rename_i xa va ea xb vb eb xc vc ec xd vd ed
      injection hbody with hb
      injection hb with hb
      subst hb
      obtain ⟨la, da, na⟩ := Cursor.readUInt8_value _ _ _ ea
      rw [na] at eb
      obtain ⟨lb, db, nb⟩ := Cursor.readUInt8_value _ _ _ eb
      rw [nb] at ec
      obtain ⟨lc, dc, nc⟩ := Cursor.readUInt8_value _ _ _ ec
      rw [nc] at ed
      obtain ⟨ld, -, nd⟩ := Cursor.readUInt8_value _ _ _ ed
      rw [nd] at hloop
      obtain ⟨ihd, iho, added, hadd, hsize, hentries⟩ := ih _ _ hloop
      simp only at la lb lc ld da db dc ihd iho hentries
      refine ⟨ihd, by simp only [List.length_cons]; omega,
        #[{ partition := va.fst, usage := vb.fst, ob := vc.fst }] ++ added, ?_, ?_, ?_⟩
      · rw [hadd, Array.push_eq_append, Array.append_assoc]
      · simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil, hsize]
        omega
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.mul_zero, Nat.add_zero]
          rw [Array.getElem_append_left (by simp)]
          simp only [List.getElem_toArray, List.getElem_cons_zero]
          exact ⟨by omega, da, db, dc⟩
        | succ j =>
          have hj' : j < added.size := by simp at hj; omega
          have hentry := hentries j hj'
          rw [Array.getElem_append_right (by simp)]
          simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.add_sub_cancel]
          rw [show c0.offset + 4 * (j + 1) = c0.offset + 1 + 1 + 1 + 1 + 4 * j by omega]
          simpa using hentry
  obtain ⟨hd, ho, added, hadd, hsize, hentries⟩ := inv
  subst hc0 hr0
  have hfin' := Cursor.finish_ok _ hfin
  have hlen : l.length = szl.data.size / 4 := by
    rw [← hl, List.length_range']
    simp [Std.Legacy.Range.size]
  simp only at ho hentries
  rw [hadd, Array.empty_append]
  refine ⟨by rw [hlen4] at hext; simp at hext; omega, fun i hi => ?_⟩
  simpa using hentries i hi

end LeanS7.S7
