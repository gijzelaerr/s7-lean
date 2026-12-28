import LeanS7.Framing

/-!
# How received bytes become messages

`Transport` runs `Framing` on a TCP socket. Here the same code runs on streams:

* `receiveData_ok` — on a source that returns anything at all, what `receiveData` returns is
  the payload of consecutive TPKT frames: the bytes taken are exactly those frames, each
  carries one COTP segment, only the last one is marked as the last, and the limits hold.
* `receiveData_delivers` — the other direction: when the next bytes are such frames, within
  the limits, `receiveData` returns their payload and leaves what follows for the next call,
  however TCP cuts the bytes into pieces.

`receiveExact_ok`, `receiveExact_delivers`, `receiveFrame_ok` and `receiveFrame_delivers` say
the same of a number of bytes and of one frame.
-/

namespace LeanS7.Framing

/-- The state of a stream: how many pieces were asked for, and `bytes`. -/
structure Stream where
  asked : Nat := 0
  bytes : ByteArray := ByteArray.empty

abbrev StreamM := EStateM IO.Error Stream

/-- A source that returns anything: `incoming` is an arbitrary function of the number of the
    piece. `bytes` are the bytes taken so far. -/
def anySource (incoming : Nat → Except IO.Error (Option ByteArray)) (_ : Nat) : StreamM (Option ByteArray) :=
  fun t => match incoming t.asked with
    | .error error => .error error { t with asked := t.asked + 1 }
    | .ok none => .ok none { t with asked := t.asked + 1 }
    | .ok (some chunk) => .ok (some chunk) { asked := t.asked + 1, bytes := t.bytes ++ chunk }

/-- How many bytes the next piece holds, when `count` are asked for and `left` are still to
    come: any number that TCP may return, chosen by `cut`. -/
def pieceSize (cut : Nat → Nat) (asked count left : Nat) : Nat := min (cut asked + 1) (min count left)

/-- The bytes that are still to come, in pieces that `cut` chooses. -/
def cutSource (cut : Nat → Nat) (count : Nat) : StreamM (Option ByteArray) :=
  fun t =>
    if t.bytes.size = 0 then .ok none { t with asked := t.asked + 1 }
    else
      let size := pieceSize cut t.asked count t.bytes.size
      .ok (some (t.bytes.extract 0 size))
        { asked := t.asked + 1, bytes := t.bytes.extract size t.bytes.size }

/-! ## Running steps -/

theorem run_bind {σ α β : Type} (x : EStateM IO.Error σ α) (f : α → EStateM IO.Error σ β) (t : σ) :
    (x >>= f) t = match x t with
      | .ok a t₁ => f a t₁
      | .error e t₁ => .error e t₁ := by
  show EStateM.bind x f t = _
  unfold EStateM.bind
  cases x t <;> rfl

theorem bind_ok {σ α β : Type} {x : EStateM IO.Error σ α} {f : α → EStateM IO.Error σ β} {t t' : σ} {b : β}
    (h : (x >>= f) t = .ok b t') : ∃ a t₁, x t = .ok a t₁ ∧ f a t₁ = .ok b t' := by
  rw [run_bind] at h
  cases hx : x t with
  | ok a t₁ => rw [hx] at h; exact ⟨a, t₁, rfl, h⟩
  | error e t₁ => rw [hx] at h; cases h

theorem bind_of_ok {σ α β : Type} {x : EStateM IO.Error σ α} {f : α → EStateM IO.Error σ β} {t t₁ : σ} {a : α}
    (h : x t = .ok a t₁) : (x >>= f) t = f a t₁ := by
  rw [run_bind, h]

theorem orThrow_eq {σ α : Type} {result : Except IO.Error α} {t t' : σ} {value : α}
    (h : (Exchange.orThrow result : EStateM IO.Error σ α) t = .ok value t') : result = .ok value ∧ t' = t := by
  cases result with
  | error error => cases h
  | ok other => cases h; exact ⟨rfl, rfl⟩

theorem orProtocol_eq {σ α ε : Type} [Repr ε] {result : Except ε α} {t t' : σ} {value : α}
    (h : (ConnectSetup.orProtocol result : EStateM IO.Error σ α) t = .ok value t') :
    result = .ok value ∧ t' = t := by
  obtain ⟨mapped, same⟩ := orThrow_eq h
  cases result with
  | error error => cases mapped
  | ok other => cases mapped; exact ⟨rfl, same⟩

theorem orProtocol_run {σ α ε : Type} [Repr ε] {result : Except ε α} {value : α} (h : result = .ok value) (t : σ) :
    (ConnectSetup.orProtocol result : EStateM IO.Error σ α) t = .ok value t := by
  rw [h]; rfl

/-! ## A number of bytes -/

/-- What `receiveExact` returns are the next `missing` bytes of the stream, after `result`. -/
theorem receiveExact_ok {incoming : Nat → Except IO.Error (Option ByteArray)} {missing : Nat}
    {result data : ByteArray} {t t' : Stream}
    (h : receiveExact (anySource incoming) missing result t = .ok data t') :
    ∃ read, read.size = missing ∧ data = result ++ read ∧ t'.bytes = t.bytes ++ read := by
  induction missing using Nat.strongRecOn generalizing result t with
  | ind missing ih =>
    rw [receiveExact] at h
    split at h
    · rename_i none
      cases h
      exact ⟨.empty, none.symm, ByteArray.append_empty.symm, ByteArray.append_empty.symm⟩
    · obtain ⟨piece, t₁, asked, h₁⟩ := bind_ok h
      clear h
      cases piece with
      | none => cases h₁
      | some chunk =>
        have took : t₁.bytes = t.bytes ++ chunk := by
          unfold anySource at asked
          split at asked <;> cases asked
          rfl
        dsimp only at h₁
        split at h₁
        · cases h₁
        split at h₁
        · cases h₁
        obtain ⟨read, size, joined, taken⟩ := ih (missing - chunk.size) (by omega) h₁
        refine ⟨chunk ++ read, by rw [ByteArray.size_append]; omega, ?_, ?_⟩
        · rw [joined, ByteArray.append_assoc]
        · rw [taken, took, ByteArray.append_assoc]

theorem extract_front (a b : ByteArray) {k : Nat} (h : k ≤ a.size) : (a ++ b).extract 0 k = a.extract 0 k := by
  rw [ByteArray.extract_append]
  have : k - a.size = 0 := by omega
  rw [this]
  have : b.extract (0 - a.size) 0 = .empty := by
    rw [← ByteArray.size_eq_zero_iff, ByteArray.size_extract]; omega
  rw [this, ByteArray.append_empty]

theorem extract_rest (a b : ByteArray) {k : Nat} (h : k ≤ a.size) :
    (a ++ b).extract k (a ++ b).size = a.extract k a.size ++ b := by
  have whole := ByteArray.eq_extract_append_extract (a ++ b) k (by rw [ByteArray.size_append]; omega)
  rw [extract_front a b h] at whole
  have split := ByteArray.eq_extract_append_extract a k h
  rw [← ByteArray.append_right_inj (a.extract 0 k), ← whole, ← ByteArray.append_assoc, ← split]

/-- The next `missing` bytes arrive, however they are cut, and what follows them stays. -/
theorem receiveExact_delivers (cut : Nat → Nat) {missing : Nat} (result read rest : ByteArray) {t : Stream}
    (size : read.size = missing) (next : t.bytes = read ++ rest) :
    ∃ t', receiveExact (cutSource cut) missing result t = .ok (result ++ read) t' ∧ t'.bytes = rest := by
  induction missing using Nat.strongRecOn generalizing result read t with
  | ind missing ih =>
    rw [receiveExact]
    split
    · rename_i none
      have : read = .empty := ByteArray.size_eq_zero_iff.mp (by omega)
      subst this
      exact ⟨t, by rw [ByteArray.append_empty]; rfl, by rw [next, ByteArray.empty_append]⟩
    · have total : t.bytes.size = read.size + rest.size := by rw [next, ByteArray.size_append]
      generalize piece : pieceSize cut t.asked missing t.bytes.size = k
      have small : 0 < k ∧ k ≤ read.size := by rw [← piece]; unfold pieceSize; omega
      have asked : cutSource cut missing t =
          .ok (some (read.extract 0 k)) { asked := t.asked + 1, bytes := read.extract k read.size ++ rest } := by
        unfold cutSource
        rw [ite_eq_right (by omega)]
        simp only [piece]
        rw [next, extract_front read rest small.2, extract_rest read rest small.2]
      have chunk : (read.extract 0 k).size = k := by rw [ByteArray.size_extract]; omega
      rw [bind_of_ok asked]
      dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      obtain ⟨t', run, left⟩ := ih (missing - (read.extract 0 k).size) (by omega) (result ++ read.extract 0 k)
        (read.extract k read.size) (t := { asked := t.asked + 1, bytes := read.extract k read.size ++ rest })
        (by rw [ByteArray.size_extract]; omega) rfl
      refine ⟨t', ?_, left⟩
      rw [run, ByteArray.append_assoc, ← ByteArray.eq_extract_append_extract read k small.2]

/-! ## One frame -/

theorem bodySize_ok {header : ByteArray} {maximum : Nat} {detail : String} {size : Nat}
    (h : bodySize header maximum detail = .ok size) : size ≤ maximum := by
  simp only [bodySize, bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h)
  all_goals first
    | (exfalso; simp [throw, throwThe, MonadExceptOf.throw] at ‹throw _ = _›; done)
    | (simp at h; done)
    | skip
  cases h
  omega

/-- A frame that `TPKT.decode` accepts starts with the version. -/
theorem decode_version {frame : ByteArray} {value : TPKT.Frame} (h : TPKT.decode frame = .ok value) :
    ∃ next, Cursor.readUInt8 { data := frame } = .ok (TPKT.version, next) := by
  simp only [TPKT.decode, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i read step
    split at h
    · cases h
    · rename_i same
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at same
      exact ⟨read.2, by rw [step, ← same]⟩

theorem bodySize_of_frame {frame : ByteArray} {value : TPKT.Frame} {maximum : Nat} (detail : String)
    (h : TPKT.decode frame = .ok value) (fits : value.payload.size ≤ maximum) :
    bodySize (frame.extract 0 TPKT.headerSize) maximum detail = .ok (frame.size - TPKT.headerSize) := by
  obtain ⟨payload, length, small, large⟩ := TPKT.decode_layout frame value h
  obtain ⟨next, version⟩ := decode_version h
  obtain ⟨some, first, -⟩ := Cursor.readUInt8_value _ _ _ version
  simp only [TPKT.minFrameSize, TPKT.maxFrameSize, TPKT.headerSize] at *
  have header : (frame.extract 0 4).size = 4 := by rw [ByteArray.size_extract]; omega
  have one : Cursor.readUInt8 { data := frame.extract 0 4 } =
      .ok (TPKT.version, { data := frame.extract 0 4, offset := 1 }) := by
    rw [Cursor.readUInt8_of_lt _ (by show 0 < (frame.extract 0 4).size; omega)]
    congr 2
    rw [← first]
    exact ByteArray.getElem_extract _
  have two : Cursor.readUInt16BE { data := frame.extract 0 4, offset := 2 } =
      .ok (UInt16.ofNat frame.size, { data := frame.extract 0 4, offset := 4 }) := by
    have read := Cursor.readUInt16BE_append_uint16BE (frame.extract 0 2) .empty (UInt16.ofNat frame.size)
    have before : (frame.extract 0 2).size = 2 := by rw [ByteArray.size_extract]; omega
    rw [ByteArray.append_empty, ← length, ByteArray.extract_append_extract_of_le frame (by omega) (by omega),
      before] at read
    exact read
  have back : (UInt16.ofNat frame.size).toNat = frame.size := by
    rw [UInt16.toNat_ofNat']; omega
  have body : value.payload.size = frame.size - 4 := by rw [payload, ByteArray.size_extract]; omega
  unfold bodySize
  rw [one, two]
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure, back, TPKT.minFrameSize, TPKT.headerSize]
  rw [ite_eq_right (by simp), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- What `receiveFrame` returns is the payload of a TPKT frame, and it took exactly that frame. -/
theorem receiveFrame_ok {incoming : Nat → Except IO.Error (Option ByteArray)} {maximum : Nat} {detail : String}
    {payload : ByteArray} {t t' : Stream}
    (h : receiveFrame (anySource incoming) maximum detail t = .ok payload t') :
    ∃ frame, TPKT.decode frame = .ok { payload } ∧ payload.size ≤ maximum ∧ t'.bytes = t.bytes ++ frame := by
  unfold receiveFrame at h
  obtain ⟨header, t₁, first, h₁⟩ := bind_ok h
  obtain ⟨size, t₂, checked, h₂⟩ := bind_ok h₁
  obtain ⟨body, t₃, second, h₃⟩ := bind_ok h₂
  obtain ⟨frame, t₄, decoded, h₄⟩ := bind_ok h₃
  clear h h₁ h₂ h₃
  cases h₄
  obtain ⟨valid, same⟩ := orThrow_eq checked
  obtain ⟨isFrame, same'⟩ := orProtocol_eq decoded
  subst same same'
  obtain ⟨read, four, joined, taken⟩ := receiveExact_ok first
  obtain ⟨read', rest, joined', taken'⟩ := receiveExact_ok second
  rw [ByteArray.empty_append] at joined joined'
  subst joined joined'
  refine ⟨header ++ body, isFrame, ?_, by rw [taken', taken, ByteArray.append_assoc]⟩
  have limit := bodySize_ok valid
  rw [(TPKT.decode_layout _ _ isFrame).1, ByteArray.size_extract, ByteArray.size_append]
  omega

/-- The next frame arrives, however its bytes are cut, and what follows it stays. -/
theorem receiveFrame_delivers (cut : Nat → Nat) {maximum : Nat} (detail : String) {frame payload rest : ByteArray}
    {t : Stream} (isFrame : TPKT.decode frame = .ok { payload }) (fits : payload.size ≤ maximum)
    (next : t.bytes = frame ++ rest) :
    ∃ t', receiveFrame (cutSource cut) maximum detail t = .ok payload t' ∧ t'.bytes = rest := by
  have small := (TPKT.decode_layout _ _ isFrame).2.2.1
  simp only [TPKT.minFrameSize] at small
  have four : TPKT.headerSize = 4 := rfl
  have whole := ByteArray.eq_extract_append_extract frame TPKT.headerSize (by omega)
  obtain ⟨t₁, first, left⟩ := receiveExact_delivers cut .empty (frame.extract 0 TPKT.headerSize)
    (frame.extract TPKT.headerSize frame.size ++ rest) (t := t) (missing := TPKT.headerSize)
    (by rw [ByteArray.size_extract]; omega) (by rw [next, ← ByteArray.append_assoc, ← whole])
  obtain ⟨t₂, second, left'⟩ := receiveExact_delivers cut .empty (frame.extract TPKT.headerSize frame.size)
    rest (t := t₁) (missing := frame.size - TPKT.headerSize) (by rw [ByteArray.size_extract]; omega) left
  refine ⟨t₂, ?_, left'⟩
  unfold receiveFrame
  rw [bind_of_ok first, ByteArray.empty_append, bodySize_of_frame detail isFrame fits]
  refine (bind_of_ok (t₁ := t₁) rfl).trans ?_
  rw [bind_of_ok second, ByteArray.empty_append, ← whole, bind_of_ok (orProtocol_run isFrame t₂)]
  rfl

/-! ## One S7 PDU -/

/-- `stream` is one TPKT frame for each of `segments`, in order; each holds a COTP data TPDU
    with that segment, and the last one, and no other, says that it is the last. -/
inductive Carries : (segments : List ByteArray) → (stream : ByteArray) → Prop
  | last {payload frame : ByteArray} :
      TPKT.decode frame = .ok { payload := COTP.encodeData { payload, endOfTransmission := true } } →
      Carries [payload] frame
  | more {payload frame stream : ByteArray} {segments : List ByteArray} :
      TPKT.decode frame = .ok { payload := COTP.encodeData { payload, endOfTransmission := false } } →
      Carries segments stream → Carries (payload :: segments) (frame ++ stream)

/-- The segments put together. -/
def joined (segments : List ByteArray) : ByteArray := segments.foldr (· ++ ·) .empty

theorem push_ok {state next : COTP.Reassembly} {segment : COTP.Data} {maximum maxSegments : Nat} {complete : Bool}
    (h : state.pushResourceBounded segment maximum maxSegments = .ok (next, complete)) :
    next.payload = state.payload ++ segment.payload ∧ complete = segment.endOfTransmission := by
  unfold COTP.Reassembly.pushResourceBounded COTP.Reassembly.pushBounded at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

theorem receiveSegments_ok {incoming : Nat → Except IO.Error (Option ByteArray)} {maximum maxSegments budget : Nat}
    {state : COTP.Reassembly} {data : ByteArray} {t t' : Stream}
    (h : receiveSegments (anySource incoming) maximum maxSegments budget state t = .ok data t') :
    ∃ segments stream, Carries segments stream ∧ data = state.payload ++ joined segments ∧
      t'.bytes = t.bytes ++ stream ∧ data.size ≤ maximum ∧ segments.length ≤ budget := by
  induction budget generalizing state t with
  | zero => cases h
  | succ budget ih =>
    unfold receiveSegments at h
    obtain ⟨payload, t₁, received, h₁⟩ := bind_ok h
    obtain ⟨segment, t₂, decoded, h₂⟩ := bind_ok h₁
    obtain ⟨⟨next, complete⟩, t₃, pushed, h₃⟩ := bind_ok h₂
    clear h h₁ h₂
    obtain ⟨frame, isFrame, -, taken⟩ := receiveFrame_ok received
    obtain ⟨isData, same⟩ := orProtocol_eq decoded
    obtain ⟨added, same'⟩ := orProtocol_eq pushed
    subst same same'
    obtain ⟨grown, last⟩ := push_ok added
    have size := COTP.Reassembly.pushResourceBounded_size _ _ _ _ _ _ added
    rw [← COTP.decodeData_canonical _ _ isData] at isFrame
    obtain ⟨content, final⟩ := segment
    dsimp only at grown last h₃
    subst last
    cases complete with
    | true =>
      cases h₃
      exact ⟨[content], frame, .last isFrame, by rw [grown]; simp [joined, ByteArray.append_empty], taken, size,
        by simp⟩
    | false =>
      obtain ⟨segments, stream, carries, whole, taken', size', few⟩ := ih h₃
      refine ⟨content :: segments, frame ++ stream, .more isFrame carries, ?_, ?_, size', by simp; omega⟩
      · rw [whole, grown, ByteArray.append_assoc]; rfl
      · rw [taken', taken, ByteArray.append_assoc]

/-- **What `receiveData` returns is one whole message of the peer.** The bytes it took from
    the stream are consecutive TPKT frames, and the result is their segments in order, up to
    the one marked as the last, within both limits. -/
theorem receiveData_ok {incoming : Nat → Except IO.Error (Option ByteArray)} {maximum maxSegments : Nat}
    {data : ByteArray} {t t' : Stream}
    (h : receiveData (anySource incoming) maximum maxSegments t = .ok data t') :
    ∃ segments stream, Carries segments stream ∧ data = joined segments ∧ t'.bytes = t.bytes ++ stream ∧
      data.size ≤ maximum ∧ segments.length ≤ maxSegments := by
  obtain ⟨segments, stream, carries, whole, rest⟩ := receiveSegments_ok h
  exact ⟨segments, stream, carries, whole.trans ByteArray.empty_append, rest⟩

theorem push_fits {state : COTP.Reassembly} {segment : COTP.Data} {maximum maxSegments : Nat}
    (few : state.segments < maxSegments) (fits : state.payload.size + segment.payload.size ≤ maximum) :
    state.pushResourceBounded segment maximum maxSegments = .ok (state.push segment) := by
  unfold COTP.Reassembly.pushResourceBounded COTP.Reassembly.pushBounded
  rw [ite_eq_left few, ite_eq_left fits]

theorem receiveSegments_delivers (cut : Nat → Nat) {maximum maxSegments budget : Nat} {state : COTP.Reassembly}
    {segments : List ByteArray} {stream rest : ByteArray} {t : Stream} (carries : Carries segments stream)
    (fits : state.payload.size + (joined segments).size ≤ maximum) (few : segments.length ≤ budget)
    (left : state.segments + budget = maxSegments) (next : t.bytes = stream ++ rest) :
    ∃ t', receiveSegments (cutSource cut) maximum maxSegments budget state t =
      .ok (state.payload ++ joined segments) t' ∧ t'.bytes = rest := by
  induction carries generalizing budget state t with
  | @last payload frame isFrame =>
    cases budget with
    | zero => simp at few
    | succ budget =>
      have whole : joined [payload] = payload := ByteArray.append_empty
      rw [whole] at fits ⊢
      obtain ⟨t₁, received, after⟩ := receiveFrame_delivers cut (maximum := maximum - state.payload.size + 3)
        s!"COTP reassembly exceeds payload limit {maximum}" isFrame
        (by rw [COTP.encodedData_size]; dsimp only; omega) next
      refine ⟨t₁, ?_, after⟩
      unfold receiveSegments
      rw [bind_of_ok received, bind_of_ok (orProtocol_run (COTP.decodeData_encodeData _) t₁),
        bind_of_ok (orProtocol_run (push_fits (by omega) fits) t₁)]
      rfl
  | @more payload frame stream segments isFrame _ ih =>
    cases budget with
    | zero => simp at few
    | succ budget =>
      have whole : joined (payload :: segments) = payload ++ joined segments := rfl
      rw [whole, ByteArray.size_append] at fits
      obtain ⟨t₁, received, after⟩ := receiveFrame_delivers cut (maximum := maximum - state.payload.size + 3)
        s!"COTP reassembly exceeds payload limit {maximum}" (rest := stream ++ rest) isFrame
        (by rw [COTP.encodedData_size]; dsimp only; omega) (by rw [next, ByteArray.append_assoc])
      obtain ⟨t₂, run, after'⟩ := ih (budget := budget)
        (state := (state.push { payload, endOfTransmission := false }).1) (t := t₁)
        (by simp only [COTP.Reassembly.push, ByteArray.size_append]; omega)
        (by simp only [List.length_cons] at few; omega)
        (by simp only [COTP.Reassembly.push]; omega) after
      refine ⟨t₂, ?_, after'⟩
      unfold receiveSegments
      rw [bind_of_ok received, bind_of_ok (orProtocol_run (COTP.decodeData_encodeData _) t₁),
        bind_of_ok (orProtocol_run (push_fits (by omega) (by dsimp only; omega)) t₁)]
      rw [whole, ← ByteArray.append_assoc]
      exact run

/-- **A message arrives however TCP cuts it.** When the next bytes of the stream are the
    frames of a message within the limits, `receiveData` returns that message and leaves what
    follows for the next call, whatever the sizes of the pieces. -/
theorem receiveData_delivers (cut : Nat → Nat) {maximum maxSegments : Nat} {segments : List ByteArray}
    {stream rest : ByteArray} {t : Stream} (carries : Carries segments stream)
    (fits : (joined segments).size ≤ maximum) (few : segments.length ≤ maxSegments)
    (next : t.bytes = stream ++ rest) :
    ∃ t', receiveData (cutSource cut) maximum maxSegments t = .ok (joined segments) t' ∧ t'.bytes = rest := by
  obtain ⟨t', run, left⟩ := receiveSegments_delivers cut (state := {}) carries
    (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) fits) few (Nat.zero_add _) next
  exact ⟨t', run.trans (by rw [ByteArray.empty_append]), left⟩

end LeanS7.Framing
