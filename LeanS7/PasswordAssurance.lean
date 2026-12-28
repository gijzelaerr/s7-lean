import LeanS7.RequestEncoderAssurance

/-! # Session passwords

The classic S7 session password is eight bytes, scrambled so that every byte depends on the
one two places before it. `encodePassword_spec` says which passwords are accepted and that
`decodePassword` gives back their characters padded with spaces; `encodePassword_eq_iff` that
two passwords are sent as the same bytes only if they differ in trailing spaces. The
scrambling has no key: whoever sees the request reads the password. -/

namespace LeanS7.S7

/-- `chainPassword` undone. -/
def unchainPassword (before last : UInt8) : List UInt8 → List UInt8
  | [] => []
  | encoded :: rest => ((encoded ^^^ before) ^^^ 0x55) :: unchainPassword last encoded rest

theorem chainPassword_length (before last : UInt8) (raw : List UInt8) :
    (chainPassword before last raw).length = raw.length := by
  induction raw generalizing before last with
  | nil => rfl
  | cons byte rest ih => simp [chainPassword, ih]

theorem xor_cancel (a b c : UInt8) : (((a ^^^ b) ^^^ c) ^^^ c) ^^^ b = a := by
  simp [UInt8.xor_assoc]

theorem unchainPassword_chainPassword (before last : UInt8) (raw : List UInt8) :
    unchainPassword before last (chainPassword before last raw) = raw := by
  induction raw generalizing before last with
  | nil => rfl
  | cons byte rest ih => simp only [chainPassword, unchainPassword, ih, xor_cancel]

/-- The eight bytes a scrambled password holds. -/
def decodePassword (encoded : ByteArray) : List UInt8 := unchainPassword 0 0 encoded.data.toList

/-- A password the encoder accepts: 1 to 8 ASCII characters. -/
def PasswordForm (password : String) : Prop :=
  1 ≤ password.toList.length ∧ password.toList.length ≤ 8 ∧ ∀ c ∈ password.toList, c.toNat < 128

/-- The encoder accepts exactly 1 to 8 ASCII characters. -/
theorem encodePassword_isOk_iff (password : String) :
    (∃ encoded, encodePassword password = .ok encoded) ↔ PasswordForm password := by
  unfold encodePassword PasswordForm
  generalize password.toList = chars
  simp only
  by_cases hlen : (chars.isEmpty || chars.length > 8) = true
  · simp only [hlen, ite_true, throw, throwThe, MonadExceptOf.throw, reduceCtorEq, exists_false, false_iff]
    simp only [Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hlen
    rintro ⟨h1, h2, _⟩
    rcases hlen with rfl | h
    · simp at h1
    · omega
  · simp only [hlen]
    simp only [Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq, not_or] at hlen
    have hpos := List.length_pos_iff.mpr hlen.1
    cases hfind : chars.findIdx? (·.toNat > 0x7f) with
    | some index =>
      simp only [Bool.false_eq_true, ite_false, throw, throwThe, MonadExceptOf.throw, reduceCtorEq, exists_false,
        false_iff]
      rintro ⟨_, _, h⟩
      obtain ⟨hi, hbad, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
      have := h _ (List.getElem_mem hi)
      simp only [decide_eq_true_eq] at hbad
      omega
    | none =>
      simp only [Bool.false_eq_true, ite_false, pure, Except.pure, Except.ok.injEq, exists_eq', true_iff]
      refine ⟨by omega, by omega, fun c hc => ?_⟩
      have := List.findIdx?_eq_none_iff.mp hfind c hc
      simp only [decide_eq_false_iff_not] at this
      omega

/-- An encoded password is eight bytes that hold the characters, padded with spaces. -/
theorem encodePassword_spec (password : String) (encoded : ByteArray) (h : encodePassword password = .ok encoded) :
    PasswordForm password ∧ encoded.size = 8 ∧ decodePassword encoded = passwordBytes password.toList := by
  have hform := (encodePassword_isOk_iff password).mp ⟨_, h⟩
  refine ⟨hform, ?_⟩
  unfold encodePassword at h
  simp only at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨?_, by simp [decodePassword, unchainPassword_chainPassword]⟩
      have := hform.2.1
      simp only [ByteArray.size, List.size_toArray, chainPassword_length, passwordBytes, List.length_append,
        List.length_map, List.length_replicate]
      omega

/-- Two passwords are sent as the same bytes only if they are the same up to trailing spaces. -/
theorem encodePassword_eq_iff (a b : String) (x y : ByteArray)
    (ha : encodePassword a = .ok x) (hb : encodePassword b = .ok y) :
    x = y ↔ a.toList ++ List.replicate (8 - a.toList.length) ' ' =
      b.toList ++ List.replicate (8 - b.toList.length) ' ' := by
  obtain ⟨fa, _, da⟩ := encodePassword_spec a x ha
  obtain ⟨fb, _, db⟩ := encodePassword_spec b y hb
  have padded (s : String) : passwordBytes s.toList =
      (s.toList ++ List.replicate (8 - s.toList.length) ' ').map (fun c => UInt8.ofNat c.toNat) := by
    simp [passwordBytes]
  have ascii (s : String) (f : PasswordForm s) :
      ∀ c ∈ s.toList ++ List.replicate (8 - s.toList.length) ' ', c.toNat < 128 := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact f.2.2 c hc
    · rw [List.eq_of_mem_replicate hc]; decide
  constructor
  · rintro rfl
    rw [da, padded, padded] at db
    refine List.map_inj_left' (ascii a fa) (ascii b fb) db
  · intro h
    unfold encodePassword at ha hb
    simp only at ha hb
    split at ha
    · simp [throw, throwThe, MonadExceptOf.throw] at ha
    split at ha
    · simp [throw, throwThe, MonadExceptOf.throw] at ha
    split at hb
    · simp [throw, throwThe, MonadExceptOf.throw] at hb
    split at hb
    · simp [throw, throwThe, MonadExceptOf.throw] at hb
    simp only [pure, Except.pure, Except.ok.injEq] at ha hb
    rw [← ha, ← hb, padded, padded, h]
where
  List.map_inj_left' {l m : List Char} (hl : ∀ c ∈ l, c.toNat < 128) (hm : ∀ c ∈ m, c.toNat < 128)
      (h : l.map (fun c => UInt8.ofNat c.toNat) = m.map (fun c => UInt8.ofNat c.toNat)) : l = m := by
    induction l generalizing m with
    | nil => cases m <;> simp_all
    | cons c l ih =>
      cases m with
      | nil => simp at h
      | cons d m =>
        simp only [List.map_cons, List.cons.injEq] at h
        have hc := hl c (by simp)
        have hd := hm d (by simp)
        have h1 := congrArg UInt8.toNat h.1
        simp only [UInt8.toNat_ofNat'] at h1
        rw [Char.toNat_inj.mp (by omega : c.toNat = d.toNat),
          ih (fun c hc => hl c (by simp [hc])) (fun c hc => hm c (by simp [hc])) h.2]

end LeanS7.S7
