import LeanS7.DownloadTransfer
import LeanS7.ServiceTransferAssurance

/-!
# What a block download sends

`Client.downloadBlock` runs `Exchange.download` on the client's socket. Here the same code
runs on a recording session, whose surroundings can answer anything and fail at any moment:

* `download_sends` — however a download ends, it sent the request, then fragments that are
  contiguous pieces of the block from its start, then the answer to the PLC's end of the
  download, then the request to insert the block, or only the first of these. So the block
  is inserted only after all of it was sent and the PLC said that it has it.
* `download_ok` — a download that succeeds did all of that: the PLC accepted the request,
  asked for every fragment of this block and for its end, and confirmed the insertion.
-/

namespace LeanS7.Exchange

/-! ## The jobs of the PLC -/

/-- `raw` is a job of the PLC for `function` on this block. -/
def Asks (function : UInt8) (blockType : S7.BlockType) (number : Nat) (raw : ByteArray) (job : S7.JobPdu) : Prop :=
  S7.decodeJobPdu raw = .ok job ∧ S7.validateDownloadServiceRequest job function blockType number = .ok ()

section Steps
variable {around : Surroundings}

theorem silent_orThrow (result : Except IO.Error α) : Silent (orThrow result : TraceM α) :=
  fun t => ⟨[], by rw [orThrow_after, List.append_nil], rfl⟩

theorem silent_receiveJob (function : UInt8) (blockType : S7.BlockType) (number : Nat) :
    Silent (receiveJob (recordingLink around) function blockType number) := by
  unfold receiveJob
  exact .bind (silent_checkDeadline around) fun _ => .bind (silent_current around) fun _ =>
    .bind (fun t => ⟨[], (List.append_nil _).symm, rfl⟩) fun deadline =>
    .bind (silent_receive around deadline) fun _ => .bind (silent_orThrow _) fun _ =>
    .bind (silent_orThrow _) fun _ => .pure _

theorem checkDeadline_ok {t t' : Trace} (h : (recordingLink around).checkDeadline t = .ok () t') :
    t'.log = t.log := by
  have log := (effect_log around t.up [] t).1
  change effect around t.up [] t = _ at h
  rw [h] at log
  exact log.trans (List.append_nil _)

theorem current_ok {t t' : Trace} (h : (recordingLink around).current t = .ok () t') : t' = t := by
  simp only [recordingLink] at h
  split at h <;> cases h
  rfl

theorem receiveJob_ok {function : UInt8} {blockType : S7.BlockType} {number : Nat} {t t' : Trace} {job : S7.JobPdu}
    (h : receiveJob (recordingLink around) function blockType number t = .ok job t') :
    ∃ raw, Asks function blockType number raw job ∧ t'.log = t.log ++ [.received raw] := by
  unfold receiveJob at h
  obtain ⟨_, t₁, checked, h₁⟩ := run_bind_ok h
  obtain ⟨_, t₂, live, h₂⟩ := run_bind_ok h₁
  obtain ⟨deadline, t₃, within, h₃⟩ := run_bind_ok h₂
  obtain ⟨raw, t₄, received, h₄⟩ := run_bind_ok h₃
  obtain ⟨read, t₅, decoded, h₅⟩ := run_bind_ok h₄
  obtain ⟨_, t₆, asked, h₆⟩ := run_bind_ok h₅
  clear h h₁ h₂ h₃ h₄ h₅
  obtain ⟨isJob, same⟩ := orMalformed_ok decoded
  obtain ⟨valid, same'⟩ := orThrow_ok asked
  clear decoded asked
  cases h₆
  subst same'
  subst same
  cases within
  have live := current_ok live
  subst live
  refine ⟨raw, ⟨isJob, mapError_ok valid⟩, ?_⟩
  simp only [recordingLink] at received
  cases hi : around.incoming t₂.clock with
  | error error => rw [hi] at received; cases received
  | ok bytes => rw [hi] at received; cases received; rw [checkDeadline_ok checked]

theorem answer_ok {response : ByteArray} {t t' : Trace}
    (h : answer (recordingLink around) response t = .ok () t') : t'.log = t.log ++ [.sent response] := by
  unfold answer at h
  obtain ⟨_, t₁, checked, h₁⟩ := run_bind_ok h
  obtain ⟨_, t₂, live, sent⟩ := run_bind_ok h₁
  have live := current_ok live
  subst live
  have log := (effect_log around t₂.up [.sent response] t₂).1
  change effect around t₂.up [.sent response] t₂ = _ at sent
  rw [sent] at log
  exact log.trans (by rw [checkDeadline_ok checked])

end Steps

/-! ## What was sent so far -/

/-- `x`, started after `frames` were sent, sends more, so that the frames by then satisfy
    `ok` with the value if it succeeds, and `failed` if it fails. -/
def Emits (x : TraceM α) (frames : List ByteArray) (failed : List ByteArray → Prop)
    (ok : α → List ByteArray → Prop) : Prop :=
  ∀ t base, sends t.log = base ++ frames →
    match x t with
    | .ok value t' => ∃ now, sends t'.log = base ++ now ∧ ok value now
    | .error _ t' => ∃ now, sends t'.log = base ++ now ∧ failed now

theorem Emits.bind {x : TraceM α} {f : α → TraceM β} {frames : List ByteArray} {failed : List ByteArray → Prop}
    {ok : α → List ByteArray → Prop} {done : β → List ByteArray → Prop} (first : Emits x frames failed ok)
    (next : ∀ value now, ok value now → Emits (f value) now failed done) : Emits (x >>= f) frames failed done := by
  intro t base start
  have first := first t base start
  rw [bind_run]
  cases h : x t with
  | error error t₁ => rw [h] at first; exact first
  | ok value t₁ =>
    rw [h] at first
    obtain ⟨now, log, holds⟩ := first
    exact next value now holds t₁ base log

theorem Emits.pure {value : α} {frames : List ByteArray} {failed : List ByteArray → Prop}
    {ok : α → List ByteArray → Prop} (holds : ok value frames) : Emits (Pure.pure value) frames failed ok :=
  fun _ _ start => ⟨frames, start, holds⟩

theorem Emits.throw {error : IO.Error} {frames : List ByteArray} {failed : List ByteArray → Prop}
    {ok : α → List ByteArray → Prop} (holds : failed frames) : Emits (throw error : TraceM α) frames failed ok :=
  fun _ _ start => ⟨frames, start, holds⟩

theorem Emits.silent {x : TraceM α} {frames : List ByteArray} {failed : List ByteArray → Prop} (quiet : Silent x)
    (stop : failed frames) : Emits x frames failed fun _ now => now = frames := by
  intro t base start
  obtain ⟨events, log, none⟩ := quiet t
  have same : sends (after (x t)).log = base ++ frames := by
    rw [log, sends_append, none, List.append_nil, start]
  cases h : x t with
  | error error t₁ => rw [h] at same; exact ⟨frames, same, stop⟩
  | ok value t₁ => rw [h] at same; exact ⟨frames, same, rfl⟩

theorem Emits.orThrow {result : Except IO.Error α} {frames : List ByteArray} {failed : List ByteArray → Prop}
    (stop : failed frames) :
    Emits (Exchange.orThrow result : TraceM α) frames failed fun value now => result = .ok value ∧ now = frames := by
  intro t base start
  cases result with
  | error error => exact ⟨frames, start, stop⟩
  | ok value => exact ⟨frames, start, rfl, rfl⟩

theorem Emits.orInvalid {result : Except S7.EncodeError α} {frames : List ByteArray} {failed : List ByteArray → Prop}
    (stop : failed frames) :
    Emits (Exchange.orInvalid result : TraceM α) frames failed fun value now => result = .ok value ∧ now = frames := by
  intro t base start
  cases result with
  | error error => exact ⟨frames, start, stop⟩
  | ok value => exact ⟨frames, start, rfl, rfl⟩

theorem Emits.answer {around : Surroundings} {response : ByteArray} {frames : List ByteArray}
    {failed : List ByteArray → Prop} (stop : failed frames) (stopped : failed (frames ++ [response])) :
    Emits (answer (recordingLink around) response) frames failed fun _ now => now = frames ++ [response] := by
  unfold Exchange.answer
  refine .bind (.silent (silent_checkDeadline around) stop) fun _ now same => ?_
  subst same
  refine .bind (.silent (silent_current around) stop) fun _ now same => ?_
  subst same
  intro t base start
  have log := congrArg sends (effect_log around t.up [.sent response] t).1
  rw [sends_append, start, List.append_assoc] at log
  change sends (after ((recordingLink around).send () response t)).log = _ at log
  cases h : (recordingLink around).send () response t with
  | error error t₁ => rw [h] at log; exact ⟨_, log, stopped⟩
  | ok value t₁ => rw [h] at log; exact ⟨_, log, rfl⟩

theorem Emits.run {around : SessionSurroundings} {service : Service α ρ} {retries : Nat} {frames : List ByteArray}
    {failed : List ByteArray → Prop}
    (stopped : ∀ more, Tried service (maxSends service around.allow retries) more → failed (frames ++ more)) :
    Emits (run (recordingSession around) service retries) frames failed fun _ now =>
      ∃ more, Tried service (maxSends service around.allow retries) more ∧ more ≠ [] ∧ now = frames ++ more := by
  intro t base start
  obtain ⟨more, tried, sent⟩ := run_sends (around := around) service retries t
  cases h : Exchange.run (recordingSession around) service retries t with
  | error error t₁ =>
    rw [h] at sent
    exact ⟨_, by rw [← List.append_assoc, ← start]; exact sent, stopped more tried⟩
  | ok value t₁ =>
    obtain ⟨reference, bytes, _, k, request, some, few, sent, _⟩ := run_ok h
    exact ⟨frames ++ List.replicate k bytes, by rw [← List.append_assoc, ← start]; exact sent,
      _, .inr ⟨reference, bytes, k, request, few, rfl⟩, by simp; omega, rfl⟩

/-! ## The fragments -/

/-- `frames` are fragment responses that carry the bytes of `block` from `offset` to
    `reached`, in order and without gaps, `slice` bytes at most in each; the one that reaches
    the end of the block, and no other, says that it is the last. -/
inductive SentFragments (block : ByteArray) (slice : Nat) : (offset reached : Nat) → List ByteArray → Prop
  | nil (offset : Nat) : SentFragments block slice offset offset []
  | cons {offset next reached : Nat} {reference : UInt16} {bytes : ByteArray} {frames : List ByteArray} :
      offset < next → next = min block.size (offset + slice) →
      S7.encodeDownloadFragmentResponse reference (next == block.size) (block.extract offset next) = .ok bytes →
      SentFragments block slice next reached frames → SentFragments block slice offset reached (bytes :: frames)

theorem SentFragments.append {block : ByteArray} {slice offset next reached : Nat} {first more : List ByteArray}
    (h : SentFragments block slice offset next first) (rest : SentFragments block slice next reached more) :
    SentFragments block slice offset reached (first ++ more) := by
  induction h with
  | nil => exact rest
  | cons further to response _ ih => exact .cons further to response (ih rest)

/-- The PLC asked for every fragment of `block` from `offset` on, and got it. -/
inductive Delivered (blockType : S7.BlockType) (number : Nat) (block : ByteArray) (slice : Nat) :
    Nat → List Event → List Event → Prop
  | last {offset : Nat} {raw bytes : ByteArray} {job : S7.JobPdu} {log : List Event} :
      Asks S7.downloadFunction blockType number raw job → offset < block.size → block.size ≤ offset + slice →
      S7.encodeDownloadFragmentResponse job.reference true (block.extract offset block.size) = .ok bytes →
      Delivered blockType number block slice offset log (log ++ [.received raw] ++ [.sent bytes])
  | more {offset : Nat} {raw bytes : ByteArray} {job : S7.JobPdu} {log log' : List Event} :
      Asks S7.downloadFunction blockType number raw job → offset + slice < block.size →
      S7.encodeDownloadFragmentResponse job.reference false (block.extract offset (offset + slice)) = .ok bytes →
      Delivered blockType number block slice (offset + slice) (log ++ [.received raw] ++ [.sent bytes]) log' →
      Delivered blockType number block slice offset log log'

theorem last_iff {block : ByteArray} {state : Download.State block} {slice : Nat}
    (fragment : Download.Fragment block state slice) :
    (fragment.after.phase == .awaitingEnd) = (fragment.after.offset == block.size) := by
  rw [fragment.phase_eq]
  cases fragment.after.offset == block.size <;> rfl

theorem downloadFragments_ok {around : Surroundings} {blockType : S7.BlockType} {number : Nat} {block : ByteArray}
    {slice limit : Nat} {state after : Download.State block} {t t' : Trace}
    (h : downloadFragments (recordingLink around) blockType number block slice limit state t = .ok after t') :
    Delivered blockType number block slice state.offset t.log t'.log := by
  induction limit generalizing state t with
  | zero => cases h
  | succ limit ih =>
    unfold downloadFragments at h
    obtain ⟨job, t₁, received, h₁⟩ := run_bind_ok h
    clear h
    obtain ⟨raw, asks, log₁⟩ := receiveJob_ok received
    cases planned : Download.nextFragment block state slice with
    | none => rw [planned] at h₁; cases h₁
    | some fragment =>
      rw [planned] at h₁
      obtain ⟨response, t₂, made, h₂⟩ := run_bind_ok h₁
      obtain ⟨_, t₃, sent, h₃⟩ := run_bind_ok h₂
      clear h₁ h₂
      obtain ⟨encoded, same⟩ := orThrow_ok made
      clear made
      subst same
      have made := mapError_ok encoded
      clear encoded
      have log₃ := answer_ok sent
      rw [log₁] at log₃
      rw [last_iff, fragment.chunk_eq] at made
      rw [last_iff] at h₃
      have to := fragment.after_eq
      have further := fragment.progress
      split at h₃
      · rename_i last
        have last : fragment.after.offset = block.size := by simpa using last
        cases h₃
        rw [log₃]
        rw [last] at made to further
        exact .last asks further (by omega) (by simpa using made)
      · rename_i more
        have more : fragment.after.offset ≠ block.size := by simpa using more
        have next : fragment.after.offset = state.offset + slice := by omega
        have rest := ih h₃
        rw [log₃] at rest
        have flag : (fragment.after.offset == block.size) = false := by simpa using more
        rw [flag] at made
        rw [next] at rest made
        exact .more asks (by omega) made rest

theorem downloadFragments_offset {around : Surroundings} {blockType : S7.BlockType} {number : Nat} {block : ByteArray}
    {slice limit : Nat} {state : Download.State block} {first sent : List ByteArray} {failed : List ByteArray → Prop}
    (stop : ∀ reached frames, SentFragments block slice 0 reached frames → failed (first ++ frames))
    (so_far : SentFragments block slice 0 state.offset sent) :
    Emits (downloadFragments (recordingLink around) blockType number block slice limit state) (first ++ sent) failed
      fun _ now => ∃ frames, SentFragments block slice 0 block.size frames ∧ now = first ++ frames := by
  induction limit generalizing state sent with
  | zero => exact .throw (stop _ _ so_far)
  | succ limit ih =>
    unfold downloadFragments
    refine .bind (.silent (silent_receiveJob _ _ _) (stop _ _ so_far)) fun job now same => ?_
    subst same
    cases planned : Download.nextFragment block state slice with
    | none => exact .throw (stop _ _ so_far)
    | some fragment =>
      refine .bind (.orInvalid (stop _ _ so_far)) fun response now ⟨made, same⟩ => ?_
      subst same
      rw [last_iff, fragment.chunk_eq] at made
      have longer : SentFragments block slice 0 fragment.after.offset (sent ++ [response]) :=
        so_far.append (.cons fragment.progress fragment.after_eq made (.nil _))
      refine .bind (.answer (stop _ _ so_far) (by rw [List.append_assoc]; exact stop _ _ longer))
        fun _ now same => ?_
      subst same
      rw [last_iff, List.append_assoc]
      split
      · rename_i last
        have last : fragment.after.offset = block.size := by simpa using last
        exact .pure ⟨_, last ▸ longer, rfl⟩
      · exact ih longer

/-! ## The whole download -/

/-- What a download sent, by how far it came. `mc7Size` is what the block's header declares. -/
inductive DownloadSent (blockType : S7.BlockType) (number : Nat) (block : ByteArray) (times : Nat) :
    List ByteArray → Prop
  | asking {mc7Size : Nat} {first : List ByteArray} :
      Tried (requestDownloadService blockType number block.size mc7Size) times first →
      DownloadSent blockType number block times first
  | sending {mc7Size slice reached : Nat} {first fragments : List ByteArray} :
      Tried (requestDownloadService blockType number block.size mc7Size) times first → first ≠ [] →
      SentFragments block slice 0 reached fragments →
      DownloadSent blockType number block times (first ++ fragments)
  | ending {mc7Size slice : Nat} {first fragments insert : List ByteArray} {reference : UInt16} {ended : ByteArray} :
      Tried (requestDownloadService blockType number block.size mc7Size) times first → first ≠ [] →
      SentFragments block slice 0 block.size fragments → S7.encodeDownloadEndedResponse reference = .ok ended →
      Tried (insertBlockService blockType number) 1 insert →
      DownloadSent blockType number block times (first ++ fragments ++ [ended] ++ insert)

theorem insert_once (around : SessionSurroundings) (blockType : S7.BlockType) (number : Nat) :
    maxSends (insertBlockService blockType number) around.allow 0 = 1 := by
  unfold maxSends
  split <;> rfl

theorem download_emits (around : SessionSurroundings) (blockType : S7.BlockType) (number : Nat) (block : ByteArray)
    (retries : Nat) :
    Emits (download (recordingSession around) blockType number block retries) []
      (DownloadSent blockType number block (writeSends around.allow retries))
      fun _ => DownloadSent blockType number block (writeSends around.allow retries) := by
  have nothing : DownloadSent blockType number block (writeSends around.allow retries) [] :=
    .asking (mc7Size := 0) (.inl rfl)
  unfold download
  split
  · exact .throw nothing
  refine .bind (.orThrow nothing) fun header now ⟨_, same⟩ => ?_
  subst same
  split
  · exact .throw nothing
  have times : maxSends (requestDownloadService blockType number block.size header.1.toNat) around.allow retries =
      writeSends around.allow retries := by
    cases h : around.allow <;> rfl
  refine .bind (.run fun more tried => ?_) fun _ now ⟨first, tried, nonempty, same⟩ => ?_
  · rw [times] at tried; exact .asking tried
  rw [times] at tried
  rw [List.nil_append] at same
  rw [same]
  clear same
  have asked : DownloadSent blockType number block (writeSends around.allow retries) first := .asking tried
  refine .bind (.silent (fun t => ⟨[], (List.append_nil _).symm, rfl⟩) asked) fun pduLength now same => ?_
  rw [same]
  clear same
  split
  · exact .throw asked
  change Emits (do
    let transferred ← downloadFragments _ _ _ _ _ _ ⟨.awaitingFragment, 0, Nat.zero_le _⟩
    _) _ _ _
  refine .bind (ok := fun _ now => ∃ frames,
    SentFragments block (pduLength.toNat - fragmentOverhead) 0 block.size frames ∧ now = first ++ frames) ?_ ?_
  · have := downloadFragments_offset (around := around.toSurroundings) (blockType := blockType) (number := number)
      (limit := 65536) (state := { phase := .awaitingFragment, offset := 0, offset_le := Nat.zero_le _ })
      (slice := pduLength.toNat - fragmentOverhead) (first := first) (sent := [])
      (failed := DownloadSent blockType number block (writeSends around.allow retries))
      (fun reached frames fragments => .sending tried nonempty fragments) (.nil 0)
    rw [List.append_nil] at this
    exact this
  rintro transferred now ⟨fragments, all, rfl⟩
  have sent : DownloadSent blockType number block (writeSends around.allow retries) (first ++ fragments) :=
    .sending tried nonempty all
  refine .bind (.silent (silent_receiveJob _ _ _) sent) fun ended now same => ?_
  subst same
  cases Download.finish block transferred with
  | none => exact .throw sent
  | some _ =>
    refine .bind (.orInvalid sent) fun response now ⟨made, same⟩ => ?_
    subst same
    have finished : ∀ insert, Tried (insertBlockService blockType number) 1 insert →
        DownloadSent blockType number block (writeSends around.allow retries)
          (first ++ fragments ++ [response] ++ insert) := fun insert => .ending tried nonempty all made
    refine .bind (.answer sent (by simpa using finished [] (.inl rfl))) fun _ now same => ?_
    subst same
    intro t base start
    have last := Emits.run (around := around) (service := insertBlockService blockType number) (retries := 0)
      (failed := DownloadSent blockType number block (writeSends around.allow retries))
      (fun more once => finished more (insert_once around blockType number ▸ once)) t base start
    split at last
    · obtain ⟨now, log, more, once, -, rfl⟩ := last
      exact ⟨_, log, finished more (insert_once around blockType number ▸ once)⟩
    · exact last

/-- **A block is inserted only after the PLC has all of it.** However a download ends, it
    sent the request, then the block from its start without gaps, then the answer to the
    PLC's end of the download, then the insertion once, or only the first of these. -/
theorem download_sends (around : SessionSurroundings) (blockType : S7.BlockType) (number : Nat) (block : ByteArray)
    (retries : Nat) (t : Trace) :
    ∃ frames, DownloadSent blockType number block (writeSends around.allow retries) frames ∧
      sends (after (download (recordingSession around) blockType number block retries t)).log =
        sends t.log ++ frames := by
  have emits := download_emits around blockType number block retries t (sends t.log) (List.append_nil _).symm
  cases h : download (recordingSession around) blockType number block retries t with
  | ok value t' => rw [h] at emits; obtain ⟨now, log, holds⟩ := emits; exact ⟨now, holds, log⟩
  | error error t' => rw [h] at emits; obtain ⟨now, log, holds⟩ := emits; exact ⟨now, holds, log⟩

/-- **A download that succeeds delivered the whole block.** The PLC accepted the request,
    asked for every fragment of this block in turn, said that the download is over, and
    confirmed that the block is inserted. -/
theorem download_ok {around : SessionSurroundings} {blockType : S7.BlockType} {number : Nat} {block : ByteArray}
    {retries : Nat} {t t' : Trace}
    (h : download (recordingSession around) blockType number block retries t = .ok () t') :
    ∃ mc7Size slice log₁ log₂ raw job ended,
      Served (requestDownloadService blockType number block.size mc7Size) around.maxStale
        (maxSends (requestDownloadService blockType number block.size mc7Size) around.allow retries) () t.log log₁ ∧
      Delivered blockType number block slice 0 log₁ log₂ ∧
      Asks S7.downloadEndedFunction blockType number raw job ∧
      S7.encodeDownloadEndedResponse job.reference = .ok ended ∧
      Served (insertBlockService blockType number) around.maxStale 1 ()
        (log₂ ++ [.received raw] ++ [.sent ended]) t'.log := by
  unfold download at h
  split at h
  · cases h
  obtain ⟨header, t₁, read, h₁⟩ := run_bind_ok h
  clear h
  obtain ⟨-, rfl⟩ := orMalformed_ok read
  split at h₁
  · cases h₁
  obtain ⟨_, t₂, begun, h₂⟩ := run_bind_ok h₁
  obtain ⟨pduLength, t₃, negotiated, h₃⟩ := run_bind_ok h₂
  clear h₁ h₂
  cases negotiated
  split at h₃
  · cases h₃
  obtain ⟨transferred, t₄, fragments, h₄⟩ := run_bind_ok h₃
  obtain ⟨job, t₅, received, h₅⟩ := run_bind_ok h₄
  clear h₃ h₄
  obtain ⟨raw, asks, log₅⟩ := receiveJob_ok received
  cases finished : Download.finish block transferred with
  | none => rw [finished] at h₅; cases h₅
  | some done =>
    rw [finished] at h₅
    obtain ⟨ended, t₆, made, h₆⟩ := run_bind_ok h₅
    obtain ⟨_, t₇, sent, h₇⟩ := run_bind_ok h₆
    clear h₅ h₆
    obtain ⟨encoded, same⟩ := orThrow_ok made
    subst same
    have log₇ := answer_ok sent
    have inserted := run_once h₇
    rw [log₇, log₅] at inserted
    exact ⟨_, _, _, _, raw, job, ended, run_ok begun, downloadFragments_ok fragments, asks, mapError_ok encoded, inserted⟩

end LeanS7.Exchange
