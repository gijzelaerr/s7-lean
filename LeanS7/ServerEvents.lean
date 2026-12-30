import LeanS7.ServerSession

/-!
# Server events, areas and settings

What an application sees of python-snap7's server (`snap7/server/__init__.py`) beside its replies:
the events it reports (`_emit_event`, `pick_event`, `clear_events`, `event_text`), the areas it
registers and locks (`register_area`, `unregister_area`, `lock_area`, `unlock_area`), its CPU state
and parameters, and how many clients it takes.

`pduEvents` are the events of one PDU and `sessionEvents` those of one client's connection, for the
bytes `session` answers. The time in an event and the callbacks are not modelled.
-/

namespace LeanS7.Server

open LeanS7.Partner (be16 val16)

/-! ## Events -/

/-- An event without its time: the code and the four parameters, 16 bits each. -/
structure Event where
  code : Nat
  area : Nat := 0
  index : Nat := 0
  start : Nat := 0
  size : Nat := 0
  deriving DecidableEq, Repr

def evServerStarted : Nat := 0x00000001
def evServerStopped : Nat := 0x00000002
def evListenerCannotStart : Nat := 0x00000004
def evClientAdded : Nat := 0x00000008
def evClientNoRoom : Nat := 0x00000020
def evClientException : Nat := 0x00000040
def evClientDisconnected : Nat := 0x00000080
def evDataRead : Nat := 0x00020000
def evDataWrite : Nat := 0x00040000

/-- `_event_area`: the server area number of a wire area code. -/
def eventArea (code : UInt8) : Nat :=
  if code = 0x81 then 0 else if code = 0x82 then 1 else if code = 0x83 then 2
  else if code = 0x1C then 3 else if code = 0x1D then 4 else 5

def dataEvent (code : Nat) (spec : Spec) (size : Nat) : Event :=
  { code, area := eventArea spec.area, index := spec.db, start := spec.start % 65536, size := size % 65536 }

/-- `_event_sender`: the client's IPv4 address as the signed 32-bit number an event holds. -/
def eventSender (a b c d : UInt8) : Int :=
  let n := a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat
  if n < 2147483648 then n else (n : Int) - 4294967296

/-- `event_text`. -/
def eventText (code : Nat) : String :=
  match [(evServerStarted, "Server started"), (evServerStopped, "Server stopped"),
      (evListenerCannotStart, "Listener cannot start"), (evClientAdded, "Client connected"),
      (evClientNoRoom, "Client rejected: no room"), (evClientException, "Client exception"),
      (evClientDisconnected, "Client disconnected"), (evDataRead, "Read operation completed"),
      (evDataWrite, "Write operation completed")].lookup code with
  | some text => text
  | none =>
    let digits := Nat.toDigits 16 code
    "Event code: 0x" ++ String.ofList (List.replicate (6 - digits.length) '0' ++ digits)

/-! ## The events of a request -/

/-- The events of a multi-item read: one for each item read, up to one whose reply cannot be
    written, which ends the request. -/
def readItemsEvents (m : Memory) : List Spec → List Event
  | [] => []
  | s :: rest =>
    let n := byteCount s.wordLen s.count
    let (rc, data) := readArea m s.area s.db s.start n
    if rc ≠ 0xFF then readItemsEvents m rest
    else if s.wordLen ≠ 0x01 ∧ data.length * 8 > 65535 then []
    else dataEvent evDataRead s n :: readItemsEvents m rest

def readEvents (m : Memory) (r : Request) : List Event :=
  let p := r.parameters
  if p.length ≥ 14 ∧ (p.getD 1 0).toNat > 1 then
    readItemsEvents m ((specChunks (p.getD 1 0).toNat (p.drop 2)).filterMap parseSpec)
  else
    match (if p.length ≥ 14 then parseSpec ((p.drop 2).take 12) else none) with
    | none => []
    | some s => readItemsEvents m [s]

/-- The event of one written item, when it was. -/
def writeEvent (spec : Spec) (rc : UInt8) (size : Nat) : List Event :=
  if rc = 0xFF then [dataEvent evDataWrite spec size] else []

/-- The bytes the data section gives the item at `offset`. -/
def itemSize (dataSec : List UInt8) (offset : Nat) : Nat :=
  let ts := dataSec.getD (offset + 1) 0
  let len := val16 (dataSec.getD (offset + 2) 0) (dataSec.getD (offset + 3) 0)
  if [0x03, 0x07, 0x09].contains ts then len else len / 8

def writeItemsEvents (dataSec : List UInt8) : Memory → Nat → List Spec → List Event
  | _, _, [] => []
  | m, offset, s :: rest =>
    let (rc, m', next) := writeItemAt m s dataSec offset rest.isEmpty
    writeEvent s rc (itemSize dataSec offset) ++ writeItemsEvents dataSec m' next rest

def writeEvents (m : Memory) (r : Request) : List Event :=
  let p := r.parameters
  if p.length ≥ 14 ∧ (p.getD 1 0).toNat > 1 then
    writeItemsEvents r.data m 0 ((specChunks (p.getD 1 0).toNat (p.drop 2)).map fun c => (parseSpec c).getD defaultSpec)
  else
    match (if p.length ≥ 14 then parseSpec ((p.drop 2).take 12) else none) with
    | none => []
    | some spec =>
      let w := sectionData r.data
      if w = [] then [] else
      writeEvent spec (if spec.wordLen = 0x01 then writeBit m spec.area spec.db spec.start spec.bit w
        else writeItem m spec.area spec.db spec.start w).1 w.length

/-- The events `_process_request` reports for one PDU: only reads and writes have any. -/
def pduEvents (s : State) (pdu : List UInt8) : List Event :=
  if pdu.getD 1 0 = 0x03 ∧ pdu.length ≥ 2 then [] else
  match parseRequest pdu with
  | none => []
  | some r =>
    if s.download.isSome ∨ r.pduType = 0x07 then []
    else match r.parameters with
      | f :: _ => if f = 0x04 then readEvents s.mem r else if f = 0x05 then writeEvents s.mem r else []
      | [] => []

/-! ## The events of a connection -/

/-- Whether `receive_data` ends in an error that is reported: a broken or oversized frame, not the
    end of the stream or a disconnect request. -/
def breaks : Nat → Nat → List UInt8 → Bool
  | 0, _, _ => false
  | fuel + 1, size, v :: _ :: l1 :: l2 :: rest =>
    if v ≠ 3 ∨ val16 l1 l2 ≤ 4 then true
    else if rest.length < val16 l1 l2 - 4 then false
    else match rest.take (val16 l1 l2 - 4) with
      | _ :: t :: eot :: fragment =>
        if t = 0x80 then false
        else if t ≠ 0xF0 ∨ size + fragment.length > maxReassembled then true
        else if eot &&& 0x80 ≠ 0 then false
        else breaks fuel (size + fragment.length) (rest.drop (val16 l1 l2 - 4))
      | _ => true
  | _ + 1, _, _ => false

def loopEvents (now : Clock) (iso : Iso) : Nat → State → List UInt8 → List Event
  | 0, _, _ => []
  | fuel + 1, s, stream =>
    match receive iso (stream.length + 1) [] stream with
    | .error _ => if breaks (stream.length + 1) 0 stream then [{ code := evClientException }] else []
    | .ok (pdu, rest) =>
      let (frames, s') := serve now s pdu
      pduEvents s pdu ++
        if (sendAll frames).2 then loopEvents now iso fuel s' rest else [{ code := evClientException }]

/-- The events of one client that is taken, from connected to disconnected, for the bytes it
    sends. -/
def sessionEvents (now : Clock) (s : State) (stream : List UInt8) : List Event :=
  { code := evClientAdded } ::
    (match accept stream with
     | none => []
     | some (_, iso, rest) => loopEvents now iso (rest.length + 1) s rest) ++ [{ code := evClientDisconnected }]

/-! ## The event queue -/

def queueCapacity : Nat := 1024

/-- `_emit_event`: a full queue loses its oldest event. -/
def enqueue (capacity : Nat) (queue : List α) (e : α) : List α :=
  if queue.length < capacity then queue ++ [e] else queue.drop 1 ++ [e]

/-- `pick_event`: the oldest event, if there is one. -/
def pick : List α → Option α × List α
  | [] => (none, [])
  | e :: rest => (some e, rest)

/-- **The queue holds the latest events, in order**, as many as fit. -/
theorem enqueue_all (capacity : Nat) (hc : 0 < capacity) (events : List α) :
    events.foldl (enqueue capacity) [] = events.drop (events.length - capacity) := by
  suffices ∀ (es done : List α), es.foldl (enqueue capacity) (done.drop (done.length - capacity)) =
      (done ++ es).drop ((done ++ es).length - capacity) by
    simpa using this events []
  intro es
  induction es with
  | nil => intro done; simp
  | cons e es ih =>
    intro done
    have : enqueue capacity (done.drop (done.length - capacity)) e =
        (done ++ [e]).drop ((done ++ [e]).length - capacity) := by
      unfold enqueue
      simp only [List.length_drop, List.length_append, List.length_cons, List.length_nil, List.drop_drop]
      by_cases h : done.length < capacity
      · have h1 : done.length - (done.length - capacity) < capacity := by omega
        have h2 : done.length + (0 + 1) - capacity = 0 := by omega
        have h3 : done.length - capacity = 0 := by omega
        rw [ite_eq_left h1, h2, h3]
        rfl
      · have h1 : ¬ done.length - (done.length - capacity) < capacity := by omega
        rw [ite_eq_right h1, List.drop_append_of_le_length (by omega)]
        congr 2
        omega
    rw [List.foldl_cons, this, ih (done ++ [e])]
    simp

/-! ## Areas -/

/-- An area by wire code and index. -/
abbrev Key := UInt8 × Nat

/-- The registered areas and which of them are locked. -/
structure Areas where
  memory : Memory
  locked : List Key := []

/-- `register_area`: an area registered again keeps its place, with new bytes and unlocked. -/
def Areas.register (s : Areas) (a : Area) : Areas :=
  { memory := if (lookup s.memory a.code a.index).isSome then
      s.memory.map fun x => if x.code = a.code ∧ x.index = a.index then a else x
    else s.memory ++ [a]
    locked := s.locked.filter (· ≠ (a.code, a.index)) }

/-- `unregister_area`. -/
def Areas.unregister (s : Areas) (key : Key) : Areas :=
  { memory := s.memory.filter fun x => ¬ (x.code = key.1 ∧ x.index = key.2)
    locked := s.locked.filter (· ≠ key) }

inductive LockResult where
  | locked
  /-- The area is locked already: `lock_area` waits, as a request to the area does. -/
  | waits
  | notRegistered
  deriving DecidableEq, Repr

/-- `lock_area`. -/
def Areas.lock (s : Areas) (key : Key) : LockResult × Areas :=
  if (lookup s.memory key.1 key.2).isNone then (.notRegistered, s)
  else if key ∈ s.locked then (.waits, s)
  else (.locked, { s with locked := key :: s.locked })

/-- `unlock_area`: an area that is not locked, or not registered, is no error. -/
def Areas.unlock (s : Areas) (key : Key) : Areas := { s with locked := s.locked.filter (· ≠ key) }

theorem lookup_append (m : Memory) (a : Area) (code : UInt8) (index : Nat) :
    lookup (m ++ [a]) code index = (lookup m code index).or
      (if a.code = code ∧ a.index = index then some a else none) := by
  by_cases h : a.code = code ∧ a.index = index <;> simp [lookup, List.find?_append, h]

theorem lookup_replace (a : Area) (code : UInt8) (index : Nat) : ∀ m : Memory,
    lookup (m.map fun x => if x.code = a.code ∧ x.index = a.index then a else x) code index =
      if a.code = code ∧ a.index = index then (lookup m code index).map fun _ => a else lookup m code index
  | [] => by simp [lookup]
  | x :: xs => by
    have ih := lookup_replace a code index xs
    simp only [lookup, List.map_cons, List.find?_cons] at ih ⊢
    by_cases hx : x.code = a.code ∧ x.index = a.index
    · by_cases h : a.code = code ∧ a.index = index
      · have hxk : x.code = code ∧ x.index = index := ⟨hx.1.trans h.1, hx.2.trans h.2⟩
        simp [hx, h]
      · simp only [hx, and_self, ite_true, h, ite_false, decide_false] at ih ⊢
        exact ih
    · by_cases hxk : x.code = code ∧ x.index = index
      · have h : ¬ (a.code = code ∧ a.index = index) := fun h => hx ⟨hxk.1.trans h.1.symm, hxk.2.trans h.2.symm⟩
        rw [ite_eq_right hx, ite_eq_right h, decide_eq_true hxk]
      · simp only [hx, ite_false, hxk, decide_false] at ih ⊢
        exact ih

/-- **A registered area is served with the bytes given**, and the others as before. -/
theorem lookup_register (s : Areas) (a : Area) (code : UInt8) (index : Nat) :
    lookup (s.register a).memory code index =
      if a.code = code ∧ a.index = index then some a else lookup s.memory code index := by
  unfold Areas.register
  by_cases hr : (lookup s.memory a.code a.index).isSome
  · simp only [hr, ite_true, lookup_replace]
    by_cases h : a.code = code ∧ a.index = index
    · obtain ⟨h1, h2⟩ := h
      subst h1 h2
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hr
      simp [hx]
    · simp [h]
  · simp only [hr, Bool.false_eq_true, ite_false, lookup_append]
    by_cases h : a.code = code ∧ a.index = index
    · obtain ⟨h1, h2⟩ := h
      subst h1 h2
      simp [Option.not_isSome_iff_eq_none.mp hr]
    · simp [h]

/-- An area that is not registered any more is not served; the others are as before. -/
theorem lookup_unregister (s : Areas) (key : Key) (code : UInt8) (index : Nat) :
    lookup (s.unregister key).memory code index =
      if key = (code, index) then none else lookup s.memory code index := by
  unfold Areas.unregister lookup
  rw [List.find?_filter]
  by_cases h : key = (code, index)
  · subst h
    rw [ite_eq_left rfl, List.find?_eq_none]
    intro x _
    by_cases h1 : x.code = code <;> by_cases h2 : x.index = index <;> simp [h1, h2]
  · rw [ite_eq_right h]
    congr 1
    funext x
    by_cases hx : x.code = code ∧ x.index = index
    · have : ¬ (x.code = key.1 ∧ x.index = key.2) := fun e =>
        h (Prod.ext (e.1.symm.trans hx.1) (e.2.symm.trans hx.2))
      simp only [this, not_false_eq_true, decide_true]
      simp
    · simp [hx]

/-- A second lock waits until the area is unlocked, registered again or unregistered. -/
theorem lock_lock (s s' : Areas) (key : Key) (h : s.lock key = (.locked, s')) :
    (s'.lock key).1 = .waits ∧ ((s'.unlock key).lock key).1 = .locked := by
  unfold Areas.lock at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i h1 h2
      cases h
      simp [Areas.lock, Areas.unlock, h1]

/-- Locking one area keeps no other one waiting. -/
theorem lock_other (s : Areas) (key other : Key) (h : other ≠ key) :
    ((s.lock key).2.lock other).1 = (s.lock other).1 := by
  unfold Areas.lock
  repeat' split
  all_goals simp_all

/-! ## Settings and clients -/

/-- `set_cpu_status`: unknown, stop or run. -/
def setCpuStatus (status : Int) : Option UInt8 :=
  if status = 0 then some 0 else if status = 4 then some 4 else if status = 8 then some 8 else none

structure Settings where
  port : Int := 102
  maxClients : Int := 64
  deriving DecidableEq, Repr

/-- `set_param`: only the port (1) and the number of clients (11), at least one, are kept. -/
def Settings.set (s : Settings) (parameter : Nat) (value : Int) : Option Settings :=
  if parameter = 1 then some { s with port := value }
  else if parameter = 11 then if value < 1 then none else some { s with maxClients := value }
  else some s

/-- `get_param`: `none` for a parameter of the client. -/
def Settings.get (s : Settings) (parameter : Nat) : Option Int :=
  if parameter ∈ [2, 3, 4, 5, 7, 8, 9, 10] then none
  else if parameter = 1 then some s.port
  else if parameter = 6 then some 100
  else if parameter = 11 then some s.maxClients
  else some 0

/-- What `set_param` keeps is what `get_param` gives. -/
theorem settings_get_set (s s' : Settings) (parameter : Nat) (value : Int) (hp : parameter = 1 ∨ parameter = 11)
    (h : s.set parameter value = some s') : s'.get parameter = some value := by
  unfold Settings.set at h
  rcases hp with rfl | rfl
  · simp only [ite_true] at h; cases h; rfl
  · simp only [show ¬ (11 = 1) by decide, ite_false, ite_true] at h
    split at h <;> cases h
    rfl

/-- A client arrives at a server that has `count`: the event reported, and the count after. -/
def arrive (maxClients count : Nat) : Event × Nat :=
  if maxClients ≤ count then ({ code := evClientNoRoom }, count) else ({ code := evClientAdded }, count + 1)

/-- A client that was taken leaves. -/
def leave (count : Nat) : Nat := count - 1

/-- However clients come and go, there are never more than allowed. -/
theorem clients_bounded (maxClients : Nat) (arrivals : List Bool) :
    arrivals.foldl (fun count arrives => if arrives then (arrive maxClients count).2 else leave count) 0 ≤ maxClients := by
  suffices ∀ (l : List Bool) (count : Nat), count ≤ maxClients →
      l.foldl (fun count arrives => if arrives then (arrive maxClients count).2 else leave count) count ≤ maxClients from
    this arrivals 0 (Nat.zero_le _)
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons a l ih =>
    intro count h
    refine ih _ ?_
    cases a
    · exact Nat.le_trans (Nat.sub_le _ _) h
    · simp only [ite_true, arrive]
      split
      · exact h
      · rename_i hc
        exact Nat.lt_of_not_le hc

/-! ## Every write is reported -/

theorem writeItem_quiet {m : Memory} {code : UInt8} {index start : Nat} {w : List UInt8}
    (h : (writeItem m code index start w).1 ≠ 0xFF) : (writeItem m code index start w).2 = m := by
  unfold writeItem at h ⊢
  repeat' split
  all_goals simp_all

theorem writeBit_quiet {m : Memory} {code : UInt8} {index start bit : Nat} {w : List UInt8}
    (h : (writeBit m code index start bit w).1 ≠ 0xFF) : (writeBit m code index start bit w).2 = m := by
  unfold writeBit at h ⊢
  repeat' split
  all_goals simp_all

theorem writeItemAt_quiet {m : Memory} {spec : Spec} {dataSec : List UInt8} {offset : Nat} {last : Bool}
    (h : (writeItemAt m spec dataSec offset last).1 ≠ 0xFF) : (writeItemAt m spec dataSec offset last).2.1 = m := by
  unfold writeItemAt at h ⊢
  dsimp only at h ⊢
  by_cases h1 : offset + 4 > dataSec.length
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1] at h ⊢
    generalize (if [0x03, 0x07, 0x09].contains (dataSec.getD (offset + 1) 0) then
      val16 (dataSec.getD (offset + 2) 0) (dataSec.getD (offset + 3) 0)
      else val16 (dataSec.getD (offset + 2) 0) (dataSec.getD (offset + 3) 0) / 8) = n at h ⊢
    by_cases h2 : ((dataSec.drop (offset + 4)).take n).length ≠ n
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2] at h ⊢
      by_cases h3 : spec.wordLen = 0x01
      · simp only [h3, ite_true] at h ⊢
        exact writeBit_quiet h
      · simp only [h3, ite_false] at h ⊢
        exact writeItem_quiet h

/-- One event for each item a multi-item write reports as written. -/
theorem writeItemsEvents_length (dataSec : List UInt8) : ∀ (specs : List Spec) (m : Memory) (offset : Nat),
    (writeItemsEvents dataSec m offset specs).length =
      (writeItems dataSec m offset specs).1.countP (· = 0xFF)
  | [], _, _ => rfl
  | s :: rest, m, offset => by
    have ih := writeItemsEvents_length dataSec rest (writeItemAt m s dataSec offset rest.isEmpty).2.1
      (writeItemAt m s dataSec offset rest.isEmpty).2.2
    simp only [writeItemsEvents, writeItems, List.length_append, ih, writeEvent, List.countP_cons]
    by_cases h : (writeItemAt m s dataSec offset rest.isEmpty).1 = 0xFF <;> simp [h, Nat.add_comm]

theorem writeItems_quiet (dataSec : List UInt8) : ∀ (specs : List Spec) (m : Memory) (offset : Nat),
    writeItemsEvents dataSec m offset specs = [] → (writeItems dataSec m offset specs).2 = m
  | [], _, _, _ => rfl
  | s :: rest, m, offset, h => by
    simp only [writeItemsEvents, List.append_eq_nil_iff] at h
    have hrc : (writeItemAt m s dataSec offset rest.isEmpty).1 ≠ 0xFF := by
      intro e
      simp [writeEvent, e] at h
    have ih := writeItems_quiet dataSec rest _ _ h.2
    simp only [writeItems, ih]
    exact writeItemAt_quiet hrc

theorem handleWrite_quiet {m : Memory} {r : Request} (h : writeEvents m r = []) : (handleWrite m r).2 = m := by
  unfold writeEvents at h
  unfold handleWrite
  dsimp only at h ⊢
  split
  · rename_i h1
    rw [ite_eq_left h1] at h
    exact writeItems_quiet _ _ _ _ h
  · rename_i h1
    rw [ite_eq_right h1] at h
    split
    · rfl
    · rename_i spec hs
      simp only [hs] at h
      split
      · rfl
      · rename_i hw
        rw [ite_eq_right hw] at h
        have quiet : ∀ rc size, writeEvent spec rc size = [] → rc ≠ 0xFF := by
          intro rc size he hrc
          simp [writeEvent, hrc] at he
        by_cases hb : spec.wordLen = 0x01
        · simp only [hb, ite_true] at h ⊢
          exact writeBit_quiet (quiet _ _ h)
        · simp only [hb, ite_false] at h ⊢
          exact writeItem_quiet (quiet _ _ h)

/-- **A client's request changes no area without a write event**: outside a block download, a PDU
    that reports nothing leaves every area as it was. -/
theorem handle_quiet (now : Clock) (s : State) (pdu : List UInt8) (hp : pdu.getD 1 0 ≠ 0x03)
    (h : pduEvents s pdu = []) : (handle now s pdu).2.mem = s.mem := by
  unfold pduEvents at h
  unfold handle
  have h0 : ¬ (pdu.getD 1 0 = 0x03 ∧ pdu.length ≥ 2) := fun e => hp e.1
  rw [ite_eq_right h0] at h ⊢
  cases hr : parseRequest pdu with
  | none => rfl
  | some r =>
    simp only [hr] at h ⊢
    by_cases hd : s.download.isSome
    · simp [hd]
    · by_cases ht : r.pduType = 0x07
      · simp [hd, ht]
      · simp only [hd, ht, Bool.false_eq_true, or_self, ite_false] at h ⊢
        cases hps : r.parameters with
        | nil => rfl
        | cons f ps =>
          simp only [hps] at h ⊢
          have up1 : (startUpload s r.sequence (f :: ps)).2.mem = s.mem := by
            unfold startUpload; repeat' first | rfl | split | dsimp only
          have up2 : (upload s r.sequence (f :: ps)).2.mem = s.mem := by
            unfold upload; repeat' first | rfl | split | dsimp only
          have up3 : (endUpload s r.sequence (f :: ps)).2.mem = s.mem := by
            unfold endUpload; repeat' first | rfl | split | dsimp only
          have down : (requestDownload s r.sequence (f :: ps) r.data).2.mem = s.mem := by
            unfold requestDownload; repeat' first | rfl | split | dsimp only
          by_cases h5 : f = 0x05
          · subst h5
            exact handleWrite_quiet h
          · repeat' split
            all_goals first
              | rfl
              | exact up1
              | exact up2
              | exact up3
              | exact down
              | contradiction

end LeanS7.Server
