import LeanS7.AreaTransfer
import LeanS7.BatchPlan

/-!
Reading and writing several items with `Exchange.call`: as many items per request as the PDU
length allows (`BatchPlan`), and an item that is too large for one request alone, in chunks.
Written over a `Session`, so that `Client` runs it on a socket and `MultiTransferAssurance`
runs the same definitions on a recording one.
-/

namespace LeanS7.Exchange

/-- Read all `ranges` in one request; each item has its own result. -/
def readManyService (ranges : Array S7.MemoryRange) : Service (Array S7.ReadItemResult) where
  request reference := S7.encodeAreaReadMany reference ranges
  interpret := S7.decodeResponse
  reply reference := S7.decodeAreaReadMany reference ranges
  safety := .readOnly

/-- Write all `items` in one request; each item has its own result. -/
def writeManyService (items : Array S7.WriteItem) : Service (Array S7.WriteItemResult) where
  request reference := S7.encodeAreaWriteMany reference items
  interpret := S7.decodeResponse
  reply reference := S7.decodeAreaWriteMany reference items.size
  safety := .potentiallyMutating

/-- What a client records about the multi-item writes it sends. -/
structure ManyNotes (m : Type → Type) where
  sending : Array S7.WriteItem → (firstItemIndex chunkByteOffset : Nat) → m Unit
  replaying : m Unit
  acknowledged : Array S7.WriteItemResult → m Unit

section
variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m] {κ : Type}

/-- The result of a request for one item. -/
def onlyResult {α : Type} (results : Array α) : m α :=
  match results[0]? with
  | some result => pure result
  | none => throw <| ClientError.protocol "singleton multi-item reply omitted its result"

def readBatch (session : Session m κ) (ranges : List S7.MemoryRange) (retries : Nat) :
    m (Array S7.ReadItemResult) :=
  call session (readManyService ranges.toArray) retries (pure ()) (pure ())

/-- Read one item alone, in chunks that fit the PDU length, up to the first the PLC refuses. -/
def readAlone (session : Session m κ) (pduLength : Nat) (range : S7.MemoryRange) (retries : Nat) :
    m S7.ReadItemResult :=
  let maximum := MultiValidation.readMaximum pduLength range.area
  if maximum = 0 then throw <| ClientError.invalidInput "negotiated PDU cannot hold a multi-read item"
  else IOPlan.readChunksLoop (fun chunk retries => do onlyResult (← readBatch session [chunk] retries))
    (MultiValidation.chunkRanges range (Chunking.counts range.count maximum)) ByteArray.empty retries

/-- Read every range, in order. -/
def readMany (session : Session m κ) (ranges : List S7.MemoryRange) (retries : Nat) :
    m (Array S7.ReadItemResult) :=
  IOPlan.batchLoop (do pure (← session.pduLength).toNat)
    (fun pduLength pending =>
      let plan := planReadBatch pduLength pending
      ⟨(plan.selected, plan.remaining), plan.partition⟩)
    (fun pduLength range retries _ => readAlone session pduLength range retries)
    (fun batch retries _ => readBatch session batch retries)
    ranges #[] retries

/-- Write `items` in one request and note their results. -/
def writeBatch (session : Session m κ) (notes : ManyNotes m) (items : List S7.WriteItem)
    (retries firstItemIndex chunkByteOffset : Nat) : m (Array S7.WriteItemResult) := do
  let results ← call session (writeManyService items.toArray) retries
    (notes.sending items.toArray firstItemIndex chunkByteOffset) notes.replaying
  notes.acknowledged results
  pure results

/-- Write one item alone, in chunks that fit the PDU length, up to the first the PLC refuses. -/
def writeAlone (session : Session m κ) (notes : ManyNotes m) (pduLength : Nat) (item : S7.WriteItem)
    (retries itemIndex : Nat) : m S7.WriteItemResult :=
  let maximum := MultiValidation.writeMaximum pduLength item.range.area
  if maximum = 0 then throw <| ClientError.invalidInput "negotiated PDU cannot hold a multi-write item"
  else IOPlan.writeChunksLoop
    (fun chunk retries chunkByteOffset => do
      onlyResult (← writeBatch session notes [chunk] retries itemIndex chunkByteOffset))
    item 0 (Chunking.counts item.range.count maximum) retries

/-- Write every item, in order. -/
def writeMany (session : Session m κ) (notes : ManyNotes m) (items : List S7.WriteItem) (retries : Nat) :
    m (Array S7.WriteItemResult) :=
  IOPlan.batchLoop (do pure (← session.pduLength).toNat)
    (fun pduLength pending =>
      let plan := planWriteBatch pduLength pending
      ⟨(plan.selected, plan.remaining), plan.partition⟩)
    (fun pduLength item retries done => writeAlone session notes pduLength item retries done)
    (fun batch retries done => writeBatch session notes batch retries done 0)
    items #[] retries

end

end LeanS7.Exchange
