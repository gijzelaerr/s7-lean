# Proof coverage

What s7-lean proves and what it does not, in a form CI checks. The
[completeness contract](COMPLETENESS.md) says which features the client offers and how far
each is verified; this file tracks the proof gaps, so that they can only shrink. The
[coverage plan](plans/coverage.md) orders the work.

`lake exe s7-lean-axioms` prints the codec coverage and fails when:

- a codec (a definition whose name starts with `decode`, `encode` or `parse`, outside the
  conformance-corpus generator `LeanS7.Conformance`) appears in the statement of no project
  theorem and is not listed below;
- a codec listed below now appears in a theorem: take it off the list;
- a name listed below is not a definition.

"Appears in a theorem" is a floor, not a guarantee: a decoder must still have the
round-trip and canonical-form (or leniency, or lossy) theorems the repository's rules ask
for. The list below is the work left at that floor.

## Codecs without a theorem

None: every codec is stated in a theorem.

## Trust boundaries

What is not proved, by design or for now, and the evidence that stands in for a proof.

| Boundary | Modules | Evidence instead |
| --- | --- | --- |
| The client's IO beyond its operations, its exchange and its connection setup: the sockets and their timeouts | `Client`, `Transport` | `IOPlan` proves the area and multi-item chunk loops, the multi-item batching loop and the retry loop on a recording exchange, `ConnectSetupAssurance` proves the connection setup on arbitrary sockets, `FramingAssurance` how received bytes are cut into messages on arbitrary streams, `ExchangeAssurance` proves the exchange itself for every fault and every incoming PDU, `AreaTransferAssurance` whole area reads and writes on top of it, `MultiTransferAssurance` multi-item reads and writes, `ServiceTransferAssurance` the USER_DATA, control and upload operations, `DownloadTransferAssurance` the block download, and every client loop (SZL, USER_DATA, upload and download fragments included) is total; everything else reads controller bytes only through the proved decoders; `integration/run.py`, the scripted peers and runs on real controllers |
| Lean's concurrency runtime | `Client.serialized` | `Serialization.started_in_order`, `Serialization.running_unique` and `Serialization.progress` prove the order of concurrent calls for every interleaving of the steps of a model (`SerializationAssurance`) that shares `Gate` with the client. Assumed are that `IO.Ref.modifyGet` is atomic and that a task bound to a promise starts only when the promise is resolved. A runtime check in `Client.serialized` and `integration/concurrency.py` stand behind them |
| Controller behaviour | Counter/timer addressing, SZL field meaning, service availability | The captures and hardware runs cited in COMPLETENESS.md (gate H1) |
| TCP and sockets | Lean's `Std.Async.TCP` | Out of this repository's scope; deadline and close behaviour are tested (gate H2) |
