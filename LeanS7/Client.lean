import LeanS7.Transport
import LeanS7.ClientError
import LeanS7.Advanced
import LeanS7.Value
import LeanS7.Chunking
import LeanS7.MultiValidation
import LeanS7.IOPlan
import LeanS7.Exchange
import LeanS7.AreaTransfer
import LeanS7.MultiTransfer
import LeanS7.Download
import LeanS7.Upload
import LeanS7.UserDataAssembly
import LeanS7.Lifecycle
import LeanS7.Correlation
import LeanS7.RetryPolicy
import LeanS7.WriteProgress
import LeanS7.Diagnostic
import LeanS7.TagValue

namespace LeanS7

open Std.Net

structure ClientConfig where
  endpoint : Transport.Endpoint
  port : UInt16 := 102
  rack : Nat := 0
  slot : Nat := 2
  localTsap : UInt16 := 0x0100
  remoteTsap : Option UInt16 := none
  destinationReference : UInt16 := 0
  sourceReference : UInt16 := 1
  classOption : UInt8 := 0
  tpduSizeExponent : UInt8 := 0x0a
  /-- Total DNS, TCP candidate fallback, COTP, and S7 setup budget. -/
  connectTimeoutMs : Option Nat := some 5000
  operationTimeoutMs : Option Nat := some 5000
  /-- Whole chunked read/write, multi-item, download, upload, SZL, and segmented
      USER_DATA receive budget, starting after
      the request enters the serialization gate. Does not cancel sends/connects. -/
  transferReceiveTimeoutMs : Option Nat := some 30000
  reconnectRetries : Nat := 0
  /-- Explicitly accept duplicate side effects after a lost acknowledgement.
      Applies to writes, CPU/security/clock control, transfers, and raw PDUs. -/
  allowPotentiallyMutatingRetries : Bool := false
  maxStaleResponses : Nat := 4
  /-- First post-handshake PDU reference. Primarily useful for deterministic
      wraparound and peer-correlation testing. -/
  initialRequestReference : UInt16 := 2
  /-- Connect through a routing gateway (`endpoint`) to this target on another S7 subnet;
      the request carries it in extended TSAPs (`Routing`). Not tried on a routing CPU yet. -/
  route : Option Routing.Target := none

structure Client where
  private connection : IO.Ref (Option Transport.Connection)
  /-- Promise-chain tail plus the pure ticket bookkeeping of `Correlation.Gate`;
      both change in one atomic step so ticket order is chain order. -/
  private requestTail : IO.Ref (Task (Option Unit) × Correlation.Gate)
  private state : IO.Ref Lifecycle.State
  private config : ClientConfig
  pduLength : UInt16
  private currentPduLength : IO.Ref UInt16
  private nextReference : IO.Ref UInt16
  private writeProgress : IO.Ref WriteProgress.State

private def orThrow [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw <| ClientError.protocol (reprStr error)

private def inputOrThrow [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw <| ClientError.invalidInput (reprStr error)

private def decodeOrThrow (result : Except DecodeError α) : IO α :=
  match result with
  | .ok value => pure value
  | .error (.remoteFailure _ message) => throw <| ClientError.plcRejected message
  | .error error => throw <| ClientError.protocol (reprStr error)

private def remoteTsap (rack slot : Nat) : IO UInt16 := do
  if rack > 7 then
    throw <| ClientError.invalidInput s!"rack must be between 0 and 7, got {rack}"
  if slot > 31 then
    throw <| ClientError.invalidInput s!"slot must be between 0 and 31, got {slot}"
  return UInt16.ofNat (0x0100 + rack * 32 + slot)

/-- `ConnectSetup.establish` on the PLC's addresses; `ConnectSetupAssurance` proves what it
    sends, when it succeeds and that a failure leaves no socket open. -/
private def connectSession (config : ClientConfig) : IO (Transport.Connection × S7.SetupCommunication) := do
  let connectDeadline ← Transport.receiveDeadline config.connectTimeoutMs
  let calledTsap ← match config.remoteTsap with
    | some tsap => pure tsap
    | none => remoteTsap config.rack config.slot
  if let some target := config.route then
    if !target.valid then
      throw <| ClientError.invalidInput
        "routing target needs 16-bit subnet ID parts and TSAP and an address of 1 to 16 bytes"
  let addresses ← Transport.resolveUntil config.endpoint config.port connectDeadline
  ConnectSetup.establish (Transport.dial config.operationTimeoutMs) {
    destinationReference := config.destinationReference
    sourceReference := config.sourceReference
    classOption := config.classOption
    callingTsap := config.localTsap
    calledTsap
    tpduSizeExponent := config.tpduSizeExponent
  } config.route connectDeadline (Transport.uniqueAddresses addresses).toList

def Client.connect (config : ClientConfig) : IO Client := do
  Transport.validateTimeoutMs config.connectTimeoutMs
  Transport.validateTimeoutMs config.operationTimeoutMs
  Transport.validateTimeoutMs config.transferReceiveTimeoutMs
  let (session, setup) ← connectSession config
  let connection ← IO.mkRef (some session)
  let requestTail ← IO.mkRef (Task.pure (some ()), Correlation.Gate.empty)
  let state ← IO.mkRef Lifecycle.State.connected
  let currentPduLength ← IO.mkRef setup.pduLength
  let nextReference ← IO.mkRef config.initialRequestReference
  let writeProgress ← IO.mkRef ({} : WriteProgress.State)
  return { connection, requestTail, state, config, pduLength := setup.pduLength, currentPduLength, nextReference, writeProgress }

private def Client.freshReference (client : Client) : IO UInt16 := do
  client.nextReference.modifyGet fun reference => (reference, Correlation.nextReference reference)

/-- Release the internal reverse history once the caller owns its snapshot. -/
private def Client.takeWriteProgress (client : Client) : IO WriteProgress := do
  let progress := (← client.writeProgress.get).snapshot
  client.writeProgress.set {}
  return progress

def Client.isConnected (client : Client) : IO Bool :=
  return (← client.state.get) == .connected

/-- Running and queued operations that have entered the serialization gate.
    This is a diagnostic snapshot, not a reservation or synchronization lock. -/
def Client.pendingOperationCount (client : Client) : IO Nat :=
  return (← client.requestTail.get).2.pending

def Client.negotiatedPduLength (client : Client) : IO UInt16 :=
  client.currentPduLength.get

private def Client.applyLifecycleEvent (client : Client) (event : Lifecycle.Event) : IO Unit := do
  let accepted ← client.state.modifyGet fun current =>
    match Lifecycle.transition current event with
    | some next => (true, next)
    | none => (false, current)
  unless accepted do
    throw <| ClientError.lifecycle s!"illegal S7 client lifecycle event {repr event}"

private def Client.closeCurrent (client : Client) : IO Unit := do
  let previous ← client.connection.modifyGet fun connection => (connection, none)
  if let some connection := previous then
    try Transport.disconnect connection client.config.operationTimeoutMs catch _ => pure ()
  client.applyLifecycleEvent .transportClosed

private def Client.reconnect (client : Client) : IO Unit := do
  client.closeCurrent
  let previousPduLength ← client.currentPduLength.get
  let (connection, setup) ← connectSession client.config
  if setup.pduLength < previousPduLength then
    try Transport.disconnect connection client.config.operationTimeoutMs catch _ => pure ()
    throw <| ClientError.protocol
      s!"reconnected PDU length shrank from {previousPduLength} to {setup.pduLength}"
  client.connection.set (some connection)
  client.applyLifecycleEvent .reconnected
  client.currentPduLength.set setup.pduLength

/-- The client's connection as the exchange sees it, within a whole transfer's deadline. -/
private def Client.link (client : Client) (transferDeadline : Option Nat) :
    Exchange.Link IO Transport.Connection where
  checkDeadline := Transport.checkReceiveDeadline transferDeadline
  isConnected := client.isConnected
  isClosed := return (← client.state.get) == .closed
  current := do
    let some connection ← client.connection.get
      | throw <| ClientError.disconnected "S7 client is disconnected"
    return connection
  send connection request := Transport.sendData connection.socket request client.config.operationTimeoutMs
  replyDeadline := do
    let operation ← Transport.receiveDeadline client.config.operationTimeoutMs
    return Transport.earlierReceiveDeadline operation transferDeadline
  receive connection deadline := do
    Transport.receiveDataUntil connection.socket deadline (← client.currentPduLength.get).toNat
  close := client.closeCurrent
  reconnect := client.reconnect

/-- `Exchange.exchange` on the client's connection; `ExchangeAssurance` proves what it sends
    and which reply it returns. -/
private def Client.exchangeWithRetries (client : Client) (reference : UInt16)
    (request : ByteArray) (remainingRetries : Nat) (reconnectFirst : Bool := false)
    (transferDeadline : Option Nat := none) (safety : RetrySafety := .potentiallyMutating)
    (onReplay : IO Unit := pure ()) (beforeSend : IO Unit := pure ()) : IO S7.Response :=
  Exchange.exchange (client.link transferDeadline) {
    reference, bytes := request, maxStale := client.config.maxStaleResponses, beforeSend, onReplay
    interpret := fun raw => (S7.decodeResponse raw).mapError fun error => ClientError.protocol (reprStr error)
  } safety client.config.allowPotentiallyMutatingRetries remainingRetries reconnectFirst

/-- `exchangeWithRetries`, returning the reply's bytes undecoded. -/
private def Client.exchangeBytesWithRetries (client : Client) (reference : UInt16)
    (request : ByteArray) (remainingRetries : Nat) (reconnectFirst : Bool := false)
    (transferDeadline : Option Nat := none) (safety : RetrySafety := .potentiallyMutating) : IO ByteArray :=
  Exchange.exchange (client.link transferDeadline) {
    reference, bytes := request, maxStale := client.config.maxStaleResponses, interpret := .ok
    beforeSend := pure (), onReplay := pure ()
  } safety client.config.allowPotentiallyMutatingRetries remainingRetries reconnectFirst

private def Client.serialized (client : Client) (operation : IO α) : IO α := do
  let gate : IO.Promise Unit ← IO.Promise.new
  let (previous, ticket) ← client.requestTail.modifyGet fun (previous, state) =>
    let (state, ticket) := state.submit
    ((previous, ticket), (gate.result?, state))
  let task ← IO.bindTask previous fun _ =>
    IO.asTask do
      try
        unless (← client.requestTail.get).2.mayStart ticket do
          throw <| ClientError.lifecycle s!"serialization gate ticket {ticket} started out of order"
        operation
      finally
        client.requestTail.modify fun (tail, state) => (tail, state.finish)
        gate.resolve ()
  match ← IO.wait task with
  | .ok value => return value
  | .error error => throw error

private def Client.exchange (client : Client) (reference : UInt16)
    (request : ByteArray) : IO S7.Response :=
  client.serialized <| client.exchangeWithRetries reference request client.config.reconnectRetries

/-- Exchange an already encoded S7 PDU. The caller supplies the PDU reference
    embedded in `request`; the response is returned without service decoding. -/
def Client.rawExchange (client : Client) (reference : UInt16) (request : ByteArray) : IO ByteArray := do
  let pduLength ← client.negotiatedPduLength
  if request.size > pduLength.toNat then
    throw <| ClientError.invalidInput s!"raw request exceeds negotiated PDU length {pduLength}"
  let embeddedReference ← inputOrThrow <| S7.decodePduReference request
  if embeddedReference != reference then
    throw <| ClientError.invalidInput
      s!"raw request embeds PDU reference {embeddedReference}, caller supplied {reference}"
  client.serialized <| client.exchangeBytesWithRetries reference request client.config.reconnectRetries

private def Client.exchangeUserData (client : Client) (reference : UInt16) (group subfunction : UInt8)
    (request : ByteArray) (safety : RetrySafety := .potentiallyMutating) : IO S7.UserDataResponse :=
  client.serialized do
    try
      let response ← client.exchangeBytesWithRetries reference request client.config.reconnectRetries false none safety
      let decoded ← decodeOrThrow <| S7.decodeUserDataResponse reference group subfunction response
      discard <| decodeOrThrow <| S7.requireCompleteUserData decoded
      return decoded
    catch error =>
      if classifyClientError error != .invalidInput && classifyClientError error != .plcRejected then
        client.closeCurrent
      throw error

/-- Decode service payloads before releasing the operation gate: malformed typed
    replies must poison the session before a queued request can begin. -/
private def Client.readUserDataValue (client : Client) (reference : UInt16)
    (group subfunction : UInt8) (request : ByteArray)
    (decode : ByteArray → Except DecodeError α) : IO α :=
  client.serialized do
    try
      let raw ← client.exchangeBytesWithRetries reference request client.config.reconnectRetries false none .readOnly
      let response ← decodeOrThrow <| S7.decodeUserDataResponse reference group subfunction raw
      let payload ← decodeOrThrow <| S7.requireCompleteUserData response
      decodeOrThrow <| decode payload
    catch error =>
      if classifyClientError error != .invalidInput && classifyClientError error != .plcRejected then
        client.closeCurrent
      throw error

private def Client.readSzlFragments (client : Client) (id index : UInt16)
    (state : UserDataAssembly.State (16 * 1024 * 1024) 256) (sequence : UInt8)
    (deadline : Option Nat) (dataUnitReference : Option UInt8) : IO ByteArray := do
  let reference ← client.freshReference
  let request ← if state.count == 0 then
    inputOrThrow <| S7.encodeReadSzl reference id index
  else
    inputOrThrow <| S7.encodeReadSzlContinuation reference sequence
  let raw ← client.exchangeBytesWithRetries reference request
    (if state.count == 0 then client.config.reconnectRetries else 0) false deadline .readOnly
  let response ← decodeOrThrow <| S7.decodeUserDataResponse reference S7.szlGroup
    S7.readSzlSubfunction raw
  let fragmentReference ← decodeOrThrow <| S7.correlateUserDataFragment dataUnitReference response
  let nextPayload ← if state.count == 0 then
    let (actualId, actualIndex, firstPayload) ← orThrow <| S7.decodeSzlFirst response
    if actualId != id || actualIndex != index then
      throw <| ClientError.protocol s!"PLC returned SZL {actualId}/{actualIndex}, expected {id}/{index}"
    pure firstPayload
  else
    pure response.payload
  let step ← orThrow <| UserDataAssembly.accept state nextPayload response.hasMoreData
  if response.hasMoreData then
    have : 256 - step.after.count < 256 - state.count := by
      have := step.count; have := step.after.countBounded; omega
    client.readSzlFragments id index step.after response.sequence deadline (some fragmentReference)
  else
    return step.after.data
termination_by 256 - state.count

private def Client.readSzlValue (client : Client) (id index : UInt16)
    (decode : S7.Szl → IO α) : IO α :=
  client.serialized do
    let deadline ← Transport.receiveDeadline client.config.transferReceiveTimeoutMs
    try
      let szl ← orThrow <| S7.decodeSzl id index
        (← client.readSzlFragments id index (UserDataAssembly.empty _ _) 0 deadline none)
      decode szl
    catch error =>
      client.closeCurrent
      throw error

def Client.readSzl (client : Client) (id : UInt16) (index : UInt16 := 0) : IO S7.Szl :=
  client.readSzlValue id index pure

def Client.readSzlList (client : Client) : IO (Array UInt16) := do
  client.readSzlValue 0 0 fun szl => do
    if szl.recordLength != 2 then
      throw <| ClientError.protocol s!"SZL directory record length must be 2, got {szl.recordLength}"
    let mut cursor : Cursor := { data := szl.data }
    let mut result := #[]
    for _ in [0:szl.recordCount.toNat] do
      let (id, next) ← orThrow cursor.readUInt16BE
      cursor := next
      result := result.push id
    orThrow cursor.finish
    return result

def Client.getOrderCode (client : Client) : IO S7.OrderCode := do
  client.readSzlValue 0x0011 0 fun szl => orThrow <| S7.parseOrderCode szl

def Client.getCpuInfo (client : Client) : IO S7.CpuInfo := do
  client.readSzlValue 0x001c 0 fun szl => orThrow <| S7.parseCpuInfo szl

def Client.getCpInfo (client : Client) : IO S7.CpInfo := do
  client.readSzlValue 0x0131 1 fun szl => orThrow <| S7.parseCpInfo szl

def Client.getProtection (client : Client) : IO S7.Protection := do
  client.readSzlValue 0x0232 4 fun szl => orThrow <| S7.parseProtection szl

/-- The CPU's diagnostic buffer (SZL 0x00A0, index 0), newest entry first, as
    python-snap7's `read_diagnostic_buffer()` returns it. -/
def Client.readDiagnosticBuffer (client : Client) : IO (List Diagnostic.Entry) := do
  client.readSzlValue 0x00A0 0 fun szl => orThrow <| Diagnostic.parseDiagnosticBuffer szl

def Client.getCpuState (client : Client) : IO S7.CpuState := do
  client.readSzlValue 0x0424 0 fun szl => orThrow <| S7.parseCpuState szl

def Client.getPlcDateTime (client : Client) : IO S7.PlcDateTime := do
  let reference ← client.freshReference
  let request ← inputOrThrow <| S7.encodeReadClock reference
  client.readUserDataValue reference S7.clockGroup S7.readClockSubfunction request S7.decodePlcDateTime

def Client.setPlcDateTime (client : Client) (value : S7.PlcDateTime) : IO Unit := do
  let reference ← client.freshReference
  let payload ← inputOrThrow <| S7.encodePlcDateTime value
  let request ← inputOrThrow <| S7.encodeSetClock reference payload
  discard <| client.exchangeUserData reference S7.clockGroup S7.setClockSubfunction request

private def Client.plcControl (client : Client) (function : UInt8)
    (encode : UInt16 → Except S7.EncodeError ByteArray) : IO Unit := do
  let reference ← client.freshReference
  let request ← inputOrThrow <| encode reference
  client.serialized do
    try
      let response ← client.exchangeWithRetries reference request client.config.reconnectRetries
      decodeOrThrow <| S7.decodePlcControl reference function response
    catch error =>
      if classifyClientError error != .invalidInput && classifyClientError error != .plcRejected then
        client.closeCurrent
      throw error

def Client.plcHotStart (client : Client) : IO Unit :=
  client.plcControl S7.startFunction S7.encodePlcHotStart

def Client.plcColdStart (client : Client) : IO Unit :=
  client.plcControl S7.startFunction S7.encodePlcColdStart

def Client.plcStop (client : Client) : IO Unit :=
  client.plcControl S7.stopFunction S7.encodePlcStop

def Client.setSessionPassword (client : Client) (password : String) : IO Unit := do
  let reference ← client.freshReference
  let encoded ← inputOrThrow <| S7.encodePassword password
  let request ← inputOrThrow <| S7.encodeSetPassword reference encoded
  discard <| client.exchangeUserData reference S7.securityGroup S7.enterPasswordSubfunction request

def Client.clearSessionPassword (client : Client) : IO Unit := do
  let reference ← client.freshReference
  let request ← inputOrThrow <| S7.encodeClearPassword reference
  discard <| client.exchangeUserData reference S7.securityGroup S7.clearPasswordSubfunction request

private def Client.userDataFragments (client : Client) (group subfunction : UInt8)
    (firstRequest : UInt16 → Except S7.EncodeError ByteArray)
    (state : UserDataAssembly.State (16 * 1024 * 1024) 256)
    (sequence : UInt8) (deadline : Option Nat) (dataUnitReference : Option UInt8) : IO ByteArray := do
  let reference ← client.freshReference
  let request ← if state.count == 0 then inputOrThrow <| firstRequest reference
    else inputOrThrow <| S7.encodeUserDataContinuation reference group subfunction sequence
  let raw ← client.exchangeBytesWithRetries reference request
    (if state.count == 0 then client.config.reconnectRetries else 0) false deadline .readOnly
  let response ← decodeOrThrow <| S7.decodeUserDataResponse reference group subfunction raw
  let fragmentReference ← decodeOrThrow <| S7.correlateUserDataFragment dataUnitReference response
  let step ← orThrow <| UserDataAssembly.accept state response.payload response.hasMoreData
  if response.hasMoreData then
    have : 256 - step.after.count < 256 - state.count := by
      have := step.count; have := step.after.countBounded; omega
    client.userDataFragments group subfunction firstRequest step.after response.sequence deadline
      (some fragmentReference)
  else return step.after.data
termination_by 256 - state.count

def Client.listBlocks (client : Client) : IO S7.BlockCounts := do
  let reference ← client.freshReference
  let request ← inputOrThrow <| S7.encodeListBlocks reference
  client.readUserDataValue reference S7.blocksInfoGroup S7.listBlocksSubfunction request S7.decodeBlockCounts

def Client.listBlocksOfType (client : Client) (blockType : S7.BlockType) :
    IO (Array S7.BlockEntry) :=
  client.serialized do
    let deadline ← Transport.receiveDeadline client.config.transferReceiveTimeoutMs
    try
      let payload ← client.userDataFragments S7.blocksInfoGroup S7.listBlocksOfTypeSubfunction
        (fun reference => S7.encodeListBlocksOfType reference blockType)
        (UserDataAssembly.empty _ _) 0 deadline none
      orThrow <| S7.decodeBlockEntries payload
    catch error =>
      client.closeCurrent
      throw error

/-- Return numerically correlated block metadata for numbers 0..65535. Both
    type fields remain opaque: not all peers populate them consistently. -/
def Client.getBlockInfo (client : Client) (blockType : S7.BlockType) (number : Nat) :
    IO S7.BlockInfo := do
  inputOrThrow <| S7.validateBlockInfoNumber number
  let reference ← client.freshReference
  let request ← inputOrThrow <| S7.encodeGetBlockInfo reference blockType number
  client.readUserDataValue reference S7.blocksInfoGroup S7.blockInfoSubfunction request fun payload => do
    let info ← S7.decodeBlockInfo payload
    S7.correlateBlockInfo number info

private def uploadSafetyLimit : Nat := 64 * 1024 * 1024

private def Client.uploadFragments (client : Client) (uploadId : UInt8)
    (fragmentNumber : Nat) (state : Upload.State uploadSafetyLimit) (deadline : Option Nat) :
    IO (Upload.State uploadSafetyLimit) := do
  if hlimit : fragmentNumber >= 65536 then
    throw <| ClientError.protocol "block upload exceeded the 65536-fragment safety limit"
  else
    let reference ← client.freshReference
    let request ← inputOrThrow <| S7.encodeUpload reference uploadId
    let response ← client.exchangeWithRetries reference request 0 false deadline
    let fragment ← decodeOrThrow <| S7.decodeUploadFragment reference response
    let accepted ← decodeOrThrow <| Upload.accept state fragment
    if fragment.isLast then return accepted.after
    have : 65536 - (fragmentNumber + 1) < 65536 - fragmentNumber := by omega
    client.uploadFragments uploadId (fragmentNumber + 1) accepted.after deadline
termination_by 65536 - fragmentNumber

private def Client.uploadBlockValue (client : Client) (blockType : S7.BlockType)
    (number : Nat) (decode : ByteArray → IO α) : IO α :=
  client.serialized do
    try
      let deadline ← Transport.receiveDeadline client.config.transferReceiveTimeoutMs
      let startReference ← client.freshReference
      let startRequest ← inputOrThrow <| S7.encodeStartUpload startReference blockType number
      let startResponse ← client.exchangeWithRetries startReference startRequest
        client.config.reconnectRetries false deadline
      let upload ← decodeOrThrow <| S7.decodeStartUpload startReference startResponse
      let transferred ← try
        let ready ← decodeOrThrow <| Upload.start uploadSafetyLimit upload.loadSize
        client.uploadFragments upload.uploadId 0 ready deadline
      catch error =>
          let endReference ← client.freshReference
          try
            let endRequest ← inputOrThrow <| S7.encodeEndUpload endReference upload.uploadId
            let endResponse ← client.exchangeWithRetries endReference endRequest 0 false deadline
            decodeOrThrow <| S7.decodeEndUpload endReference endResponse
          catch _ => pure ()
          throw error
      let endReference ← client.freshReference
      let endRequest ← inputOrThrow <| S7.encodeEndUpload endReference upload.uploadId
      let endResponse ← client.exchangeWithRetries endReference endRequest 0 false deadline
      decodeOrThrow <| S7.decodeEndUpload endReference endResponse
      let completed ← decodeOrThrow <| Upload.finish transferred
      decode completed.assembly.data
    catch error =>
      client.closeCurrent
      throw error

def Client.fullUpload (client : Client) (blockType : S7.BlockType) (number : Nat) : IO ByteArray :=
  client.uploadBlockValue blockType number pure

def Client.upload (client : Client) (blockType : S7.BlockType) (number : Nat) : IO ByteArray := do
  client.uploadBlockValue blockType number fun full => do
    if full.size < 36 then
      throw <| ClientError.protocol "full block upload omitted its 36-byte compact header"
    let (mc7Size, _) ← orThrow <| ({ data := full, offset := 34 } : Cursor).readUInt16BE
    if full.size < 36 + mc7Size.toNat then
      throw <| ClientError.protocol s!"block upload contains fewer than {mc7Size} MC7 bytes"
    return full.extract 36 (36 + mc7Size.toNat)

private def Client.controlService (client : Client)
    (encode : UInt16 → Except S7.EncodeError ByteArray) : IO Unit :=
  client.plcControl S7.startFunction encode

def Client.deleteBlock (client : Client) (blockType : S7.BlockType) (number : Nat) : IO Unit :=
  client.controlService fun reference => S7.encodeDeleteBlock reference blockType number

def Client.compress (client : Client) : IO Unit :=
  client.controlService S7.encodeCompress

def Client.copyRamToRom (client : Client) : IO Unit :=
  client.controlService S7.encodeCopyRamToRom

private def Client.receiveServerJob (client : Client) (transferDeadline : Option Nat) : IO S7.JobPdu := do
  Transport.checkReceiveDeadline transferDeadline
  let some connection ← client.connection.get
    | throw <| ClientError.disconnected "S7 client is disconnected"
  let pduLength ← client.currentPduLength.get
  orThrow <| S7.decodeJobPdu
    (← Transport.receiveDataUntil connection.socket
      (Transport.earlierReceiveDeadline
        (← Transport.receiveDeadline client.config.operationTimeoutMs) transferDeadline) pduLength.toNat)

private def Client.sendServerResponse (client : Client) (response : ByteArray) : IO Unit := do
  let some connection ← client.connection.get
    | throw <| ClientError.disconnected "S7 client is disconnected"
  Transport.sendData connection.socket response client.config.operationTimeoutMs

private def Client.serveDownloadFragments (client : Client) (blockType : S7.BlockType)
    (number : Nat) (blockData : ByteArray) (state : Download.State blockData)
    (maxSlice fragmentNumber : Nat) (deadline : Option Nat) : IO (Download.State blockData) := do
  if hlimit : fragmentNumber >= 65536 then
    throw <| ClientError.protocol "block download exceeded the 65536-fragment safety limit"
  else
    let job ← client.receiveServerJob deadline
    decodeOrThrow <| S7.validateDownloadServiceRequest job S7.downloadFunction blockType number
    let some fragment := Download.nextFragment blockData state maxSlice
      | throw <| ClientError.protocol "unexpected PLC download fragment request"
    let isLast := fragment.after.phase == .awaitingEnd
    let response ← inputOrThrow <|
      S7.encodeDownloadFragmentResponse job.reference isLast fragment.chunk
    Transport.checkReceiveDeadline deadline
    client.sendServerResponse response
    if isLast then return fragment.after
    have : 65536 - (fragmentNumber + 1) < 65536 - fragmentNumber := by omega
    client.serveDownloadFragments blockType number blockData fragment.after maxSlice (fragmentNumber + 1) deadline
termination_by 65536 - fragmentNumber

/-- Download a complete load-memory block returned by `fullUpload`. Classic S7
    download is PLC-driven: after the initial request the PLC asks for each
    fragment, then the client inserts the transferred block. -/
def Client.downloadBlock (client : Client) (blockType : S7.BlockType) (number : Nat)
    (blockData : ByteArray) : IO Unit :=
  client.serialized do
    try
      if blockData.size < 36 then
        throw <| ClientError.invalidInput "download data must contain a 36-byte compact block header"
      let (mc7Size, _) ← orThrow <| ({ data := blockData, offset := 34 } : Cursor).readUInt16BE
      if 36 + mc7Size.toNat > blockData.size then
        throw <| ClientError.invalidInput "compact block header declares more MC7 data than supplied"
      let deadline ← Transport.receiveDeadline client.config.transferReceiveTimeoutMs
      let startReference ← client.freshReference
      let startRequest ← inputOrThrow <| S7.encodeRequestDownload startReference blockType number
        blockData.size mc7Size.toNat
      let startResponse ← client.exchangeWithRetries startReference startRequest
        client.config.reconnectRetries false deadline
      decodeOrThrow <| S7.decodeRequestDownloadAck startReference startResponse
      let pduLength ← client.negotiatedPduLength
      if pduLength.toNat <= 18 then
        throw <| ClientError.protocol "negotiated PDU is too small for block download"
      let some ready := Download.acknowledge (Download.start blockData)
        | throw <| ClientError.lifecycle "download request acknowledgement was not accepted"
      let transferred ← client.serveDownloadFragments blockType number blockData ready
        (pduLength.toNat - 18) 0 deadline
      let ended ← client.receiveServerJob deadline
      decodeOrThrow <| S7.validateDownloadServiceRequest ended S7.downloadEndedFunction
        blockType number
      let some _ := Download.finish blockData transferred
        | throw <| ClientError.protocol "PLC ended an incomplete block download"
      Transport.checkReceiveDeadline deadline
      client.sendServerResponse (← inputOrThrow <| S7.encodeDownloadEndedResponse ended.reference)
      let insertReference ← client.freshReference
      let insertRequest ← inputOrThrow <| S7.encodeInsertBlock insertReference blockType number
      let insertResponse ← client.exchangeWithRetries insertReference insertRequest 0 false deadline
      decodeOrThrow <| S7.decodePlcControl insertReference S7.startFunction insertResponse
    catch error =>
      client.closeCurrent
      throw error

/-- Which process image partitions are assigned to which OBs: SZL 0x0025, or SZL 0x0225 for
    one OB. S7-300/S7-400 CPUs answer it; S7-1200/S7-1500 CPUs refuse it. -/
def Client.readProcessImagePartitions (client : Client) (ob : Option UInt16 := none) :
    IO (Array S7.ProcessImagePartition) := do
  let (szlId, index) := match ob with
    | none => ((0x0025 : UInt16), (0 : UInt16))
    | some ob => (0x0225, ob)
  client.readSzlValue szlId index fun szl => orThrow <| S7.decodeProcessImagePartitions szl

/-- The client during one transfer. -/
private def Client.session (client : Client) (deadline : Option Nat) :
    Exchange.Session IO Transport.Connection where
  toLink := client.link deadline
  freshReference := client.freshReference
  pduLength := client.negotiatedPduLength
  maxStale := client.config.maxStaleResponses
  allowMutatingRetries := client.config.allowPotentiallyMutatingRetries

/-- `Exchange.readArea` on the client's connection; `Exchange.readArea_ok` proves that its
    bytes are those of the replies to its planned requests. -/
private def Client.readAreaChecked (client : Client) (area : S7.Area) (dbNumber : UInt16)
    (start count : Nat) (deadline : Option Nat) (retries : Nat) :
    IO { data : ByteArray // data.size = count * area.elementSize } :=
  Exchange.readArea (client.session deadline) area dbNumber start count retries

def Client.readArea (client : Client) (area : S7.Area) (dbNumber : UInt16)
    (start count : Nat) : IO ByteArray := do
  client.serialized do
    try
      let deadline ← Transport.receiveDeadline client.config.transferReceiveTimeoutMs
      return (← client.readAreaChecked area dbNumber start count deadline client.config.reconnectRetries).val
    catch error =>
      if classifyClientError error != .invalidInput && classifyClientError error != .plcRejected then
        client.closeCurrent
      throw error

/-- `Exchange.writeArea` on the client's connection, noting each send and acknowledgement;
    `Exchange.writeArea_sends` proves which writes it sends. -/
private def Client.writeAreaChecked (client : Client) (area : S7.Area) (dbNumber : UInt16)
    (start : Nat) (payload : ByteArray) (deadline : Option Nat) (retries : Nat) : IO Unit :=
  Exchange.writeArea (client.session deadline) {
    sending := fun range chunkByteOffset => do
      client.writeProgress.set (← orThrow <| (← client.writeProgress.get).sent #[{ range, chunkByteOffset }])
    replaying := client.writeProgress.modify WriteProgress.State.replay
    acknowledged := do
      client.writeProgress.set (← orThrow <| (← client.writeProgress.get).acknowledge #[.success])
  } area dbNumber start payload retries

/-- Structured wire-chunk progress, including an uncertain final write after
    acknowledgement loss. Earlier successful chunks are not rolled back. -/
def Client.writeAreaDetailed (client : Client) (area : S7.Area) (dbNumber : UInt16)
    (start : Nat) (payload : ByteArray) : IO (Except WriteFailure WriteProgress) :=
  client.serialized do
    client.writeProgress.set {}
    try
      let deadline ← Transport.receiveDeadline client.config.transferReceiveTimeoutMs
      client.writeAreaChecked area dbNumber start payload deadline client.config.reconnectRetries
      return .ok (← client.takeWriteProgress)
    catch error =>
      if classifyClientError error == .plcRejected then
        client.writeProgress.modify WriteProgress.State.globalReject
      else if classifyClientError error != .invalidInput then client.closeCurrent
      return .error { error, progress := ← client.takeWriteProgress }

def Client.writeArea (client : Client) (area : S7.Area) (dbNumber : UInt16)
    (start : Nat) (payload : ByteArray) : IO Unit := do
  match ← client.writeAreaDetailed area dbNumber start payload with
  | .ok _ => pure ()
  | .error failure => throw failure.error

def Client.dbRead (client : Client) (dbNumber : UInt16) (start size : Nat) : IO ByteArray :=
  client.readArea .dataBlocks dbNumber start size

def Client.dbWrite (client : Client) (dbNumber : UInt16) (start : Nat) (payload : ByteArray) : IO Unit :=
  client.writeArea .dataBlocks dbNumber start payload

def Client.inputsRead (client : Client) (start size : Nat) : IO ByteArray :=
  client.readArea .processInputs 0 start size

def Client.inputsWrite (client : Client) (start : Nat) (payload : ByteArray) : IO Unit :=
  client.writeArea .processInputs 0 start payload

def Client.outputsRead (client : Client) (start size : Nat) : IO ByteArray :=
  client.readArea .processOutputs 0 start size

def Client.outputsWrite (client : Client) (start : Nat) (payload : ByteArray) : IO Unit :=
  client.writeArea .processOutputs 0 start payload

def Client.markersRead (client : Client) (start size : Nat) : IO ByteArray :=
  client.readArea .markers 0 start size

def Client.markersWrite (client : Client) (start : Nat) (payload : ByteArray) : IO Unit :=
  client.writeArea .markers 0 start payload

def Client.countersRead (client : Client) (start count : Nat) : IO ByteArray :=
  client.readArea .counters 0 start count

def Client.countersWrite (client : Client) (start : Nat) (payload : ByteArray) : IO Unit :=
  client.writeArea .counters 0 start payload

def Client.timersRead (client : Client) (start count : Nat) : IO ByteArray :=
  client.readArea .timers 0 start count

def Client.timersWrite (client : Client) (start : Nat) (payload : ByteArray) : IO Unit :=
  client.writeArea .timers 0 start payload

/-- The S7 area a tag address names. -/
def tagArea : TagAddress.Area → S7.Area
  | .db => .dataBlocks
  | .marker => .markers
  | .input => .processInputs
  | .output => .processOutputs

private def tagSize (tag : TagAddress.Tag) : IO Nat := do
  if tag.db ≥ 65536 then
    throw <| ClientError.invalidInput s!"DB number must be at most 65535, got {tag.db}"
  match TagValue.layout tag.datatype, tag.size with
  | some _, some size => pure size
  | _, _ => throw <| ClientError.invalidInput s!"tag type {String.mk tag.datatype} is not supported"

/-- python-snap7's `read_tag`: the tag's values, from one area read of `Tag.size` bytes
    (`TagValue.decodeTag`). -/
def Client.readTag (client : Client) (tag : TagAddress.Tag) : IO (List TagValue.Scalar) := do
  let size ← tagSize tag
  let data ← client.readArea (tagArea tag.area) tag.db.toUInt16 tag.offset size
  match TagValue.decodeTag tag data.toList with
  | some values => pure values
  | none => throw <| ClientError.protocol s!"tag {String.mk tag.datatype} bytes hold no valid value"

/-- python-snap7's `write_tag`: one area write of `Tag.size` bytes (`TagValue.encodeTag`). A
    BOOL tag reads its bytes first and keeps their other bits; a concurrent change to those
    bits between the read and the write is lost, as in python-snap7. -/
def Client.writeTag (client : Client) (tag : TagAddress.Tag) (values : List TagValue.Scalar) : IO Unit := do
  let size ← tagSize tag
  let area := tagArea tag.area
  let current ←
    if tag.datatype = TagAddress.boolType then
      pure (← client.readArea area tag.db.toUInt16 tag.offset size).toList
    else pure (List.replicate size 0)
  match TagValue.encodeTag tag current values with
  | some bytes => client.writeArea area tag.db.toUInt16 tag.offset ⟨bytes.toArray⟩
  | none => throw <| ClientError.invalidInput s!"values do not fit tag type {String.mk tag.datatype}"

/-- `Exchange.readMany` on the client's connection; `Exchange.readMany_ok` proves which replies
    its results come from. -/
def Client.readMulti (client : Client) (ranges : Array S7.MemoryRange) : IO (Array S7.ReadItemResult) :=
  client.serialized do
    for range in ranges do
      inputOrThrow <| MultiValidation.range range
    let deadline ← Transport.receiveDeadline client.config.transferReceiveTimeoutMs
    try
      Exchange.readMany (client.session deadline) ranges.toList client.config.reconnectRetries
    catch error =>
      client.closeCurrent
      throw error

/-- python-snap7's `read_tags`: every tag's values, from one multi-item read of the tags'
    `Tag.size` byte ranges (`Client.readMulti`, which batches them to the negotiated PDU). An
    item the PLC refuses fails the whole call, naming the tag's position. -/
def Client.readTags (client : Client) (tags : List TagAddress.Tag) : IO (List (List TagValue.Scalar)) := do
  if tags.isEmpty then return []
  let ranges ← tags.mapM fun tag => do
    let size ← tagSize tag
    pure ({ area := tagArea tag.area, dbNumber := tag.db.toUInt16, start := tag.offset, count := size } :
      S7.MemoryRange)
  let results ← client.readMulti ranges.toArray
  if results.size != tags.length then
    throw <| ClientError.protocol s!"{results.size} results for {tags.length} tags"
  let mut values := #[]
  for (tag, result, index) in tags.zip (results.toList.zip (List.range tags.length)) do
    match result with
    | .failure code =>
      throw <| ClientError.plcRejected s!"tag {index} refused with return code {code}"
    | .success data =>
      match TagValue.decodeTag tag data.toList with
      | some decoded => values := values.push decoded
      | none => throw <| ClientError.protocol s!"tag {index} ({String.mk tag.datatype}) bytes hold no valid value"
  return values.toList

/-- Both success and failure retain per-wire-item progress. A PLC item rejection
    may follow acknowledged chunks of the same logical item. Wire ranges retain
    addresses rather than claiming that a whole logical item was atomic. The writes are
    `Exchange.writeMany`; `Exchange.writeMany_sends` proves which requests it sends. -/
def Client.writeMultiDetailed (client : Client) (items : Array S7.WriteItem) :
    IO (Except WriteFailure (Array S7.WriteItemResult × WriteProgress)) :=
  client.serialized do
    client.writeProgress.set {}
    try
      if items.isEmpty then return .ok (#[], {})
      let pduLength ← client.negotiatedPduLength
      inputOrThrow <| MultiValidation.writes pduLength.toNat items
      let deadline ← Transport.receiveDeadline client.config.transferReceiveTimeoutMs
      let results ← Exchange.writeMany (client.session deadline) {
        sending := fun items firstItemIndex chunkByteOffset => do
          let locations := items.mapIdx fun index item => {
            range := item.range, itemIndex := some (firstItemIndex + index), chunkByteOffset }
          client.writeProgress.set (← orThrow <| (← client.writeProgress.get).sent locations)
        replaying := client.writeProgress.modify WriteProgress.State.replay
        acknowledged := fun results => do
          client.writeProgress.set (← orThrow <| (← client.writeProgress.get).acknowledge results)
      } items.toList client.config.reconnectRetries
      return .ok (results, ← client.takeWriteProgress)
    catch error =>
      if classifyClientError error != .invalidInput then client.closeCurrent
      if classifyClientError error == .plcRejected then
        client.writeProgress.modify WriteProgress.State.globalReject
      return .error { error, progress := ← client.takeWriteProgress }

def Client.writeMulti (client : Client) (items : Array S7.WriteItem) : IO (Array S7.WriteItemResult) := do
  match ← client.writeMultiDetailed items with
  | .ok (results, _) => return results
  | .error failure => throw failure.error

def Client.dbReadUInt8 (client : Client) (dbNumber : UInt16) (start : Nat) : IO UInt8 := do
  orThrow <| Value.getUInt8 (← client.dbRead dbNumber start 1)

def Client.dbReadUInt16 (client : Client) (dbNumber : UInt16) (start : Nat) : IO UInt16 := do
  orThrow <| Value.getUInt16 (← client.dbRead dbNumber start 2)

def Client.dbReadUInt32 (client : Client) (dbNumber : UInt16) (start : Nat) : IO UInt32 := do
  orThrow <| Value.getUInt32 (← client.dbRead dbNumber start 4)

def Client.dbReadUInt64 (client : Client) (dbNumber : UInt16) (start : Nat) : IO UInt64 := do
  orThrow <| Value.getUInt64 (← client.dbRead dbNumber start 8)

def Client.dbReadInt8 (client : Client) (dbNumber : UInt16) (start : Nat) : IO Int8 := do
  orThrow <| Value.getInt8 (← client.dbRead dbNumber start 1)

def Client.dbReadInt16 (client : Client) (dbNumber : UInt16) (start : Nat) : IO Int16 := do
  orThrow <| Value.getInt16 (← client.dbRead dbNumber start 2)

def Client.dbReadInt32 (client : Client) (dbNumber : UInt16) (start : Nat) : IO Int32 := do
  orThrow <| Value.getInt32 (← client.dbRead dbNumber start 4)

def Client.dbReadInt64 (client : Client) (dbNumber : UInt16) (start : Nat) : IO Int64 := do
  orThrow <| Value.getInt64 (← client.dbRead dbNumber start 8)

def Client.dbReadReal (client : Client) (dbNumber : UInt16) (start : Nat) : IO Float32 := do
  orThrow <| Value.getReal (← client.dbRead dbNumber start 4)

def Client.dbReadLReal (client : Client) (dbNumber : UInt16) (start : Nat) : IO Float := do
  orThrow <| Value.getLReal (← client.dbRead dbNumber start 8)

def Client.dbReadBit (client : Client) (dbNumber : UInt16) (byteOffset bitIndex : Nat) : IO Bool := do
  if bitIndex > 7 then
    throw <| ClientError.invalidInput s!"bit index must be between 0 and 7, got {bitIndex}"
  orThrow <| Value.getBit (← client.dbRead dbNumber byteOffset 1) 0 bitIndex

def Client.dbWriteUInt8 (client : Client) (dbNumber : UInt16) (start : Nat) (value : UInt8) : IO Unit :=
  client.dbWrite dbNumber start (Value.putUInt8 value)

def Client.dbWriteUInt16 (client : Client) (dbNumber : UInt16) (start : Nat) (value : UInt16) : IO Unit :=
  client.dbWrite dbNumber start (Value.putUInt16 value)

def Client.dbWriteUInt32 (client : Client) (dbNumber : UInt16) (start : Nat) (value : UInt32) : IO Unit :=
  client.dbWrite dbNumber start (Value.putUInt32 value)

def Client.dbWriteUInt64 (client : Client) (dbNumber : UInt16) (start : Nat) (value : UInt64) : IO Unit :=
  client.dbWrite dbNumber start (Value.putUInt64 value)

def Client.dbWriteInt8 (client : Client) (dbNumber : UInt16) (start : Nat) (value : Int8) : IO Unit :=
  client.dbWrite dbNumber start (Value.putInt8 value)

def Client.dbWriteInt16 (client : Client) (dbNumber : UInt16) (start : Nat) (value : Int16) : IO Unit :=
  client.dbWrite dbNumber start (Value.putInt16 value)

def Client.dbWriteInt32 (client : Client) (dbNumber : UInt16) (start : Nat) (value : Int32) : IO Unit :=
  client.dbWrite dbNumber start (Value.putInt32 value)

def Client.dbWriteInt64 (client : Client) (dbNumber : UInt16) (start : Nat) (value : Int64) : IO Unit :=
  client.dbWrite dbNumber start (Value.putInt64 value)

def Client.dbWriteReal (client : Client) (dbNumber : UInt16) (start : Nat) (value : Float32) : IO Unit :=
  client.dbWrite dbNumber start (Value.putReal value)

def Client.dbWriteLReal (client : Client) (dbNumber : UInt16) (start : Nat) (value : Float) : IO Unit :=
  client.dbWrite dbNumber start (Value.putLReal value)

/-- One gate and receive budget for a compound operation. This excludes other
    calls on this client, not other connections or PLC scan-cycle mutations. -/
private def Client.compound (client : Client) (operation : Option Nat → IO α) : IO α :=
  client.serialized do
    try
      operation (← Transport.receiveDeadline client.config.transferReceiveTimeoutMs)
    catch error =>
      if classifyClientError error != .invalidInput && classifyClientError error != .plcRejected then
        client.closeCurrent
      throw error

private def Client.writeBitChecked (client : Client) (area : S7.Area)
    (dbNumber : UInt16) (byteOffset bitIndex : Nat) (enabled : Bool) : IO Unit := do
  if bitIndex > 7 then
    throw <| ClientError.invalidInput s!"bit index must be between 0 and 7, got {bitIndex}"
  client.compound fun deadline => do
    client.writeProgress.set {}
    let current ← client.readAreaChecked area dbNumber byteOffset 1 deadline client.config.reconnectRetries
    let value ← orThrow <| Value.getUInt8 current.val
    let updated ← inputOrThrow <| Value.setBit value bitIndex enabled
    -- Do not replay the write after this operation's read has completed.
    client.writeAreaChecked area dbNumber byteOffset (bytes #[updated]) deadline 0

def Client.dbWriteBit (client : Client) (dbNumber : UInt16) (byteOffset bitIndex : Nat)
    (enabled : Bool) : IO Unit :=
  client.writeBitChecked .dataBlocks dbNumber byteOffset bitIndex enabled

def Client.dbReadString (client : Client) (dbNumber : UInt16) (start : Nat) : IO String := do
  client.compound fun deadline => do
    let header ← client.readAreaChecked .dataBlocks dbNumber start 2 deadline client.config.reconnectRetries
    let maximum ← orThrow <| Value.getUInt8 header.val
    let current ← orThrow <| Value.getUInt8 header.val 1
    if maximum.toNat > Value.maxStringLength then
      throw <| ClientError.protocol s!"invalid S7 STRING maximum length {maximum}"
    if current > maximum then
      throw <| ClientError.protocol s!"invalid S7 STRING current length {current} exceeds {maximum}"
    let content ← client.readAreaChecked .dataBlocks dbNumber start (maximum.toNat + 2) deadline 0
    let contentMaximum ← orThrow <| Value.getUInt8 content.val
    if contentMaximum != maximum then
      throw <| ClientError.protocol s!"S7 STRING capacity changed during read: {maximum} to {contentMaximum}"
    orThrow <| Value.decodeString content.val

def Client.dbWriteString (client : Client) (dbNumber : UInt16) (start maximum : Nat)
    (value : String) : IO Unit := do
  client.dbWrite dbNumber start (← inputOrThrow <| Value.encodeString maximum value)

def Client.dbReadWString (client : Client) (dbNumber : UInt16) (start : Nat) : IO String := do
  client.compound fun deadline => do
    let header ← client.readAreaChecked .dataBlocks dbNumber start 4 deadline client.config.reconnectRetries
    let maximum ← orThrow <| Value.getUInt16 header.val
    let current ← orThrow <| Value.getUInt16 header.val 2
    if maximum.toNat > Value.maxWStringLength then
      throw <| ClientError.protocol s!"invalid S7 WSTRING maximum length {maximum}"
    if current > maximum then
      throw <| ClientError.protocol s!"invalid S7 WSTRING current length {current} exceeds {maximum}"
    let content ← client.readAreaChecked .dataBlocks dbNumber start (maximum.toNat * 2 + 4) deadline 0
    let contentMaximum ← orThrow <| Value.getUInt16 content.val
    if contentMaximum != maximum then
      throw <| ClientError.protocol s!"S7 WSTRING capacity changed during read: {maximum} to {contentMaximum}"
    orThrow <| Value.decodeWString content.val

def Client.dbWriteWString (client : Client) (dbNumber : UInt16) (start maximum : Nat)
    (value : String) : IO Unit := do
  client.dbWrite dbNumber start (← inputOrThrow <| Value.encodeWString maximum value)

/-- Write an input/output process-image bit. This is not a persistent CPU force
    table operation; a PLC scan may overwrite it. -/
def Client.forceBit (client : Client) (area : S7.Area) (byteOffset bit : Nat)
    (value : Bool) : IO Unit := do
  if area != .processInputs && area != .processOutputs then
    throw <| ClientError.invalidInput
      "process-image bit override only supports input and output areas"
  client.writeBitChecked area 0 byteOffset bit value

def Client.cancelForceBit (client : Client) (area : S7.Area) (byteOffset bit : Nat) : IO Unit :=
  client.forceBit area byteOffset bit false

def Client.disconnect (client : Client) : IO Unit :=
  client.serialized do
    client.closeCurrent
    client.applyLifecycleEvent .disconnect

end LeanS7
