-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Spec.Wires.Lease
import UPProtocol.Spec.Profile.Wires.Native

/-!
# Executable Lean 4 DRT Oracle (`up-wire-native-drt`)

Standalone `lake exe` target outside `UpWireNativeCoreAllProofs` (zero `IO` in proof modules).
Reads deterministic test vectors on stdin and emits one verdict line per vector computed directly
from live `UPProtocol.Spec.Wires.{Native,Lease,Profile,Rpc}` and `UPProtocol.Spec.Profile.Wires.Native`
(`up-spec-lean4` `v0.12.1`).
-/

open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native

namespace UpWireNativeDrt

private def u64Max : Nat := 18446744073709551615
private def addrLimit64 : Nat := 18446744073709551616

private def bStr (b : Bool) : String := if b then "1" else "0"

private def optNatStr : Option Nat → String
  | none => "none"
  | some n => toString n

private def parseNat (tok : String) : Except String Nat :=
  match tok.toNat? with
  | some n => .ok n
  | none => .error s!"invalid nat: {tok}"

private def parseInt (tok : String) : Except String Int :=
  match tok.toInt? with
  | some n => .ok n
  | none => .error s!"invalid int: {tok}"

private def parseBool (tok : String) : Except String Bool :=
  match tok with
  | "0" => .ok false
  | "1" => .ok true
  | _ => .error s!"invalid bool: {tok}"

private def parseOptNat (tok : String) : Except String (Option Nat) :=
  if tok == "-" then .ok none else parseNat tok |>.map some

private def hexVal (c : Char) : Except String Nat :=
  if '0' ≤ c && c ≤ '9' then .ok (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then .ok (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then .ok (10 + c.toNat - 'A'.toNat)
  else .error s!"invalid hex char: {c}"

private def parseHexBytes (s : String) : Except String Bytes := do
  let cs := s.toList
  if cs.length % 2 != 0 then throw "odd hex length"
  let rec go : List Char → List Octet → Except String Bytes
    | [], acc => .ok acc.reverse
    | hi :: lo :: rest, acc => do
      let a ← hexVal hi
      let b ← hexVal lo
      go rest (BitVec.ofNat 8 (a * 16 + b) :: acc)
    | [_], _ => .error "odd hex length"
  go cs []

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

private def encodeHexBytes (bs : Bytes) : String :=
  String.ofList <| bs.flatMap fun b =>
    let v := b.toNat
    [hexDigit (v / 16), hexDigit (v % 16)]

private def parseAtom (n : Nat) : Except String Atom :=
  match n with
  | 0 => .ok .u8
  | 1 => .ok .i8
  | 2 => .ok .u16
  | 3 => .ok .i16
  | 4 => .ok .u32
  | 5 => .ok .i32
  | 6 => .ok .f32
  | 7 => .ok .u64
  | 8 => .ok .i64
  | 9 => .ok .f64
  | _ => .error s!"invalid atom: {n}"

private def parseSignal (n : Nat) : Except String Signal :=
  match n with
  | 0 => .ok .accepted
  | 1 => .ok .sendFailure
  | 2 => .ok .cancel
  | 3 => .ok .wake
  | 4 => .ok .peerLoss
  | 5 => .ok .shutdown
  | _ => .error s!"invalid signal: {n}"

private def parseProgress (n : Nat) : Except String Progress :=
  match n with
  | 0 => .ok .pending
  | 1 => .ok .success
  | 2 => .ok .failed
  | 3 => .ok .expired
  | 4 => .ok .cancelled
  | 5 => .ok .reportedLoss
  | _ => .error s!"invalid progress: {n}"

private def parseOwner (n : Nat) : Except String Rpc.Owner :=
  match n with
  | 0 => .ok .held
  | 1 => .ok .deferred
  | 2 => .ok .returned
  | _ => .error s!"invalid owner: {n}"

private def parseShape (n : Nat) : Except String Shape :=
  match n with
  | 0 => .ok .plainValue
  | 1 => .ok .topicValue
  | 2 => .ok .requestValue
  | 3 => .ok .responseValue
  | 4 => .ok .failed
  | 5 => .ok .finalControl
  | 6 => .ok .advisoryControl
  | _ => .error s!"invalid shape: {n}"

private def parseAdmitted (n : Nat) : Except String Native.AdmittedExtent :=
  match n with
  | 0 => .ok .value
  | 1 => .ok .header
  | 2 => .ok .tie
  | _ => .error s!"invalid admitted extent: {n}"

private def causeStr : SetupCause → String
  | .header => "header"
  | .layout => "layout"
  | .identifier => "identifier"
  | .extent => "extent"
  | .spans => "spans"
  | .path => "path"

private def faultStr : Fault → String
  | .corrupt => "wire_corrupt"
  | .undeclaredID => "wire_undeclared_id"
  | .identityMismatch => "wire_identity_mismatch"

private def refusalStr : Refusal → String
  | .missingPayload => "missing_payload"
  | .encoding => "encoding"
  | .storage => "storage"
  | .length => "length"
  | .writer => "writer"
  | .tie => "tie"
  | .membership => "membership"
  | .clock => "clock"
  | .deadline => "deadline"
  | .responseAge => "response_age"
  | .operation => "operation"
  | .unprotected => "unprotected"
  | .wire f => faultStr f
  | .misaddressed => "misaddressed"
  | .stale => "stale"
  | .wrongCall => "wrong_call"
  | .outerStatus => "outer_status"
  | .setup iss => s!"setup_{causeStr iss.cause}"
  | _ => "other"

private def admittedStr : Native.AdmittedExtent → String
  | .value => "value"
  | .header => "header"
  | .tie => "tie"

private def branchStr : Branch → String
  | .value => "value"
  | .headerOnly => "header_only"

private def progressStr : Progress → String
  | .pending => "pending"
  | .success => "success"
  | .failed => "failed"
  | .expired => "expired"
  | .cancelled => "cancelled"
  | .reportedLoss => "reported_loss"

private def ownerStr : Rpc.Owner → String
  | .held => "held"
  | .deferred => "deferred"
  | .returned => "returned"

private def routeHeader (route : Nat) : Except String Nat :=
  match route with
  | 0 => .ok 0
  | 1 => .ok 32
  | 2 => .ok 48
  | 3 => .ok 48
  | _ => .error s!"invalid route: {route}"

private def mkSender : RawSource := ⟨"", 1, 1, 1, 0x8000⟩

private def mkRouteKey (kind : UMessageType) : RouteKey :=
  { kind := kind, resource := 0x8000, sink := none, locality := .explicitNone }

private def mkPlan (kind : UMessageType) (declared : Bool) : Plan :=
  let key := mkRouteKey kind
  let senders :=
    if declared then [{ role := "pub", sender := mkSender, key := key, configured := .unconfigured }]
    else []
  { key := key, senders := senders, configured := .unconfigured }

private def mkTable (kind : UMessageType) (declared : Bool) : Replay.Table :=
  { plan := mkPlan kind declared,
    policy := fun _ =>
      { route := if kind = .request then .request else .topic,
        increasing := false, strict := false,
        limit := ⟨1, by decide, by decide⟩ } }

private def mkClient (declared : Bool) (deadline : Nat) : Rpc.Client :=
  { tenure := ⟨0x8000, 1, 1⟩,
    plan := mkPlan .response declared,
    clientID := 1,
    sent := ⟨0, 0⟩,
    deadline := deadline,
    openCall := true,
    claimed := false }

private def mkMode (route : Nat) (declared : Bool) (tieMatch : Bool) (deadline : Nat) :
    Except String Mode :=
  match route with
  | 0 => .ok .plain
  | 1 => .ok (.ingress (mkTable .publish declared))
  | 2 => .ok (.ingress (mkTable .request declared))
  | 3 =>
    let client := mkClient declared deadline
    let tie : Rpc.Tenure := if tieMatch then client.tenure else ⟨0x8000, 1, 2⟩
    .ok (.reply client tie)
  | _ => .error s!"invalid route: {route}"

private def mkLayout (size : Nat) (flat : Bool) : Layout :=
  if !flat then .scalar .u8 0 0
  else if size = 0 then .empty
  else .scalar .u8 size size

private def mkIdentity (tag : String) (size align : Nat) (flat : Bool) : Identity :=
  ⟨tag, size, align, mkLayout size flat, "abi", true⟩

private def mkFrameBytes (len b4 b28 b29 b30 b32 b33 b39 : Nat) : Bytes :=
  (List.range len).map fun i =>
    let v :=
      if i = 4 then (b4 >>> 24) % 256
      else if i = 5 then (b4 >>> 16) % 256
      else if i = 6 then (b4 >>> 8) % 256
      else if i = 7 then b4 % 256
      else if i = 28 then b28 % 256
      else if i = 29 then b29 % 256
      else if i = 30 then (b30 >>> 8) % 256
      else if i = 31 then b30 % 256
      else if i = 32 then b32 % 256
      else if i = 33 then b33 % 256
      else if i = 39 then b39 % 256
      else 0
    BitVec.ofNat 8 v

private def mkProfileCtx (limit : Nat) : UPProtocol.Profile.Wires.Native.ProfileContext :=
  { record := { profile := UPProtocol.Profile.Wires.Native.profileName, identifier := 0xf001 },
    domain := .rustOnly,
    ports := { readerLevel := 2, writerLevel := some 2, serviceLevel := 2,
               direction := some .oneWay, demandsZeroCopy := false },
    addressLimit := limit,
    peerWriter := none }

private def parsePath (tokens : Array String) (off : Nat) :
    Except String (Path × Option (Nat × Nat) × Bool) := do
  let kind ← parseNat tokens[off]!
  let p1 ← parseNat tokens[off + 1]!
  let p2 ← parseNat tokens[off + 2]!
  let p3 ← parseNat tokens[off + 3]!
  let p4 ← parseNat tokens[off + 4]!
  let p5 ← parseNat tokens[off + 5]!
  let hasSvc ← parseBool tokens[off + 6]!
  let svcR ← parseNat tokens[off + 7]!
  let svcS ← parseNat tokens[off + 8]!
  let svc : Option (Nat × Nat) := if hasSvc then some (svcR, svcS) else none
  match kind with
  | 0 =>
    let hasWl := p1 != 0
    let bilat := p4 != 0
    let t : Trust := ⟨if hasWl then some p2 else none, p3, bilat, p5⟩
    .ok (.direct t, svc, true)
  | 1 =>
    let res := p3 != 0
    let rf := p4 != 0
    let rangeOk := decide (p1 + p2 ≤ u64Max)
    .ok (.copy p1 p2 res rf, svc, rangeOk)
  | _ => .error s!"invalid path kind: {kind}"

private def parseWait (tokens : Array String) (off : Nat) : Except String Wait := do
  let wkind ← parseNat tokens[off]!
  let opLim ← parseNat tokens[off + 1]!
  let opObs ← parseOptNat tokens[off + 2]!
  let hasTtl ← parseBool tokens[off + 3]!
  let ttlLim ← parseNat tokens[off + 4]!
  let ttlObs ← parseOptNat tokens[off + 5]!
  match wkind with
  | 0 => .ok .idle
  | 1 =>
    let op : Bound .monotonic := ⟨opLim, opObs⟩
    let ttl : Option (Bound .wall) := if hasTtl then some ⟨ttlLim, ttlObs⟩ else none
    .ok (.bounded op ttl)
  | _ => .error s!"invalid wait kind: {wkind}"

private def evalGeom (tokens : Array String) : Except String String := do
  if tokens.size < 8 then throw "geom: too few tokens"
  let id := tokens[1]!
  let atom ← parseAtom (← parseNat tokens[2]!)
  let size ← parseNat tokens[3]!
  let align ← parseNat tokens[4]!
  let hdr ← parseNat tokens[5]!
  let ceil ← parseNat tokens[6]!
  let nspans ← parseNat tokens[7]!
  if tokens.size != 8 + 2 * nspans then throw s!"geom {id}: span count mismatch"
  let mut spans : List Span := []
  for i in [:nspans] do
    let so ← parseNat tokens[8 + 2 * i]!
    let ss ← parseNat tokens[8 + 2 * i + 1]!
    spans := spans ++ [⟨so, ss⟩]
  let w := Native.width atom
  let sup := Native.supportedHeader hdr
  let ceilOk := decide (ceil ≤ Native.wireU32Max)
  let alignOk := 0 < align && (align &&& (align - 1)) == 0
  if !alignOk then
    return s!"geom {id} {w} {bStr sup} {bStr ceilOk} err_layout"
  let ident := mkIdentity "T" size align true
  let agr : Agreement :=
    { route := "r", expected := ident, built := ident, encoding := 0, release := none,
      peerGeneration := 0, deployment := ⟨none, []⟩,
      path := .direct ⟨some 2, 2, false, 2⟩, copyService := none }
  let off := Native.offset agr hdr
  let ext := Native.extent agr hdr
  let exc :=
    if ceilOk then
      let prof : Native.NativeProfile := ⟨"custom", ceil⟩
      bStr (decide (ext > prof.ceiling))
    else "na"
  let ord := Native.ordered size 0 spans
  return s!"geom {id} {w} {bStr sup} {bStr ceilOk} ok {off} {ext} {exc} {bStr ord}"

private def evalSetup (tokens : Array String) : Except String String := do
  if tokens.size != 21 then throw s!"setup: expected 21 tokens, got {tokens.size}"
  let id := tokens[1]!
  let route ← parseNat tokens[2]!
  let h ← routeHeader route
  let ceil ← parseNat tokens[3]!
  let size ← parseNat tokens[4]!
  let align ← parseNat tokens[5]!
  let agree ← parseBool tokens[6]!
  let decl ← parseBool tokens[7]!
  let relKind ← parseNat tokens[8]!
  let enc ← parseNat tokens[9]!
  let regKind ← parseNat tokens[10]!
  let regId ← parseNat tokens[11]!
  let (path, svc, pathRangeOk) ← parsePath tokens 12
  let exp := mkIdentity "T" size align decl
  let built := if agree then exp else { exp with typeID := "Other" }
  let dep : Rpc.Deployment :=
    match regKind with
    | 0 => ⟨none, []⟩
    | 1 => ⟨some 0xffff, []⟩
    | _ => ⟨some regId, []⟩
  let prof : Native.NativeProfile := ⟨"e2e-native-v1", ceil⟩
  let rel : Option Release :=
    match relKind with
    | 0 =>
      let spans := if size = 0 then [] else [⟨0, size⟩]
      some ⟨exp, enc, spans, prof.name⟩
    | 1 => none
    | _ => some ⟨exp, enc, [⟨0, 0⟩], prof.name⟩
  let agr : Agreement :=
    { route := "r", expected := exp, built := built, encoding := enc, release := rel,
      peerGeneration := 0, deployment := dep, path := path, copyService := svc }
  let elig := Native.eligiblePath agr h && pathRangeOk
  let setupRes : String :=
    if !pathRangeOk then
      let agrWrap : Agreement := { agr with path := .copy 0 0 false false }
      match Native.setupFor prof agrWrap h with
      | none => "ok"
      | some iss => s!"err_{causeStr iss.cause}"
    else
      match Native.setupFor prof agr h with
      | none => "ok"
      | some iss => s!"err_{causeStr iss.cause}"
  let profileWrap : String :=
    match path with
    | .copy dest cap res rf =>
      if res && rf && dest != 0 && u64Max < dest + cap then
        let ctx := mkProfileCtx u64Max
        match UPProtocol.Profile.Wires.Native.pathChecks ctx agr h with
        | some (.addressRange lim) => if lim == u64Max then "ok" else "fail"
        | _ => "fail"
      else "na"
    | .direct _ => "na"
  return s!"setup {id} {bStr elig} {setupRes} {profileWrap}"

private def evalAccess (tokens : Array String) : Except String String := do
  if tokens.size != 23 then throw s!"access: expected 23 tokens, got {tokens.size}"
  let id := tokens[1]!
  let size ← parseNat tokens[2]!
  let align ← parseNat tokens[3]!
  let (path, svc, pathRangeOk) ← parsePath tokens 4
  let base ← parseNat tokens[13]!
  let cap ← parseNat tokens[14]!
  let init ← parseNat tokens[15]!
  let gen ← parseNat tokens[16]!
  let plen ← parseNat tokens[17]!
  let pres ← parseBool tokens[18]!
  let excl ← parseBool tokens[19]!
  let stagedCode ← parseNat tokens[20]!
  let wlen ← parseOptNat tokens[21]!
  let _reserved ← parseNat tokens[22]!
  let stagedHdr : Option Nat :=
    match stagedCode, wlen with
    | 3, some n => some n
    | _, _ => none
  let copiedPay : Option Nat :=
    match stagedCode, wlen with
    | 1, some n | 2, some n => some n
    | _, _ => none
  let evidenceOk : Bool := decide (base ≠ 0 ∧ init ≤ cap ∧ base + cap ≤ u64Max)
  if !evidenceOk then
    return s!"access {id} err_storage {optNatStr stagedHdr} {optNatStr copiedPay}"
  let ident := mkIdentity "T" size align true
  let agr : Agreement :=
    { route := "r", expected := ident, built := ident, encoding := 0, release := none,
      peerGeneration := 0, deployment := ⟨none, []⟩, path := path, copyService := svc }
  let baseRangeOk := decide (base + cap ≤ u64Max)
  let stOk : Bool :=
    pres && decide (base ≠ 0 ∧ plen ≤ cap ∧ plen ≤ init) && baseRangeOk
  let pmOk : Bool :=
    match path with
    | .direct t => excl && t.eligible
    | .copy dest dcap res rf =>
      res && rf && svc.all (fun p => p.1 == p.2) &&
        decide (dest ≠ 0 ∧ dest ≠ base ∧ dest % align = 0 ∧ plen ≤ dcap ∧
          (dest + dcap ≤ base ∨ base + cap ≤ dest)) && pathRangeOk && baseRangeOk
  let profLegal : String :=
    if stOk && pmOk then
      if plen ≤ 1024 then
        let frm : Frame :=
          { packet := { bytes := List.replicate plen 0, sender := mkSender, status := none,
                        encoding := 0, present := pres },
            base := base, capacity := cap, writer := none, generation := gen,
            initialized := init, exclusive := excl, records := .owned }
        let s1 := Native.storageOK agr frm
        let p1 := Native.permitted path agr frm
        let l1 := UPProtocol.Profile.Wires.Native.legalAccessOK (mkProfileCtx addrLimit64) agr frm
        if s1 && p1 && l1 then "1" else "0"
      else "1"
    else "na"
  let frmMeta : Frame :=
    { packet := { bytes := [], sender := mkSender, status := none, encoding := 0, present := pres },
      base := base, capacity := cap, writer := none, generation := gen,
      initialized := init, exclusive := excl, records := .owned }
  let judged := Native.judgedAddress agr frmMeta
  let k := Native.key frmMeta path
  return s!"access {id} ok {bStr stOk} {bStr pmOk} {profLegal} {judged} {k.base} {k.generation} {k.backing} {optNatStr stagedHdr} {optNatStr copiedPay}"

private def evalBranch (tokens : Array String) : Except String String := do
  if tokens.size != 16 then throw s!"branch: expected 16 tokens, got {tokens.size}"
  let id := tokens[1]!
  let route ← parseNat tokens[2]!
  let size ← parseNat tokens[3]!
  let align ← parseNat tokens[4]!
  let outerLen ← parseNat tokens[5]!
  let extKind ← parseAdmitted (← parseNat tokens[6]!)
  let flen ← parseNat tokens[7]!
  let b4 ← parseNat tokens[8]!
  let b28 ← parseNat tokens[9]!
  let b29 ← parseNat tokens[10]!
  let b30 ← parseNat tokens[11]!
  let b32 ← parseNat tokens[12]!
  let b33 ← parseNat tokens[13]!
  let b39 ← parseNat tokens[14]!
  let _pad ← parseNat tokens[15]!
  let mode ← mkMode route true true 0
  let h := Native.header mode
  let ident := mkIdentity "T" size align true
  let agr : Agreement :=
    { route := "r", expected := ident, built := ident, encoding := 0, release := none,
      peerGeneration := 0, deployment := ⟨none, []⟩,
      path := .direct ⟨some 2, 2, false, 2⟩, copyService := none }
  let bs := mkFrameBytes flen b4 b28 b29 b30 b32 b33 b39
  let admStr := match Native.admittedExtent mode agr outerLen with
    | none => "none"
    | some x => admittedStr x
  let selStr := match Native.select mode agr bs with
    | none => "none"
    | some br => branchStr br
  let wbrStr :=
    if bs.length < h then "err_length"
    else branchStr (Native.writeBranch h bs)
  let wextVal := Native.writeExtent agr h .value
  let wextHdr := Native.writeExtent agr h .headerOnly
  let extBrStr :=
    match extKind with
    | .value => branchStr (Native.AdmittedExtent.branch .value bs)
    | .header =>
      if bs.length < 48 then "err_length"
      else branchStr (Native.AdmittedExtent.branch .header bs)
    | .tie =>
      if bs.length < 48 then "err_length"
      else branchStr (Native.AdmittedExtent.branch .tie bs)
  let stageStr :=
    if bs.length != 48 then "none"
    else branchStr (Native.AdmittedExtent.branch .tie bs)
  return s!"branch {id} {h} {admStr} {selStr} {wbrStr} {wextVal} {wextHdr} {extBrStr} {stageStr}"

private def evalWait (tokens : Array String) : Except String String := do
  if tokens.size != 16 then throw s!"wait: expected 16 tokens, got {tokens.size}"
  let id := tokens[1]!
  let route ← parseNat tokens[2]!
  let mode ← mkMode route true true 0
  let w ← parseWait tokens 3
  let sig ← parseSignal (← parseNat tokens[9]!)
  let prog ← parseProgress (← parseNat tokens[10]!)
  let nested ← parseProgress (← parseNat tokens[11]!)
  let owner ← parseOwner (← parseNat tokens[12]!)
  let imm ← parseBool tokens[13]!
  let shape ← parseShape (← parseNat tokens[14]!)
  let _pad ← parseNat tokens[15]!
  let live := w.live
  let adv := Native.advance w sig
  let wall := Native.wallReading w
  let set := Native.settle prog w sig
  let setN := Native.settleNested prog w nested
  let failed := prog.isFailed
  let evOk := Native.eventOK mode w
  let relOwner := Rpc.returnOwner owner imm
  let exposes := shape.value
  return s!"wait {id} {bStr live} {progressStr adv} {optNatStr wall} {progressStr set} {progressStr setN} {bStr failed} {bStr evOk} {ownerStr relOwner} {bStr exposes}"

private def evalPipe (tokens : Array String) : Except String String := do
  if tokens.size != 44 then throw s!"pipe: expected 44 tokens, got {tokens.size}"
  let id := tokens[1]!
  let route ← parseNat tokens[2]!
  let size ← parseNat tokens[3]!
  let align ← parseNat tokens[4]!
  let enc ← parseNat tokens[5]!
  let wfp ← parseNat tokens[6]!
  let wgen ← parseNat tokens[7]!
  let wsel ← parseOptNat tokens[8]!
  let pathKind ← parseNat tokens[9]!
  let dest ← parseNat tokens[10]!
  let dcap ← parseNat tokens[11]!
  let base ← parseNat tokens[12]!
  let cap ← parseNat tokens[13]!
  let init ← parseNat tokens[14]!
  let gen ← parseNat tokens[15]!
  let plen ← parseNat tokens[16]!
  let pres ← parseBool tokens[17]!
  let excl ← parseBool tokens[18]!
  let fenc ← parseNat tokens[19]!
  let hasFw ← parseBool tokens[20]!
  let fwfp ← parseNat tokens[21]!
  let fwgen ← parseNat tokens[22]!
  let fwsel ← parseOptNat tokens[23]!
  let wait ← parseWait tokens 24
  let senderDecl ← parseBool tokens[30]!
  let tieMatch ← parseBool tokens[31]!
  let callDl ← parseNat tokens[32]!
  let respCr ← parseOptNat tokens[33]!
  let respTtl ← parseOptNat tokens[34]!
  let imgLen ← parseNat tokens[35]!
  let b29 ← parseNat tokens[36]!
  let b30 ← parseNat tokens[37]!
  let imm ← parseBool tokens[38]!
  let imgAddr ← parseNat tokens[39]!
  let _r2 ← parseNat tokens[40]!
  let _r3 ← parseNat tokens[41]!
  let _r4 ← parseNat tokens[42]!
  let _r5 ← parseNat tokens[43]!

  if !(base ≠ 0 && init ≤ cap && base + cap ≤ u64Max) then
    return s!"pipe {id} frame_err_storage"

  let mode ← mkMode route senderDecl tieMatch callDl
  let h := Native.header mode
  let exp := mkIdentity "T" size align true
  let dep : Rpc.Deployment := if route == 0 then ⟨none, []⟩ else ⟨some enc, []⟩
  let rel : Option Release :=
    if route == 0 then none
    else some ⟨exp, enc, if size == 0 then [] else [⟨0, size⟩], Native.NativeProfile.v1.name⟩
  let path : Path :=
    if pathKind == 0 then .direct ⟨some 3, 2, false, 2⟩
    else .copy dest dcap true true
  let agr : Agreement :=
    { route := "r", expected := exp, built := exp, encoding := enc, release := rel,
      peerGeneration := wgen, deployment := dep, path := path, requiredHash := wsel,
      copyService := none }
  if (Native.setup agr h).isSome then
    throw s!"pipe {id}: expected valid wire setup"
  let writerOpt : Option Writer :=
    if hasFw then
      let wid := if fwfp == wfp then exp else { exp with typeID := "Mismatch" }
      some ⟨wid, fwgen, fwsel⟩
    else none
  let pktBytes := mkFrameBytes plen 0 3 b29 b30 0 0 0
  let imgBytes := mkFrameBytes imgLen 0 3 b29 b30 0 0 0
  let frm : Frame :=
    { packet := { bytes := pktBytes, sender := mkSender, status := none,
                  encoding := fenc, present := pres },
      base := base, capacity := cap, writer := writerOpt, generation := gen,
      initialized := init, exclusive := excl, records := .owned }
  let rangeSafe : Bool :=
    decide (base + cap ≤ u64Max) &&
      match path with
      | .direct _ => true
      | .copy d dc _ _ => decide (d + dc ≤ u64Max)

  let innerAddr := Native.judgedAddress agr frm + Native.offset agr h
  let vidStr : String :=
    match Native.valueIdentity mode agr frm with
    | .error why => s!"err_{refusalStr why}"
    | .ok () => if innerAddr ≤ u64Max then "ok" else "err_storage"

  let screenErr : Option Refusal :=
    match mode with
    | .plain =>
      if Native.eventOK .plain wait then none else some .deadline
    | .ingress t =>
      match Rpc.screen t.plan frm.packet.sender (fun _ => Native.eventOK mode wait)
          (fun _ => frm.packet.present && frm.packet.encoding == agr.encoding) (fun _ => ()) with
      | .missing => some .membership
      | .expired => some .deadline
      | .unprotected => some .unprotected
      | .checked () => none
    | .reply c tie =>
      if (Rpc.correlate c tie).isNone then some .tie
      else if !member c.plan frm.packet.sender then some .membership
      else
        match Rpc.timeVerdict c.deadline
            ⟨Native.wallReading wait, respCr, respTtl, Native.eventOK mode wait⟩ with
        | .clockFailed => some .clock
        | .callExpired => some .deadline
        | .responseAged => some .responseAge
        | .operationExpired => some .operation
        | .onTime =>
          if frm.packet.present && frm.packet.encoding == agr.encoding then none
          else some .unprotected

  let judgedAddr := Native.judgedAddress agr frm
  let judgedCap := match path with
    | .direct _ => cap
    | .copy _ dc _ _ => dc
  let addrTieOk : Bool :=
    decide (imgAddr ≠ 0 ∧ imgAddr = judgedAddr ∧ imgBytes.length ≤ judgedCap ∧
      imgAddr + imgBytes.length ≤ u64Max)

  let evalAdmission : Except (Option Native.AdmittedExtent × String) (Native.AdmittedExtent × Branch) :=
    let preRes : Except Refusal Native.AdmittedExtent :=
      if !rangeSafe then
        if h == 0 then
          if !frm.packet.present then .error .missingPayload
          else if frm.packet.encoding != agr.encoding then .error .encoding
          else .error .storage
        else .error .storage
      else
        match Native.precopy mode agr frm with
        | .error why => .error why
        | .ok x =>
          if x == .value && u64Max < innerAddr then .error .storage
          else .ok x
    match preRes with
    | .error why => .error (none, refusalStr why)
    | .ok x =>
      if imgBytes.length != frm.packet.bytes.length then
        .error (some x, "length")
      else if !addrTieOk then
        .error (some x, "storage")
      else if (x == .header || x == .tie) && imgBytes.length < 48 then
        .error (some x, "length")
      else
        match Native.postcopy mode agr frm x imgBytes with
        | .error why => .error (some x, refusalStr why)
        | .ok br =>
          if x == .tie && br == .value && u64Max < innerAddr then
            .error (some x, "storage")
          else .ok (x, br)

  let screenStage : String :=
    match screenErr with
    | some why =>
      let rep := Native.assessWithAge mode agr frm (Native.wallReading wait)
        (fun _ => Native.eventOK mode wait) respCr respTtl
      let acq := Native.borrow mode agr frm wait respCr respTtl
      let outcomeMatches := match rep.outcome with
        | .error w => w == why
        | .ok _ => false
      if outcomeMatches && acq.loan.isNone then
        s!"scr_err:{refusalStr why}"
      else
        s!"scr_mismatch:{refusalStr why}"
    | none =>
      match evalAdmission with
      | .error (none, why) => s!"pre_err:{why}"
      | .error (some x, why) => s!"post_err:{admittedStr x}:{why}"
      | .ok (x, br) =>
        match mode with
        | .plain =>
          let acq := Native.borrow .plain agr frm wait respCr respTtl
          match acq.loan with
          | none => "borrow_missing_loan"
          | some (_, l) =>
            let lRel := Native.release l imm
            s!"lease:{admittedStr x}:{branchStr br}:{ownerStr l.owner}:{ownerStr lRel.owner}:{l.identity.base}:{l.identity.generation}:{l.identity.backing}:{l.headerLen}"
        | .ingress _ | .reply _ _ =>
          s!"iss_err:{admittedStr x}:{branchStr br}:protected_profile"

  let unscrStage : String :=
    match evalAdmission with
    | .error (_, why) => s!"unscr_err:{why}"
    | .ok _ => "unscr_refused"

  return s!"pipe {id} {vidStr} {screenStage} {unscrStage}"

private def evalTx (tokens : Array String) : Except String String := do
  if tokens.size != 20 then throw s!"tx: expected 20 tokens, got {tokens.size}"
  let id := tokens[1]!
  let route ← parseNat tokens[2]!
  let h ← routeHeader route
  let size ← parseNat tokens[3]!
  let align ← parseNat tokens[4]!
  let tpKind ← parseNat tokens[5]!
  let addr ← parseNat tokens[6]!
  let talign ← parseNat tokens[7]!
  let rf ← parseBool tokens[8]!
  let stKind ← parseNat tokens[9]!
  let capOv ← parseNat tokens[10]!
  let flen ← parseNat tokens[11]!
  let b4 ← parseNat tokens[12]!
  let b28 ← parseNat tokens[13]!
  let b29 ← parseNat tokens[14]!
  let b30 ← parseNat tokens[15]!
  let b32 ← parseNat tokens[16]!
  let b33 ← parseNat tokens[17]!
  let b39 ← parseNat tokens[18]!
  let _pad ← parseNat tokens[19]!
  let exp := mkIdentity "T" size align true
  let enc := if route == 0 then 0 else 0xf001
  let dep : Rpc.Deployment := if route == 0 then ⟨none, []⟩ else ⟨some enc, []⟩
  let rel : Option Release :=
    if route == 0 then none
    else some ⟨exp, enc, if size == 0 then [] else [⟨0, size⟩], Native.NativeProfile.v1.name⟩
  let agr : Agreement :=
    { route := "r", expected := exp, built := exp, encoding := enc, release := rel,
      peerGeneration := 0, deployment := dep,
      path := .direct ⟨some 3, 2, false, 2⟩, copyService := none }
  if (Native.setup agr h).isSome then
    throw s!"tx {id}: expected valid wire setup"
  let tp : Transport :=
    match tpKind with
    | 0 => .zeroCopy
    | 1 => .owned
    | _ => .forwarding addr talign rf
  let bs := mkFrameBytes flen b4 b28 b29 b30 b32 b33 b39
  let dummyPart : Partition := ⟨.value, [], [], []⟩
  let tx : Tx :=
    match stKind with
    | 0 => .pending
    | 1 => .granted tp capOv
    | 2 => .initialized tp bs dummyPart
    | 3 => .sent 0
    | _ => .returned
  let fwdOk := Native.forwardingOK agr h tp
  let grantStr :=
    match tx with
    | .pending => s!"ok:{Native.extent agr h}"
    | _ => "err"
  let writeStr :=
    match Native.writeOnce tx agr h bs with
    | some (.initialized _ outBs part) => s!"ok:{outBs.length}:{branchStr part.branch}"
    | _ => "err"
  let xmitStr :=
    match Native.transmit tx with
    | some (.sent copies) => s!"ok:{copies}"
    | _ => "err"
  let abandStr :=
    match Native.abandon tx with
    | some .returned => "ok"
    | _ => "err"
  return s!"tx {id} {bStr fwdOk} {grantStr} {writeStr} {xmitStr} {abandStr}"

private def evalProt (tokens : Array String) : Except String String := do
  if tokens.size != 13 then throw s!"prot: expected 13 tokens, got {tokens.size}"
  let id := tokens[1]!
  let route ← parseNat tokens[2]!
  let size ← parseNat tokens[3]!
  let align ← parseNat tokens[4]!
  let expectedSender ← parseNat tokens[5]!
  let altSender ← parseNat tokens[6]!
  let clientId ← parseNat tokens[7]!
  let sentCounter ← parseNat tokens[8]!
  let sentInc ← parseNat tokens[9]!
  let outerStatus ← parseInt tokens[10]!
  let bs ← parseHexBytes tokens[11]!
  let noPlainView ← parseBool tokens[12]!

  if route == 0 then
    if noPlainView then throw s!"prot {id}: plain route unexpectedly hid plain_image"
    return s!"prot {id} err:plain_profile"
  if !noPlainView then
    throw s!"prot {id}: protected route leaked plain_image before CRC"

  let h ← routeHeader route
  let kind : E2E.Kind := match route with
    | 1 => .topic
    | 2 => .request
    | _ => .response
  let exp := mkIdentity "T" size align true
  let spans : List Span := [⟨0, 8⟩, ⟨16, 8⟩]
  let rel : Option Release := some ⟨exp, 0xf001, spans, Native.NativeProfile.v1.name⟩
  let agr : Agreement :=
    { route := "r", expected := exp, built := exp, encoding := 0xf001, release := rel,
      peerGeneration := 7, deployment := ⟨some 0xf001, []⟩,
      path := .direct ⟨some 3, 2, false, 2⟩, copyService := none }
  let nums : E2E.Numbers := { expected := expectedSender, declared := [expectedSender, altSender] }
  let brOpt : Option Branch :=
    match route with
    | 3 => Native.selectResponse (Native.extent agr 48) bs
    | _ => if bs.length == Native.extent agr h then some .value else none
  let some br := brOpt | return s!"prot {id} err:wire_corrupt"
  let resultByte := E2E.field bs 29 1
  let rowOk : Bool :=
    match route with
    | 3 => decide (br = .value ↔ resultByte = 0)
    | _ => true
  let inner : Bytes := if br == .value then Native.meaningful agr h bs else []
  if !E2E.integrity kind bs inner rowOk then
    return s!"prot {id} err:wire_corrupt"
  if let some why := E2E.classifyID nums (E2E.field bs 0 4) then
    return s!"prot {id} err:{faultStr why}"
  if route == 3 then
    let call : E2E.Call :=
      { clientID := clientId, sent := ⟨sentCounter, sentInc⟩, commstatus := outerStatus }
    match Rpc.checkEcho call bs with
    | some .misaddressed => return s!"prot {id} err:misaddressed"
    | some .stale => return s!"prot {id} err:stale"
    | some .wrongCall => return s!"prot {id} err:wrong_call"
    | some _ => return s!"prot {id} err:outer_status"
    | none =>
      if br == .headerOnly then
        let tag := match resultByte with
          | 1 => "non_value_failed"
          | 2 => "non_value_final"
          | _ => "non_value_advisory"
        return s!"prot {id} err:{tag}"
  let o1 := Rpc.Owner.held
  let o2 := Rpc.returnOwner o1 true
  return s!"prot {id} ok:{h}:{ownerStr o1}:{ownerStr o2}:{encodeHexBytes inner}"

private def evalLine (line : String) : Except String String := do
  let tokens := (line.splitOn " ").filter (!·.isEmpty) |>.toArray
  if tokens.isEmpty then throw "empty line"
  match tokens[0]! with
  | "geom" => evalGeom tokens
  | "setup" => evalSetup tokens
  | "access" => evalAccess tokens
  | "branch" => evalBranch tokens
  | "wait" => evalWait tokens
  | "pipe" => evalPipe tokens
  | "tx" => evalTx tokens
  | "prot" => evalProt tokens
  | tag => throw s!"unknown vector kind: {tag}"

end UpWireNativeDrt

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  let mut lineNo : Nat := 0
  for raw in input.splitOn "\n" do
    lineNo := lineNo + 1
    let trimmed := raw.trimAscii.toString
    if !trimmed.isEmpty then
      match UpWireNativeDrt.evalLine trimmed with
      | .ok out => IO.println out
      | .error msg =>
        IO.eprintln s!"DRT_ORACLE_ERROR line {lineNo}: {msg}"
        return 1
  return 0
