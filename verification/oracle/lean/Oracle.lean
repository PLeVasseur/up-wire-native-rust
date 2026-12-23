-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Spec.Profile.Wires.Native

/-!
# G10 Lean runner for up-wire-native C2 (up-verify-harness `check-oracle`)

Evaluates the pinned specification directly: `UPProtocol.Spec.Wires.{Native,Lease}` (reached through
`UPProtocol.Spec.Profile.Wires.Native`, the root import) and, for the `PADMIT` family, the profile
refinement `UPProtocol.Profile.Wires.Native.admittedLength`. There is no Aeneas dependency.

Reads `<case-id>\t<op>\t<arg>...` vectors (decimal integers from the harness SplitMix64 corpus) on
stdin. `expand` turns the primitive arguments into the structured input fields of one family
(agreement, arrival frame, header image, wait, transport) with the same arithmetic as
`../runner.rs`; the expanded fields are printed as `in=` so the construction itself is
cross-checked. Each row is `<case-id>\t<op>\tin=<fields>\tout=<result>\tbranch=<label>`.
-/

open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native

def hexVal (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then 10 + (c.toNat - 'a'.toNat) else 0

def parseHex (s : String) : Bytes :=
  let rec go : List Char → Bytes
    | a :: b :: rest => BitVec.ofNat 8 (hexVal a * 16 + hexVal b) :: go rest
    | _ => []
  go (s.toList.drop 1)

def nat (s : String) : Nat := s.toNat!
def optNat (s : String) : Option Nat := if s == "-" then none else some s.toNat!
def showOpt : Option Nat → String
  | none => "-"
  | some n => toString n
def bstr (b : Bool) : String := if b then "1" else "0"

def plan (k : UMessageType) : Plan :=
  { key := { kind := k, resource := 0, sink := none, locality := .missing }, senders := [],
    configured := .unconfigured }

def lim : Replay.Limit := ⟨1, by decide, by decide⟩

def table (k : UMessageType) : Replay.Table :=
  { plan := plan k, policy := fun _ => { route := .topic, increasing := false, strict := false, limit := lim } }

def client : Rpc.Client :=
  { tenure := ⟨0, 0, 0⟩, plan := plan .response, clientID := 0, sent := ⟨0, 0⟩, deadline := 0 }

def modeOf : Nat → Mode
  | 0 => .plain
  | 1 => .ingress (table .publish)
  | 2 => .ingress (table .request)
  | _ => .reply client ⟨0, 0, 0⟩

def atomOf : Nat → Atom
  | 0 => .u8 | 1 => .i8 | 2 => .u16 | 3 => .i16 | 4 => .u32 | 5 => .i32 | 6 => .f32
  | 7 => .u64 | 8 => .i64 | _ => .f64

def pathOf (f : Array String) (i : Nat) : Path :=
  if nat f[i]! == 0 then
    .direct ⟨optNat f[i+1]!, nat f[i+2]!, nat f[i+3]! == 1, nat f[i+4]!⟩
  else .copy (nat f[i+1]!) (nat f[i+2]!) (nat f[i+3]! == 1) (nat f[i+4]! == 1)

/-- Agreement realising the 21 agreement fields starting at `i`. -/
def agreementOf (f : Array String) (i : Nat) : Agreement :=
  let sz := nat f[i+1]!
  let al := nat f[i+2]!
  let enc := nat f[i+3]!
  let decl := nat f[i+7]!
  let lay : Layout := if decl == 0 then (if sz == 0 then .empty else .scalar .u8 sz sz)
    else .scalar .u8 (sz + 1) sz
  let expected : Identity := ⟨"T", sz, al, lay, "abi", true⟩
  let built := if nat f[i+6]! == 0 then expected else { expected with typeID := "U" }
  let spans : List Span := if sz == 0 then [] else [⟨0, sz⟩]
  let release : Option Release := match nat f[i+8]! with
    | 0 => some ⟨expected, enc, spans, "e2e-native-v1"⟩
    | 1 => none
    | _ => some ⟨expected, enc, [⟨0, sz + 1⟩], "e2e-native-v1"⟩
  let dep : Rpc.Deployment := match nat f[i+4]! with
    | 0 => ⟨some (nat f[i+5]!), []⟩
    | 1 => ⟨none, []⟩
    | _ => ⟨some 1, []⟩
  let svc : Option (Nat × Nat) := if nat f[i+15]! == 0 then none else some (nat f[i+16]!, nat f[i+17]!)
  { route := "r", expected, built, encoding := enc, release, peerGeneration := nat f[i+19]!,
    deployment := dep, path := pathOf f (i + 9), requiredHash := optNat f[i+20]!, copyService := svc }

/-- Frame realising the 12 frame fields starting at `j`; `bytes` overrides the zero payload. -/
def frameOf (a : Agreement) (fp : Nat) (f : Array String) (j : Nat) (bytes : Option Bytes) : Frame :=
  let plen := nat f[j+4]!
  let writer : Option Writer := if nat f[j+8]! == 0 then none else
    some { identity := if nat f[j+9]! == fp then a.expected else { a.expected with typeID := "W" },
           generation := nat f[j+10]!, hash := optNat f[j+11]! }
  { packet := { bytes := bytes.getD (List.replicate plen 0), sender := ⟨"", 0, 0, 0, 0⟩, status := none,
                encoding := nat f[j+7]!, present := nat f[j+5]! == 1 },
    base := nat f[j]!, capacity := nat f[j+1]!, writer, generation := nat f[j+3]!,
    initialized := nat f[j+2]!, exclusive := nat f[j+6]! == 1, records := .owned }

def branchStr : Branch → String
  | .value => "value"
  | .headerOnly => "headerOnly"

def extentStr : AdmittedExtent → String
  | .value => "value"
  | .header => "header"
  | .tie => "tie"

def admittedOf : Nat → AdmittedExtent
  | 0 => .value
  | 1 => .header
  | _ => .tie

def causeStr : SetupCause → String
  | .layout => "layout" | .identifier => "identifier" | .header => "header" | .extent => "extent"
  | .spans => "spans" | .path => "path"

def refusalStr : Refusal → String
  | .missingPayload => "missingPayload" | .encoding => "encoding" | .storage => "storage"
  | .length => "length" | .writer => "writer" | .setup i => "setup:" ++ causeStr i.cause
  | .tie => "tie" | .membership => "membership" | .clock => "clock"
  | .deadline => "deadline" | .responseAge => "responseAge" | .operation => "operation"
  | .unprotected => "unprotected"
  | .wire _ | .misaddressed | .stale | .wrongCall | .outerStatus | .replay _ | .metadata => "wire"

/-! ## Protected borrowing fixtures for `ISSUE` (`Native.borrow`) -/

def issueTopicId : Nat := 0xd10baa8f
def issueReqId : Nat := 0x8f330a12
def issueRespId : Nat := 0x6ebfb1f3

def issueTopicKey : RouteKey :=
  { kind := .publish, resource := 0x8000, sink := none, locality := .explicitNone }
def issueTopicSender : RawSource := ⟨"", 1, 1, 1, 0x8000⟩
def issueTopicOutsider : RawSource := ⟨"", 9, 1, 1, 0x8000⟩
def issueTopicRel : Relation :=
  { role := "pub", sender := issueTopicSender, key := issueTopicKey, configured := .unconfigured }
def issueTopicTable (empty : Bool) : Replay.Table :=
  { plan := { key := issueTopicKey, senders := if empty then [] else [issueTopicRel],
              configured := .unconfigured },
    policy := fun _ => { route := .topic, increasing := false, strict := false, limit := lim } }

def issueReqSink : RawSource := ⟨"", 2, 1, 1, 1⟩
def issueReqKey : RouteKey :=
  { kind := .request, resource := 1, sink := some issueReqSink, locality := .explicitNone }
def issueReqSender : RawSource := ⟨"", 1, 1, 1, 0⟩
def issueReqOutsider : RawSource := ⟨"", 9, 1, 1, 0⟩
def issueReqRel : Relation :=
  { role := "cli", sender := issueReqSender, key := issueReqKey, configured := .unconfigured }
def issueReqTable (empty : Bool) : Replay.Table :=
  { plan := { key := issueReqKey, senders := if empty then [] else [issueReqRel],
              configured := .unconfigured },
    policy := fun _ => { route := .request, increasing := false, strict := false, limit := lim } }

def issueRespKey : RouteKey :=
  { kind := .response, resource := 1, sink := none, locality := .explicitNone }
def issueRespSender : RawSource := ⟨"", 2, 1, 1, 1⟩
def issueRespOutsider : RawSource := ⟨"", 9, 1, 1, 1⟩
def issueRespRel : Relation :=
  { role := "srv", sender := issueRespSender, key := issueRespKey, configured := .unconfigured }
def issueRespClient (empty : Bool) : Rpc.Client :=
  { tenure := ⟨1, 7, 1⟩,
    plan := { key := issueRespKey, senders := if empty then [] else [issueRespRel],
              configured := .unconfigured },
    clientID := issueReqId, sent := ⟨0, 0⟩, deadline := 100 }

def issueModeOf (prof tieOk memberMode : Nat) : Mode :=
  let empty := memberMode == 1
  match prof with
  | 0 => .plain
  | 1 => .ingress (issueTopicTable empty)
  | 2 => .ingress (issueReqTable empty)
  | _ => .reply (issueRespClient empty) (if tieOk == 1 then ⟨1, 7, 1⟩ else ⟨1, 7, 2⟩)

def issueSenderOf (prof memberMode : Nat) : RawSource :=
  let outsider := memberMode == 2
  match prof with
  | 0 => ⟨"", 0, 0, 0, 0⟩
  | 1 => if outsider then issueTopicOutsider else issueTopicSender
  | 2 => if outsider then issueReqOutsider else issueReqSender
  | _ => if outsider then issueRespOutsider else issueRespSender

def issueWaitOf (timeMode : Nat) : Wait :=
  match timeMode with
  | 5 => .idle
  | 1 => .bounded ⟨100, some 50⟩ (some ⟨100, none⟩)
  | 2 => .bounded ⟨100, some 50⟩ (some ⟨100, some 101⟩)
  | 3 => .bounded ⟨100, some 50⟩ (some ⟨100, some 90⟩)
  | 4 => .bounded ⟨100, some 101⟩ (some ⟨100, some 50⟩)
  | _ => .bounded ⟨100, some 50⟩ (some ⟨100, some 50⟩)

def progressStr : Progress → String
  | .pending => "pending" | .success => "success" | .failed => "progressFailed" | .expired => "expired"
  | .cancelled => "cancelled" | .reportedLoss => "reportedLoss"

def progressOf : Nat → Progress
  | 0 => .pending | 1 => .success | 2 => .failed | 3 => .expired | 4 => .cancelled | _ => .reportedLoss

def signalOf : Nat → Signal
  | 0 => .accepted | 1 => .sendFailure | 2 => .cancel | 3 => .wake | 4 => .peerLoss | _ => .shutdown

def boundOf {c : Clock} (l o : String) : Bound c := ⟨nat l, optNat o⟩

def waitOf (f : Array String) (i : Nat) : Wait :=
  if nat f[i]! == 0 then .idle
  else .bounded (boundOf f[i+1]! f[i+2]!) (if nat f[i+3]! == 0 then none else some (boundOf f[i+4]! f[i+5]!))

def transportOf (f : Array String) (i : Nat) : Transport :=
  match nat f[i]! with
  | 0 => .zeroCopy
  | 1 => .owned
  | _ => .forwarding (nat f[i+1]!) (nat f[i+2]!) (nat f[i+3]! == 1)

def transportStr : Transport → String
  | .zeroCopy => "zeroCopy"
  | .owned => "owned"
  | .forwarding a b r => s!"fwd:{a}:{b}:{bstr r}"

def txOf (k : Nat) (t : Transport) (n : Nat) : Tx :=
  match k with
  | 0 => .pending
  | 1 => .granted t n
  | 2 => .initialized t [] ⟨.value, [], [], []⟩
  | 3 => .sent n
  | _ => .returned

def txStr : Option Tx → String
  | none => "none"
  | some .pending => "pending"
  | some (.granted t n) => s!"granted:{transportStr t}:{n}"
  | some (.initialized t bs p) => s!"init:{transportStr t}:{bs.length}:{branchStr p.branch}"
  | some (.sent c) => s!"sent:{c}"
  | some .returned => "returned"

def ownerStr : Rpc.Owner → String
  | .held => "held" | .deferred => "deferred" | .returned => "returned"

def ownerOf : Nat → Rpc.Owner
  | 0 => .held | 1 => .deferred | _ => .returned

def basicAgreement (sz al : Nat) : Agreement :=
  agreementOf #["0", toString sz, toString al, "0", "1", "0", "0", "0", "1", "0", "-", "0", "0", "0", "0",
    "0", "0", "0", "0", "0", "-"] 0

/-- `Native.setup` with the ceiling as a parameter: the pinned definition has the literal 8192 here.
`SETUPC` rows at 8192 are answered by the pinned `setup` and compared with this transcription. -/
def setupFor (ceiling : Nat) (a : Agreement) (h : Nat) : Option SetupCause :=
  if !supportedHeader h then some .header
  else if a.expected ≠ a.built ∨ a.expected.alignment = 0 then some .layout
  else if (h = 0 ∧ ¬(0xf000 ≤ a.encoding ∧ a.encoding ≤ 0xfffe ∨ a.encoding = 0)) ∨
      (h ≠ 0 ∧ (¬a.deployment.valid ∨ a.deployment.native ≠ some a.encoding)) then
    some .identifier
  else if h ≠ 0 ∧ extent a h > ceiling then some .extent
  else if !eligiblePath a h then some .path
  else match flatten [] 0 a.expected.size a.expected.layout with
    | none => some .layout
    | some fs =>
      if h = 0 then none
      else match a.release with
        | none => some .spans
        | some r => if complete a r fs then none else some .spans

/-- The guard at which `Native.writeOnce` stops, in the order the crate reports it. -/
def writeRefusal (tx : Tx) (a : Agreement) (h : Nat) (bs : Bytes) : String :=
  match tx with
  | .granted path n =>
    let br := writeBranch h bs
    if !forwardingOK a h path then "forwarding"
    else if n ≠ extent a h then "capacity"
    else if bs.length ≠ writeExtent a h br ∨ bs.length > n then "length"
    else "responseHeader"
  | _ => "wrongPhase"

def txOut (refusal : String) : Option Tx → String
  | none => "none:" ++ refusal
  | t => txStr t

/-- `Native.preflight` on a separately supplied image: the frame declares `f[j+4]` octets. Metadata
refusals come first, then any length mismatch, then the pinned result on the frame's own bytes. -/
def preflightOut (m : Mode) (a : Agreement) (declared own : Frame) : Except Refusal Branch :=
  if own.packet.bytes.length = declared.packet.bytes.length then Native.preflight m a own
  else match Native.precopy m a declared with
    | .error why => .error why
    | .ok _ => .error .length

def setupOut (a : Agreement) (m : Mode) : Option String :=
  (setup a (header m)).map fun i => "SETUP:" ++ causeStr i.cause


/-! ## Profile family -/

def profileModeOf : Nat → Profile.Wires.Native.ProfileMode
  | 0 => .plain
  | _ => .reply client ⟨⟨0, 0, 0⟩, true, true⟩

/-- Full pinned borrow result and the C2 observation, respectively. Setup
refusals precede borrowing. Earlier refusals survive unchanged. Only protected
wire results and protected successes are outside Plain-only issuance. -/
def issueResults (f : Array String) : String × String :=
  let prof := nat f[1]!
  let a := agreementOf f 1
  let tieOk := nat f[35]!
  let memberMode := nat f[36]!
  let timeMode := nat f[37]!
  let outerSt := (optNat f[38]!).map Int32.ofNat
  let m := issueModeOf prof tieOk memberMode
  let baseFr := frameOf a (nat f[19]!) f 22 (some (parseHex f[34]!))
  let fr : Frame := { baseFr with packet := { baseFr.packet with
    sender := issueSenderOf prof memberMode, status := outerSt } }
  let w := issueWaitOf timeMode
  let created : Option Nat := if prof == 3 then some 40 else none
  let ttl : Option Nat := if prof == 3 then some 20 else none
  let show_ := fun (k : Key) (o : Rpc.Owner) (l : Identity) (h : Nat) =>
    s!"lease:{ownerStr o}:{k.base}:{k.generation}:{k.backing}:{l.size}:{l.alignment}:{h}"
  let both := fun (out : String) => (out, out)
  let afterAdmission := fun (out : String) =>
    (out, if prof == 0 then out else "ERR:protected")
  match setupOut a m with
  | some refusal => both refusal
  | none =>
    let acq := Native.borrow m a fr w created ttl
    match acq.report.outcome, acq.loan with
    | .error r, none =>
      let refusal := "ERR:" ++ refusalStr r
      match r with
      | .wire _ | .misaddressed | .stale | .wrongCall | .outerStatus | .replay _ | .metadata =>
        afterAdmission refusal
      | _ => both refusal
    | .error _, some _ => both "BUG_LOAN_ON_ERROR"
    | .ok shape, some (_, l) =>
      if shape.value && l.owner == .held && l.bytes == fr.packet.bytes then
        afterAdmission (show_ l.identity l.owner l.layout l.headerLen)
      else both "BUG_INVALID_LOAN"
    | .ok shape, none =>
      if !shape.value then afterAdmission "none" else both "BUG_NOLOAN_VALUE"

def run (f : Array String) : String :=
  let fam := f[0]!
  let body : String := match fam with
  | "OFFSET" =>
    let a := basicAgreement (nat f[1]!) (nat f[2]!)
    let h := nat f[3]!
    s!"{offset a h} {extent a h} {bstr (decide (extent a h > nat f[4]!))}"
  | "WIDTH" => toString (width (atomOf (nat f[1]!)))
  | "ORDERED" =>
    let n := nat f[2]!
    let spans := (List.range n).map fun k => (⟨nat f[3 + 2*k]!, nat f[4 + 2*k]!⟩ : Span)
    bstr (ordered (nat f[1]!) 0 spans)
  | "SUPPORTED" => bstr (supportedHeader (nat f[1]!))
  | "ADMIT" =>
    let m := modeOf (nat f[1]!)
    (admittedExtent m (basicAgreement (nat f[2]!) (nat f[3]!)) (nat f[4]!)).elim "-" extentStr
  | "PADMIT" =>
    bstr (Profile.Wires.Native.admittedLength (profileModeOf (if nat f[1]! == 0 then 0 else 1))
      (basicAgreement (nat f[2]!) (nat f[3]!)) (nat f[4]!))
  | "SELRESP" => (selectResponse (nat f[1]!) (parseHex f[2]!)).elim "-" branchStr
  | "SELECT" =>
    (Native.select (modeOf (nat f[1]!)) (basicAgreement (nat f[2]!) (nat f[3]!)) (parseHex f[4]!)).elim "-" branchStr
  | "BRANCH" => branchStr ((admittedOf (nat f[1]!)).branch (parseHex f[2]!))
  | "WBRANCH" => branchStr (writeBranch (header (modeOf (nat f[1]!))) (parseHex f[2]!))
  | "WEXTENT" =>
    let br : Branch := if nat f[4]! == 0 then .value else .headerOnly
    toString (writeExtent (basicAgreement (nat f[2]!) (nat f[3]!)) (header (modeOf (nat f[1]!))) br)
  | "TRUST" => bstr (Trust.eligible ⟨optNat f[1]!, nat f[2]!, nat f[3]! == 1, nat f[4]!⟩)
  | "PERMIT" =>
    let a := agreementOf f 1
    bstr (permitted a.path a (frameOf a (nat f[19]!) f 22 none))
  | "STORAGE" =>
    let a := basicAgreement 0 1
    bstr (storageOK a (frameOf a 0 f 1 none))
  | "JUDGED" =>
    let a := agreementOf f 1
    toString (judgedAddress a (frameOf a (nat f[19]!) f 22 none))
  | "KEY" =>
    let a := agreementOf f 1
    let k := key (frameOf a (nat f[19]!) f 22 none) a.path
    s!"{k.base} {k.generation} {k.backing}"
  | "TIMELY" => bstr (timely (boundOf (c := .monotonic) f[1]! f[2]!))
  | "ADVANCE" =>
    let w := waitOf f 1
    s!"{bstr w.live} {progressStr (advance w (signalOf (nat f[7]!)))}"
  | "SETTLE" => progressStr (settle (progressOf (nat f[1]!)) (waitOf f 2) (signalOf (nat f[8]!)))
  | "NESTED" => progressStr (settleNested (progressOf (nat f[1]!)) (waitOf f 2) (progressOf (nat f[8]!)))
  | "EVENTOK" => bstr (eventOK (modeOf (nat f[1]!)) (waitOf f 2))
  | "WALL" => showOpt (wallReading (waitOf f 1))
  | "FAILED" => bstr (progressOf (nat f[1]!)).isFailed
  | "OWNER" => ownerStr (Rpc.returnOwner (ownerOf (nat f[1]!)) (nat f[2]! == 1))
  | "FWD" =>
    let a := basicAgreement (nat f[5]!) (nat f[6]!)
    bstr (forwardingOK a (nat f[7]!) (transportOf f 1))
  | "TRANSMIT" =>
    txOut (if nat f[1]! == 2 then "forwarding" else "wrongPhase")
      (Native.transmit (txOf (nat f[1]!) (transportOf f 2) (nat f[6]!)))
  | "ABANDON" => txOut "wrongPhase" (abandon (txOf (nat f[1]!) (transportOf f 2) (nat f[6]!)))
  | "SETUP" =>
    let a := agreementOf f 1
    (setupOut a (modeOf (nat f[1]!))).getD "OK"
  | "PRECOPY" =>
    let a := agreementOf f 1
    let m := modeOf (nat f[1]!)
    match setupOut a m with
    | some s => s
    | none => match Native.precopy m a (frameOf a (nat f[19]!) f 22 none) with
      | .ok x => "OK:" ++ extentStr x
      | .error r => "ERR:" ++ refusalStr r
  | "SETUPC" =>
    let a := agreementOf f 1
    let h := header (modeOf (nat f[1]!))
    let c := nat f[22]!
    if c ≥ 2 ^ 32 then "CEILING"
    else if c = 8192 ∧ setupFor c a h ≠ (setup a h).map SetupIssue.cause then "BADSPEC"
    else (setupFor c a h).elim "OK:1" fun why => "SETUP:" ++ causeStr why
  | "POSTCOPY" =>
    let a := agreementOf f 1
    let m := modeOf (nat f[1]!)
    let img := parseHex f[34]!
    let fr := frameOf a (nat f[19]!) f 22 (some img)
    match setupOut a m with
    | some s => s
    | none => match Native.precopy m a fr with
      | .error r => "PRE:" ++ refusalStr r
      | .ok x => match Native.postcopy m a fr x img with
        | .ok b => "OK:" ++ branchStr b
        | .error r => "ERR:" ++ refusalStr r
  | "PREFLIGHT" =>
    let a := agreementOf f 1
    let m := modeOf (nat f[1]!)
    let frame := fun bytes => frameOf a (nat f[19]!) f 22 bytes
    match setupOut a m with
    | some s => s
    | none => match preflightOut m a (frame none) (frame (some (parseHex f[34]!))) with
      | .ok b => "OK:" ++ branchStr b
      | .error r => "ERR:" ++ refusalStr r
  | "ISSUE" => (issueResults f).2
  | "CROSS" =>
    let (full, c2) := issueResults f
    let expected := if f[39]! == "0" then "lease:held:8256:17:8256:24:16:32" else "ERR:wire"
    if full == expected then c2 else "BUG_CROSS:" ++ full
  | "INIT" =>
    let a := agreementOf f 1
    let m := modeOf (nat f[1]!)
    match setupOut a m with
    | some s => s
    | none =>
      let tx := txOf (nat f[22]!) (transportOf f 23) (nat f[27]!)
      let bs := parseHex f[28]!
      txOut (writeRefusal tx a (header m) bs) (writeOnce tx a (header m) bs)
  | "STAGE" =>
    let bs := parseHex f[1]!
    if bs.length != 48 then "none" else branchStr (AdmittedExtent.branch .tie bs)
  | _ => "UNKNOWN"
  body

/-! ## Vector expansion (mirrors `runner.rs`) -/

def pk (xs : List Nat) (i : Nat) : Nat := xs[i % xs.length]!
def hdrOf (prof : Nat) : Nat := pk [0, 32, 48, 48] prof
def outerExtent (prof sz al : Nat) : Nat :=
  let h := hdrOf prof
  ((h + al - 1) / al) * al + sz
def u64max : Nat := 18446744073709551615
/-- Value size: raw values `≥ 9000` select one of 14 boundary sizes. -/
def szOf (raw : Nat) : Nat :=
  if raw ≥ 9000 then pk [0, 1, 2, 3, 4, 7, 8, 16, 24, 33, 48, 64, 300, 8000] raw else raw
def s (n : Nat) : String := toString n

def hexByte (b : Nat) : String :=
  let d := fun (k : Nat) => "0123456789abcdef".toList[k]!
  String.ofList [d (b / 16), d (b % 16)]

def hexs (bs : List Nat) : String := "x" ++ String.join (bs.map hexByte)

/-- Header image of `n` bytes from the 13 arguments at `h`. -/
def headerImage (a : Array Nat) (h n : Nat) (rpc : Bool) : List Nat := Id.run do
  let mut bs := List.replicate n 0
  if n ≥ 48 && rpc then
    bs := bs.set 28 (pk [3, 3, 3, 2] a[h]!)
    bs := bs.set 29 (pk [0, 0, 1, 2, 3, 4] a[h+1]!)
    let st := pk [0, 0, 1, 10, 16, 17, a[h+3]!] a[h+2]!
    bs := (bs.set 30 (st / 256)).set 31 (st % 256)
    bs := bs.set 32 (pk [0, 0, 1, 7, 8] a[h+4]!)
    if a[h+5]! == 0 then bs := bs.set (33 + a[h+6]! % 7) 1
    let l := if a[h+7]! == 9 then n + 1 else n
    bs := (((bs.set 4 (l / 16777216 % 256)).set 5 (l / 65536 % 256)).set 6 (l / 256 % 256)).set 7 (l % 256)
  if n > 0 then
    if a[h+8]! ≥ 1 then bs := bs.set (a[h+9]! % n) a[h+10]!
    if a[h+8]! ≥ 2 then bs := bs.set (a[h+11]! % n) a[h+12]!
  return bs

structure Agr where
  fields : List String
  prof : Nat
  sz : Nat
  al : Nat
  enc : Nat
  fp : Nat
  gen : Nat
  sel : String

/-- Agreement fields from the 35 arguments at `i`, with the route `prof`, size `sz` and
alignment `al` chosen by the caller and the ok-bias threshold `okPct` (percent). -/
def agreementArgs (a : Array Nat) (i prof sz0 al0 okPct : Nat) : Agr := Id.run do
  let mut sz := sz0
  let mut al := al0
  let mut enc := pk [0, 1, 0xEFFF, 0xF000, 0xFFFE, 0xFFFF, a[i+4]!] a[i+3]!
  let mut regk := pk [0, 0, 0, 1, 2] a[i+5]!
  let mut regv := if a[i+6]! < 4 then enc else 0xF000 + a[i+7]!
  let mut agree := if a[i+8]! == 9 then 1 else 0
  let mut decl := if a[i+9]! == 9 then 1 else 0
  let mut rel := pk [0, 0, 0, 0, 1, 2] a[i+10]!
  let kind := a[i+11]! % 2
  let mut path : List String :=
    if kind == 0 then
      ["0", if a[i+12]! ≥ 5 then "-" else s a[i+12]!, s a[i+13]!, s a[i+14]!, s a[i+15]!, "0"]
    else
      ["1", s (pk [0, 8, 16, 64, 4096, 8192, 1099511627776, a[i+17]!, u64max - 7] a[i+16]!),
        s (pk [0, 48, 64, 128, 4096, 9000, a[i+19]!, u64max] a[i+18]!),
        if a[i+20]! == 0 then "0" else "1", if a[i+21]! == 0 then "0" else "1", "0"]
  let k := pk [0, 0, 1, 1, 2] a[i+22]!
  let lvl := a[i+23]!
  let mut svc : List String := if k == 0 then ["0", "0", "0"] else ["1", s lvl, s (if k == 1 then lvl else lvl + 1)]
  let fp := a[i+24]!
  let gen := a[i+25]!
  let sel := if a[i+26]! < 2 then "-" else s a[i+27]!
  if a[i+28]! < okPct then
    agree := 0; decl := 0; rel := 0; regk := 0
    if prof == 0 then
      enc := pk [0, 0xF000, 0xF000 + a[i+30]!] a[i+29]!
    else
      enc := 0xF000 + a[i+30]!
      regv := enc
      sz := min sz 8000
    if kind == 0 then
      path := ["0", "4", s a[i+31]!, "0", "0", "0"]
    else
      path := ["1", s (pk [4096, 8192, 4294967296] a[i+32]!), "16384", "1", "1", "0"]
      al := pk [1, 2, 4, 8, 16] a[i+33]!
    svc := if a[i+34]! == 0 then ["0", "0", "0"] else ["1", "2", "2"]
  let fields := [s prof, s sz, s al, s enc, s regk, s regv, s agree, s decl, s rel] ++ path ++ svc ++
    [s fp, s gen, sel]
  return { fields, prof, sz, al, enc, fp, gen, sel }

/-- Arrival frame fields from the 18 arguments at `j`. -/
def frameArgs (a : Array Nat) (j : Nat) (g : Agr) (plen : Nat) : List String :=
  let base := pk [0, 64, 4096, 8192, a[j+1]! * 8, u64max - 63, a[j+1]! % 65536] a[j]!
  let cap := pk [plen, plen + a[j+3]! % 64, plen - 1, a[j+3]!, u64max] a[j+2]!
  let init := pk [plen, cap, plen - 1, a[j+5]!] a[j+4]!
  let present := if a[j+6]! == 9 then 0 else 1
  let excl := if a[j+7]! ≥ 17 then 0 else 1
  let fenc := if a[j+8]! ≥ 17 then a[j+9]! else g.enc
  let wk := if a[j+10]! == 0 then 0 else 1
  let wfp := if a[j+11]! ≥ 17 then a[j+12]! else g.fp
  let wgen := if a[j+13]! ≥ 17 then a[j+14]! else g.gen
  let wsel := if a[j+15]! < 7 then g.sel else if a[j+16]! == 0 then "-" else s a[j+17]!
  [s base, s cap, s init, s (g.gen + 7), s plen, s present, s excl, s fenc, s wk, s wfp, s wgen, wsel]

def optS (o : Option Nat) : String := (o.map s).getD "-"

/-- Wait fields from the 8 arguments at `w`. -/
def waitArgs (a : Array Nat) (w : Nat) : List String :=
  let lim := a[w+1]!
  let obs := [none, some lim, some (lim - 1), some (lim + 1), some a[w+3]!][a[w+2]! % 5]!
  let tlim := a[w+5]!
  let tobs := [none, some tlim, some (tlim + 1), some a[w+7]!][a[w+6]! % 4]!
  [if a[w]! == 0 then "0" else "1", s lim, optS obs, if a[w+4]! == 0 then "0" else "1", s tlim, optS tobs]

/-- Transport fields from the 6 arguments at `t`. -/
def transportArgs (a : Array Nat) (t : Nat) : List String :=
  [s (pk [0, 1, 2, 2] a[t]!), s (pk [0, 8, 64, 4096, a[t+2]!] a[t+1]!),
    s (pk [0, 1, 2, 8, 16, a[t+4]!] a[t+3]!), s (pk [0, 1, 1] a[t+5]!)]

def orderedArgs (a : Array Nat) : List String := Id.run do
  let sz := szOf a[0]!
  let n := a[1]! % 5
  let mut nxt := 0
  let mut out : List String := [s sz, s n]
  for k in List.range n do
    let b := 2 + 4 * k
    let o := pk [nxt, nxt + 1, nxt + a[b+1]! % 4, a[b+1]! % max 1 (sz + 2)] a[b]!
    let z := pk [0, 1, 1 + a[b+3]! % 8, a[b+3]! % max 1 (sz + 2)] a[b+2]!
    out := out ++ [s o, s z]
    nxt := o + z + 1
  return out

def beBytes (w n : Nat) : List Nat := (writeBE w n).map BitVec.toNat

/-- Real E2E protected frame (exact Data-ID, method fields and CRC-64/XZ) for `ISSUE`. -/
def issueImage (prof sz al plen : Nat) (a : Array Nat) : Option Nat × List Nat :=
  let off := ((hdrOf prof + al - 1) / al) * al
  let covLen := min sz (plen - off)
  let corrupt := a[64]! == 2
  let flip := fun (bs : List Nat) (idx : Nat) =>
    if corrupt && idx < bs.length then bs.set idx (bs[idx]! ^^^ 1) else bs
  if prof == 0 then
    (none, List.replicate plen 0)
  else if prof == 1 then
    if plen < 32 then (none, List.replicate plen 0)
    else
      let front := writeBE 4 issueTopicId ++ writeBE 4 plen ++ List.replicate 16 0
      let covered := List.replicate covLen 0
      let c := (crc (front ++ covered)).toNat
      let bs := (front ++ writeBE 8 c ++ List.replicate (plen - 32) 0).map BitVec.toNat
      (none, flip bs 24)
  else if prof == 2 then
    if plen < 48 then (none, List.replicate plen 0)
    else
      let front := writeBE 4 issueReqId ++ writeBE 4 plen ++ List.replicate 16 0 ++
        writeBE 4 issueReqId ++ [2] ++ List.replicate 11 0
      let covered := List.replicate covLen 0
      let c := (crc (front ++ covered)).toNat
      let bs := (front ++ writeBE 8 c ++ List.replicate (plen - 48) 0).map BitVec.toNat
      (none, flip bs 40)
  else
    if plen < 48 then (none, List.replicate plen 0)
    else
      let e := outerExtent 3 sz al
      let ho := plen == 48 && (e != 48 || a[57]! ≥ 2)
      if ho then
        let res := pk [1, 2, 3] a[57]!
        let st := if res == 1 then 1 + a[58]! % 16 else 10
        let ref := if res == 1 then 0 else 1 + a[60]! % 7
        let front := writeBE 4 issueRespId ++ writeBE 4 plen ++ List.replicate 16 0 ++
          writeBE 4 issueReqId ++ [3, BitVec.ofNat 8 res] ++ writeBE 2 st ++
          [BitVec.ofNat 8 ref] ++ List.replicate 7 0
        let c := (crc front).toNat
        let bs := (front ++ writeBE 8 c).map BitVec.toNat
        (some st, flip bs 40)
      else
        let front := writeBE 4 issueRespId ++ writeBE 4 plen ++ List.replicate 16 0 ++
          writeBE 4 issueReqId ++ [3, 0, 0, 0, 0] ++ List.replicate 7 0
        let covered := List.replicate covLen 0
        let c := (crc (front ++ covered)).toNat
        let bs := (front ++ writeBE 8 c ++ List.replicate (plen - 48) 0).map BitVec.toNat
        (none, flip bs 40)

/-- The family name and the structured fields (after the family) of one vector. -/
def expand (op : String) (a : Array Nat) : String × List String :=
  match op with
  | "OFFSET" =>
    let sz := szOf a[0]!
    let e := ((a[2]! + a[1]! - 1) / a[1]!) * a[1]! + sz
    ("OFFSET", [s sz, s a[1]!, s a[2]!, s (pk [8192, 8192, e, e - 1, e + 1, a[4]!] a[3]!)])
  | "WIDTH" => ("WIDTH", [s a[0]!])
  | "ORDERED" => ("ORDERED", orderedArgs a)
  | "SUPPORTED" => ("SUPPORTED", [s a[0]!])
  | "ADMIT" | "PADMIT" =>
    let prof := if op == "PADMIT" then pk [0, 3] a[0]! else a[0]!
    let sz := szOf a[1]!
    let e := outerExtent prof sz a[2]!
    (op, [s prof, s sz, s a[2]!, s (pk [e, 48, e + 1, e - 1, 32, a[4]!] a[3]!)])
  | "ADMITR" =>
    let sz := pk [0, a[1]!] a[0]!
    let al := pk [1, 2, 4, 8, 16] a[2]!
    let e := outerExtent 3 sz al
    ("ADMIT", [s 3, s sz, s al, s (pk [e, 48, e + 1, e - 1, 32, a[4]!] a[3]!)])
  | "SELRESP" =>
    let e := pk [48, 72, 49, 56, a[1]!] a[0]!
    let n := pk [48, e, e + 1, 47, a[3]!] a[2]!
    ("SELRESP", [s e, hexs (headerImage a 4 n true)])
  | "SELECT" =>
    let sz := pk [0, 1, 8, 24, a[2]!] a[1]!
    let e := outerExtent a[0]! sz a[3]!
    let n := pk [e, 48, e + 1, a[5]!] a[4]!
    ("SELECT", [s a[0]!, s sz, s a[3]!, hexs (headerImage a 6 n true)])
  | "BRANCH" => ("BRANCH", [s a[0]!, hexs (headerImage a 2 (pk [48, 48, 30, 31, 32, 0, 60] a[1]!) true)])
  | "WBRANCH" =>
    ("WBRANCH", [s a[0]!, hexs (headerImage a 3 (pk [48, 28, 29, 30, 56, a[2]!] a[1]!) true)])
  | "WEXTENT" => ("WEXTENT", [s a[0]!, s (szOf a[1]!), s a[2]!, s a[3]!])
  | "TRUST" => ("TRUST", [if a[0]! ≥ 5 then "-" else s a[0]!, s a[1]!, s a[2]!, s a[3]!])
  | "PERMIT" | "JUDGED" | "KEY" | "STORAGE" =>
    let g := agreementArgs a 0 a[0]! (szOf a[1]!) a[2]! 0
    let fr := frameArgs a 35 g a[53]!
    (op, if op == "STORAGE" then fr else g.fields ++ fr)
  | "TIMELY" =>
    let lim := a[0]!
    ("TIMELY", [s lim, optS ([none, some lim, some (lim + 1), some (lim - 1), some a[2]!][a[1]! % 5]!)])
  | "ADVANCE" => ("ADVANCE", waitArgs a 0 ++ [s a[8]!])
  | "SETTLE" => ("SETTLE", [s a[0]!] ++ waitArgs a 1 ++ [s a[9]!])
  | "NESTED" => ("NESTED", [s a[0]!] ++ waitArgs a 1 ++ [s a[9]!])
  | "EVENTOK" => ("EVENTOK", [s a[0]!] ++ waitArgs a 1)
  | "WALL" => ("WALL", waitArgs a 0)
  | "FAILED" => ("FAILED", [s a[0]!])
  | "OWNER" => ("OWNER", [s a[0]!, s a[1]!])
  | "FWD" => ("FWD", transportArgs a 0 ++ [s (szOf a[6]!), s a[7]!, s a[8]!])
  | "TRANSMIT" => ("TRANSMIT", [s (pk [0, 1, 2, 2, 3, 4] a[0]!)] ++ transportArgs a 1 ++ [s a[7]!])
  | "ABANDON" => ("ABANDON", [s (pk [0, 1, 2, 3, 4] a[0]!)] ++ transportArgs a 1 ++ [s a[7]!])
  | "SETUP" => ("SETUP", (agreementArgs a 0 a[0]! (szOf a[1]!) a[2]! 30).fields)
  | "SETUPX" =>
    let g := agreementArgs a 0 a[0]! (szOf a[1]!) (pk [1, 2, 4, 8, 16] a[2]!) 100
    ("SETUP", g.fields.set 1 (s (8080 + a[35]!)))
  | "SETUPC" =>
    let g := agreementArgs a 0 a[0]! (szOf a[1]!) (pk [1, 2, 4, 8, 16] a[2]!) 90
    let sz := if a[37]! == 0 then a[38]! else g.sz
    let e := outerExtent g.prof sz g.al
    let c0 := pk [8192, 0, e - 1, e, e + 1, 65536, 4294967295, 4294967296, a[36]!] a[35]!
    -- `complete` lists every value position once a size is admitted, so a size above 65536 is only
    -- tested on the refusing side, at the tight ceiling `E - 1`.
    let c := if sz > 65536 && e ≤ c0 && c0 < 4294967296 then e - 1 else c0
    ("SETUPC", g.fields.set 1 (s sz) ++ [s c])
  | "PREFLEN" =>
    let g := agreementArgs a 0 (pk [3, 3, 0, 1, 2] a[53]!) (pk [0, 0, 8, 24, 40] a[54]!) a[2]! 80
    let e := outerExtent g.prof g.sz g.al
    let plen := pk [e, e, 48] a[55]!
    let len := pk [plen, plen - 1, plen + 1, 0, a[70]!] a[69]!
    ("PREFLIGHT", g.fields ++ frameArgs a 35 g plen ++ [hexs (headerImage a 56 len true)])
  | "CROSS" =>
    let (_, valid) := issueImage 1 24 16 56 (Array.replicate 65 0)
    let image := if a[0]! == 0 then valid else valid.set 7 55
    ("CROSS", ["1", "24", "16", "65534", "0", "65534", "0", "0", "0",
      "0", "3", "2", "0", "0", "0", "0", "0", "0", "43981", "7", "-",
      "8256", "64", "56", "17", "56", "1", "1", "65534", "1", "43981", "7", "-",
      hexs image, "1", "0", "5", "-", s a[0]!])
  | "ISSUE" =>
    let g := agreementArgs a 0 (pk [3, 3, 0, 1, 2] a[53]!) (pk [0, 0, 8, 24, 40] a[54]!) a[2]! 98
    let e := outerExtent g.prof g.sz g.al
    let plen := pk [e, e, 48] a[55]!
    let tieOk := if a[63]! == 9 then 0 else 1
    let memberMode := if a[56]! == 3 then (if a[60]! % 2 == 0 then 1 else 2) else 0
    let timeMode := if a[61]! == 0 then 1 + a[62]! % 4 else 0
    let (outerSt, img) := issueImage g.prof g.sz g.al plen a
    ("ISSUE", g.fields ++ frameArgs a 35 g plen ++
      [hexs img, s tieOk, s memberMode, s timeMode, optS outerSt])
  | "PRECOPY" | "PRECOPYR" =>
    let g := if op == "PRECOPYR" then agreementArgs a 0 3 (pk [0, 0, 8, 24] a[1]!) a[2]! 90
      else agreementArgs a 0 a[0]! (szOf a[1]!) a[2]! 70
    let e := outerExtent g.prof g.sz g.al
    ("PRECOPY", g.fields ++ frameArgs a 35 g (pk [e, e, 48, e + 1, a[54]!] a[53]!))
  | "POSTCOPY" =>
    let g := agreementArgs a 0 (pk [3, 3, 0, 1, 2] a[53]!) (pk [0, 0, 8, 24] a[54]!) a[2]! 80
    let e := outerExtent g.prof g.sz g.al
    let img := headerImage a 56 (pk [48, e, 50] a[55]!) true
    ("POSTCOPY", g.fields ++ frameArgs a 35 g img.length ++ [hexs img])
  | "PREFLIGHT" =>
    let g := agreementArgs a 0 (pk [3, 3, 0, 1, 2] a[53]!) (pk [0, 0, 8, 24, 40] a[54]!) a[2]! 80
    let e := outerExtent g.prof g.sz g.al
    let img := headerImage a 56 (pk [48, e, e, e + 1] a[55]!) true
    ("PREFLIGHT", g.fields ++ frameArgs a 35 g img.length ++ [hexs img])
  | "INIT" =>
    let g := agreementArgs a 0 (pk [0, 1, 2, 3, 3] a[35]!) (pk [0, 8, 24, a[37]! % 64] a[36]!) a[2]! 85
    let e := outerExtent g.prof g.sz g.al
    let t := if a[39]! < 4 then transportArgs a 40 else [s a[46]!, "0", "0", "0"]
    let cap := pk [e, e, e, e + 1, a[48]!] a[47]!
    let img := if a[49]! < 5 then headerImage a 51 e false
      else if a[49]! < 8 then headerImage a 51 48 true
      else headerImage a 51 (if a[50]! % 2 == 0 then e + 1 else a[50]! / 2) true
    ("INIT", g.fields ++ [s (pk [1, 1, 1, 1, 0, 2] a[38]!)] ++ t ++ [s cap, hexs img])
  | "INITR" =>
    let g := agreementArgs a 0 (pk [2, 3] a[35]!) (pk [0, 8, 24] a[36]!) a[2]! 100
    let e := outerExtent g.prof g.sz g.al
    let r := pk [1, 2, 3] a[37]!
    let st := if r == 1 then 1 + a[38]! % 16 else 10
    let bs0 := ((((((((List.replicate 48 0).set 7 48).set 28 3).set 29 r).set 30 (st / 256)).set 31 (st % 256)).set
      32 (if r == 1 then 0 else 1 + a[39]! % 7)))
    let pos := pk [5, 29, 31, 32, 35] a[41]!
    let bs := if a[40]! < 2 then bs0.set pos (bs0[pos]! ^^^ 1) else bs0
    ("INIT", g.fields ++ ["1", s (a[42]! % 2), "0", "0", "0", s e, hexs bs])
  | "STAGE" => ("STAGE", [hexs (headerImage a 1 (pk [48, 48, 48, 47, 49, 0] a[0]!) true)])
  | _ => ("UNKNOWN", [])

/-- Branch label: the outcome class of the result. Numeric results are labelled by kind; otherwise
the first word, at most two `:`-separated parts (the second word for `ADVANCE`). -/
def label (op body : String) : String :=
  let ws := body.splitOn " "
  match op with
  | "OFFSET" => if ws.getLast? == some "1" then "ceiling" else "within"
  | "JUDGED" | "KEY" | "WEXTENT" => "ok"
  | "WALL" => if body == "-" then "-" else "some"
  | "ADVANCE" => ws.getLast?.getD ""
  | _ => ":".intercalate (((ws.headD "").splitOn ":").take 2)

def evalLine (line : String) : Option String :=
  match line.splitOn "\t" with
  | cid :: op :: rest =>
    let a := (rest.map String.toNat!).toArray
    let (fam, fields) := expand op a
    let body := run ((fam :: fields).toArray)
    some s!"{cid}\t{op}\tin={",".intercalate fields}\tout={body}\tbranch={label op body}"
  | _ => none

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  match evalLine (String.ofList (line.toList.filter (· ≠ '\n'))) with
  | some row => stdout.putStrLn row
  | none => pure ()
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
