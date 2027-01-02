-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Profile

/-!
# `lease`: ownership, deadlines, progress, keys, transmit phases and staging

Covers `ReturnStatus::release`, `DeadlineBound::is_timely`, `WaitPolicy::{is_live,advance,
wall_reading}`, `WaitProgress::{settle,settle_nested,is_failed}`, `NativeProfile::event_ok`,
`StorageKey::{for_frame,base,generation,backing}`, `NativeLease::{issue_plain,release,key,owner,layout,
header_len}`, `TransmitPath::forwarding_ok`, `TransmitState::{grant,write_once,transmit,abandon}`,
`StagingBuffer::{stage,image,select_branch}` and the derived `PartialEq` implementations of
`ReturnStatus`, `WaitProgress` and `StorageKey` against live `UPProtocol.Spec.Wires.Lease`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native

namespace UpWireNativeCore

/-! ## Owners and deadlines -/

theorem owner_release_refines (o : lease.ReturnStatus) (t : lease.ReturnTiming) :
    ∃ r, lease.ReturnStatus.impl.release o t = ok r ∧ absOwner r = Rpc.returnOwner (absOwner o) (immediateB t) := by
  cases o <;> cases t <;> exact ⟨_, rfl, rfl⟩

theorem is_timely_eq {c : Clock} (b : lease.DeadlineBound) :
    lease.DeadlineBound.impl.is_timely b = ok (timely (absBound (c := c) b)) := by
  obtain ⟨l, o⟩ := b
  cases o with
  | none => rfl
  | some v =>
    simp only [lease.DeadlineBound.impl.is_timely, timely, absBound, isWithinDeadline, ok.injEq]
    exact decide_eq_decide.mpr Iff.rfl

theorem is_live_eq (w : lease.WaitPolicy) : lease.WaitPolicy.impl.is_live w = ok (absWait w).live := by
  cases w with
  | Idle => rfl
  | Bounded op ttl =>
    cases ttl with
    | none => simp [lease.WaitPolicy.impl.is_live, Wait.live, absWait, is_timely_eq (c := .monotonic)]
    | some b =>
      simp [lease.WaitPolicy.impl.is_live, Wait.live, absWait, is_timely_eq (c := .monotonic)]
      rfl

theorem advance_eq (w : lease.WaitPolicy) (s : lease.WaitSignal) :
    lease.WaitPolicy.impl.advance w s = ok (concProgress (Native.advance (absWait w) (absSignal s))) := by
  unfold lease.WaitPolicy.impl.advance Native.advance
  rw [is_live_eq]
  simp only [bind_ok]
  cases h : (absWait w).live <;> cases s <;> cases w <;> simp [absSignal, absWait, concProgress]

theorem wall_reading_refines (w : lease.WaitPolicy) :
    ∃ r, lease.WaitPolicy.impl.wall_reading w = ok r ∧ r.map (·.val) = wallReading (absWait w) := by
  cases w with
  | Idle => exact ⟨none, rfl, rfl⟩
  | Bounded op ttl =>
    cases ttl with
    | none => exact ⟨none, rfl, rfl⟩
    | some b => exact ⟨b.observed, rfl, by simp [wallReading, absWait, absBound]⟩

@[simp] theorem concProgress_abs (p : lease.WaitProgress) : concProgress (absProgress p) = p := by
  cases p <;> rfl

theorem settle_eq (p : lease.WaitProgress) (w : lease.WaitPolicy) (s : lease.WaitSignal) :
    lease.WaitProgress.impl.settle p w s =
      ok (concProgress (Native.settle (absProgress p) (absWait w) (absSignal s))) := by
  cases p <;> simp [lease.WaitProgress.impl.settle, Native.settle, absProgress, advance_eq, concProgress]

theorem settle_nested_eq (p : lease.WaitProgress) (w : lease.WaitPolicy) (n : lease.WaitProgress) :
    lease.WaitProgress.impl.settle_nested p w n =
      ok (concProgress (settleNested (absProgress p) (absWait w) (absProgress n))) := by
  cases n <;> simp [lease.WaitProgress.impl.settle_nested, settleNested, absProgress, settle_eq, absSignal]

theorem is_failed_eq (p : lease.WaitProgress) :
    lease.WaitProgress.impl.is_failed p = ok (absProgress p).isFailed := by
  cases p <;> rfl

theorem event_ok_refines (p : profile.NativeProfile) (w : lease.WaitPolicy) (m : Mode) (hp : ProfileOf p m) :
    profile.NativeProfile.impl.event_ok p w = ok (eventOK m (absWait w)) := by
  cases p <;> simp only [ProfileOf] at hp
  · subst hp
    simp only [profile.NativeProfile.impl.event_ok, advance_eq, bind_ok, eventOK, absSignal]
    generalize Native.advance (absWait w) .accepted = q
    cases q <;> rfl
  · obtain ⟨t, rfl, _⟩ := hp
    simp only [profile.NativeProfile.impl.event_ok, advance_eq, bind_ok, eventOK, absSignal]
    generalize Native.advance (absWait w) .accepted = q
    cases q <;> rfl
  · obtain ⟨t, rfl, _⟩ := hp
    simp only [profile.NativeProfile.impl.event_ok, advance_eq, bind_ok, eventOK, absSignal]
    generalize Native.advance (absWait w) .accepted = q
    cases q <;> rfl
  · obtain ⟨c, tie, rfl⟩ := hp
    cases w with
    | Idle => rfl
    | Bounded op ttl =>
      cases ttl <;> simp [profile.NativeProfile.impl.event_ok, eventOK, absWait, is_timely_eq (c := .monotonic)]

/-! ## Keys and leases -/

theorem key_for_frame_refines (rf : view.ArrivalFrame) (p : view.AccessPath) (f : Frame) (hf : FrameOf rf f) :
    ∃ k, lease.StorageKey.impl.for_frame rf p = ok k ∧ absKey k = key f (absPath p) := by
  cases p with
  | Direct q =>
    exact ⟨⟨rf.base, rf.generation, rf.base⟩, by simp [lease.StorageKey.impl.for_frame, view.AccessPath.impl.judged_address],
      by simp [absKey, key, absPath, hf.1, hf.2.2.2.1]⟩
  | PrivateCopy c =>
    exact ⟨⟨rf.base, rf.generation, c.destination⟩,
      by simp [lease.StorageKey.impl.for_frame, view.AccessPath.impl.judged_address],
      by simp [absKey, key, absPath, hf.1, hf.2.2.2.1]⟩

theorem key_base_refines (k : lease.StorageKey) :
    ∃ r, lease.StorageKey.impl.base k = ok r ∧ r.val = (absKey k).base := ⟨_, rfl, rfl⟩

theorem key_generation_refines (k : lease.StorageKey) :
    ∃ r, lease.StorageKey.impl.generation k = ok r ∧ r.val = (absKey k).generation := ⟨_, rfl, rfl⟩

theorem key_backing_refines (k : lease.StorageKey) :
    ∃ r, lease.StorageKey.impl.backing k = ok r ∧ r.val = (absKey k).backing := ⟨_, rfl, rfl⟩

/-- Spec helper: when `Native.preflight m a f = .ok br`, `precopy` and `postcopy` both succeeded. -/
theorem preflight_ok_parts {m : Mode} {a : Agreement} {f : Frame} {br : Branch}
    (hp : Native.preflight m a f = .ok br) :
    ∃ adm, Native.precopy m a f = .ok adm ∧ Native.postcopy m a f adm f.packet.bytes = .ok br := by
  unfold Native.preflight at hp
  cases h1 : Native.precopy m a f with
  | error why =>
    simp [h1, Bind.bind, Except.bind] at hp
  | ok adm =>
    simp only [h1, Bind.bind, Except.bind] at hp
    exact ⟨adm, rfl, hp⟩

/-- Spec helper: when `ScreenedSpec m a f w created ttl` holds and `Native.preflight m a f = .ok br`,
`assessWithAge` executes `inspectArrival` and evaluates `wireCheck m a f.packet` with recorded
admission `(adm, f.packet.bytes)`. -/
theorem assessWithAge_of_screened {m : Mode} {a : Agreement} {f : Frame} {w : Wait}
    {created ttl : Option Nat} {br : Branch}
    (hscr : ScreenedSpec m a f w created ttl)
    (hp : Native.preflight m a f = .ok br) :
    ∃ adm,
      (assessWithAge m a f (wallReading w) (fun _ => eventOK m w) created ttl).outcome =
        (wireCheck m a f.packet).outcome ∧
      (assessWithAge m a f (wallReading w) (fun _ => eventOK m w) created ttl).admission =
        some (adm, f.packet.bytes) := by
  obtain ⟨adm, hpre, hpost⟩ := preflight_ok_parts hp
  have hinspect : ∀ ok : Native.Screened m a f,
      (inspectArrival m a f ok).outcome = (wireCheck m a f.packet).outcome ∧
      (inspectArrival m a f ok).admission = some (adm, f.packet.bytes) := by
    intro ok
    unfold inspectArrival
    simp [hpre, hpost]
  cases m with
  | plain =>
    have hev : eventOK .plain w = true := hscr.2
    refine ⟨adm, ?_⟩
    simp only [assessWithAge, assess, hev, ↓reduceIte]
    exact hinspect (.inl rfl)
  | ingress t =>
    obtain ⟨hmem, hev, hpres, henc⟩ := hscr.2
    refine ⟨adm, ?_⟩
    have hq : Rpc.screen t.plan f.packet.sender (fun _ => eventOK (.ingress t) w)
        (fun _ => f.packet.present && f.packet.encoding == a.encoding) (fun _ => ()) = .checked () := by
      simp [Rpc.screen, hmem, hev, hpres, henc]
    simp only [assessWithAge, assess, screened]
    split
    · rename_i heq; rw [hq] at heq; cases heq
    · rename_i heq; rw [hq] at heq; cases heq
    · rename_i heq; rw [hq] at heq; cases heq
    · rename_i heq
      exact hinspect (.inr ⟨t.plan, fun _ => eventOK (.ingress t) w, heq⟩)
  | reply c tie =>
    obtain ⟨hcor, hmem, htv, hpres, henc⟩ := hscr.2
    obtain ⟨tok, htok⟩ := Option.isSome_iff_exists.mp hcor
    refine ⟨adm, ?_⟩
    have hq : Rpc.screen c.plan f.packet.sender
        (fun _ => (Rpc.timeVerdict c.deadline ⟨wallReading w, created, ttl, eventOK (.reply c tie) w⟩) == .onTime)
        (fun _ => f.packet.present && f.packet.encoding == a.encoding) (fun _ => ()) = .checked () := by
      simp [Rpc.screen, hmem, htv, hpres, henc]
    simp only [assessWithAge, timedReply, htok, screened]
    split
    · rename_i heq; rw [hq] at heq; cases heq
    · rename_i heq; rw [hq] at heq; cases heq
    · rename_i heq; rw [hq] at heq; cases heq
    · rename_i heq
      exact hinspect (.inr ⟨c.plan, _, heq⟩)

theorem borrow_loan_of_ok {m : Mode} {a : Agreement} {f : Frame} {w : Wait}
    {created ttl : Option Nat} {shape : Shape} {adm : Native.AdmittedExtent} {bytes : Bytes}
    (hout : (assessWithAge m a f (wallReading w) (fun _ => eventOK m w) created ttl).outcome = .ok shape)
    (hadm : (assessWithAge m a f (wallReading w) (fun _ => eventOK m w) created ttl).admission = some (adm, bytes)) :
    if shape.value = true then
      ∃ v_spec l, (Native.borrow m a f w created ttl).loan = some (v_spec, l) ∧
        l.identity = key f a.path ∧ l.owner = .held ∧ l.layout = a.expected ∧ l.headerLen = header m ∧
          l.bytes = bytes ∧ l.path = a.path
    else (Native.borrow m a f w created ttl).loan = none := by
  by_cases hv : shape.value = true
  · simp only [hv, ↓reduceIte]
    unfold Native.borrow
    dsimp only
    split
    · rename_i sh _ _ heq1 heq2
      have hsh : sh = shape := Except.ok.inj (heq1.symm.trans hout)
      subst hsh
      simp only [hv, ↓reduceDIte]
      have hbytes := congrArg Prod.snd (Option.some.inj (heq2.symm.trans hadm))
      exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, hbytes, rfl⟩
    · rename_i hfail
      exact absurd hadm (hfail shape adm bytes hout)
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    unfold Native.borrow
    dsimp only
    split
    · rename_i sh _ _ heq1 _
      have hsh : sh = shape := Except.ok.inj (heq1.symm.trans hout)
      subst hsh
      simp only [hv, Bool.false_eq_true, ↓reduceDIte]
    · rfl

/-- No screen, no lease. No setup, identity or spec assumptions are needed here. -/
theorem issue_unscreened (x : arrival.AdmittedArrival) (hu : x.screened = false) :
    lease.NativeLease.impl.issue_plain x = ok (.Err .Unscreened) := by
  simp [lease.NativeLease.impl.issue_plain, hu]

/-- All three protected routes refuse for every image, branch, key and layout. -/
theorem issue_protected (x : arrival.AdmittedArrival) (hp : x.wire.route_profile ≠ .Plain) :
    lease.NativeLease.impl.issue_plain x =
      ok (.Err (if x.screened then .ProtectedProfile else .Unscreened)) := by
  cases h : x.wire.route_profile <;> cases hs : x.screened <;>
    simp [lease.NativeLease.impl.issue_plain, layout.NativeWire.impl.profile, h, hs] at hp ⊢

/-- Plain has exactly one wire outcome. Relate the initial loan to the admitted
octets, backing identity, owner, agreement and header size of the same transaction. -/
theorem issue_plain_refines (x : arrival.AdmittedArrival)
    (a : Agreement) (f : Frame) (w : Wait) (created ttl : Option Nat)
    (hx : ArrivalOf x .plain a f) (hb : oct x.image = f.packet.bytes)
    (hpre : Native.preflight .plain a f = .ok (absBranch x.branch))
    (hs : x.screened = true) (hscr : ScreenedSpec .plain a f w created ttl) :
    ∃ n v l, lease.NativeLease.impl.issue_plain x = ok (.Ok n) ∧
      (Native.borrow .plain a f w created ttl).loan = some (v, l) ∧
      n.holder = .Held ∧ LeaseOf n l ∧ l.bytes = oct x.image ∧ l.path = a.path := by
  obtain ⟨hkey, hlay, hp, _⟩ := hx
  have hprof : x.wire.route_profile = .Plain := by
    cases h : x.wire.route_profile <;> simp [h, ProfileOf] at hp ⊢
  obtain ⟨_, hout, hadm⟩ := assessWithAge_of_screened hscr hpre
  have hloan := borrow_loan_of_ok (shape := .plainValue) hout hadm
  simp only [Shape.value, ↓reduceIte] at hloan
  obtain ⟨v, l, hln, h1, h2, h3, h4, h5, h6⟩ := hloan
  refine ⟨⟨x.lease_key, .Held, x.wire.agreed_layout, 0#u32⟩, v, l, ?_, hln, rfl,
    ⟨h1.trans hkey.symm, h2, ?_, ?_, h4⟩, h5.trans hb.symm, h6⟩
  · simp [lease.NativeLease.impl.issue_plain, layout.NativeWire.impl.profile,
      layout.NativeWire.impl.layout, hs, hprof]
  · rw [h3]; exact hlay.1
  · rw [h3]; exact hlay.2

theorem lease_release_refines (n : lease.NativeLease) (t : lease.ReturnTiming) (l : Lease) (hl : LeaseOf n l) :
    ∃ r, lease.NativeLease.impl.release n t = ok r ∧ LeaseOf r (Native.release l (immediateB t)) := by
  obtain ⟨o, ho, hov⟩ := owner_release_refines n.holder t
  obtain ⟨h1, h2, h3, h4, h5⟩ := hl
  refine ⟨{ n with holder := o }, by simp [lease.NativeLease.impl.release, ho], ?_⟩
  refine ⟨h1, ?_, h3, h4, h5⟩
  simp only [Native.release, hov, h2]

theorem lease_key_refines (n : lease.NativeLease) (l : Lease) (hl : LeaseOf n l) :
    ∃ k, lease.NativeLease.impl.key n = ok k ∧ absKey k = l.identity := ⟨_, rfl, hl.1.symm⟩

theorem lease_owner_refines (n : lease.NativeLease) (l : Lease) (hl : LeaseOf n l) :
    ∃ o, lease.NativeLease.impl.owner n = ok o ∧ absOwner o = l.owner := ⟨_, rfl, hl.2.1.symm⟩

theorem lease_layout_refines (n : lease.NativeLease) (l : Lease) (hl : LeaseOf n l) :
    ∃ x, lease.NativeLease.impl.layout n = ok x ∧ x.size_bytes.val = l.layout.size ∧
      x.alignment_bytes.val = l.layout.alignment := ⟨_, rfl, hl.2.2.1.symm, hl.2.2.2.1.symm⟩

theorem lease_header_len_refines (n : lease.NativeLease) (l : Lease) (hl : LeaseOf n l) :
    ∃ h, lease.NativeLease.impl.header_len n = ok h ∧ h.val = l.headerLen := ⟨_, rfl, hl.2.2.2.2.symm⟩

/-! ## Transmit paths and phases -/

theorem forwards_cleanly_eq (addr align : U64) (mech : copy_plan.CopyMechanism) :
    lease.TransmitPath.impl.forwards_cleanly addr align mech =
      ok (raceFreeB mech && decide (addr.val > 0 ∧ align.val > 0 ∧ addr.val % align.val = 0)) := by
  cases mech <;> simp [lease.TransmitPath.impl.forwards_cleanly, raceFreeB, divisible_eq]

theorem forwarding_ok_refines (t : lease.TransmitPath) (l : layout.NativeLayout) (h : U32) (a : Agreement)
    (hl : LayoutOf l a) :
    lease.TransmitPath.impl.forwarding_ok t l h = ok (forwardingOK a h.val (absTransport t)) := by
  cases t with
  | ZeroCopy => rfl
  | Owned => rfl
  | Forwarding addr align mech =>
    simp only [lease.TransmitPath.impl.forwarding_ok, forwards_cleanly_eq, bind_ok, forwardingOK, absTransport,
      layout.NativeLayout.impl.alignment, u32_to_u64_eq, divisible_eq, from_u64_u32_val, hl.2]
    cases raceFreeB mech
    · simp
    · simp only [Bool.true_and]
      by_cases e1 : addr.val = 0 <;> by_cases e2 : align.val = 0 <;> by_cases e3 : addr.val % align.val = 0 <;>
        by_cases e4 : h.val = 0 <;> simp [e1, e2, e3, e4, u32_eq_iff]

/-- Transmit results agree: a phase for a phase, and a named refusal where the spec has no step. -/
def TxResult : core.result.Result lease.TransmitState lease.TransmitError → Option Tx → Prop
  | .Ok s, some t => TxRel s t
  | .Err _, none => True
  | _, _ => False

theorem transmit_refines (s : lease.TransmitState) (t : Tx) (hs : TxRel s t) :
    ∃ r, lease.TransmitState.impl.transmit s = ok r ∧ TxResult r (Native.transmit t) ∧
      (r = .Err .WrongPhase ↔ ∀ p w br, s ≠ .Initialized p w br) := by
  cases s with
  | Pending => subst hs; exact ⟨_, rfl, trivial, by simp⟩
  | Granted p n => subst hs; exact ⟨_, rfl, trivial, by simp⟩
  | Sent c => subst hs; exact ⟨_, rfl, trivial, by simp⟩
  | Returned => subst hs; exact ⟨_, rfl, trivial, by simp⟩
  | Initialized p w br =>
    obtain ⟨bs, part, rfl, _, _⟩ := hs
    cases p with
    | ZeroCopy => exact ⟨_, rfl, rfl, by simp⟩
    | Owned => exact ⟨_, rfl, rfl, by simp⟩
    | Forwarding addr align mech =>
      refine ⟨if (raceFreeB mech && decide (addr.val > 0 ∧ align.val > 0 ∧ addr.val % align.val = 0))
          then .Ok (.Sent 1#u8) else .Err .Forwarding, ?_, ?_, ?_⟩
      · simp only [lease.TransmitState.impl.transmit, forwards_cleanly_eq, bind_ok]
        split <;> rfl
      · simp only [Native.transmit, absTransport]
        cases mech <;>
        by_cases c : addr.val > 0 ∧ align.val > 0 ∧ addr.val % align.val = 0 <;>
          simp [c, raceFreeB, TxResult, TxRel]
      · split <;> simp

theorem abandon_refines (s : lease.TransmitState) (t : Tx) (hs : TxRel s t) :
    ∃ r, lease.TransmitState.impl.abandon s = ok r ∧ TxResult r (abandon t) := by
  cases s with
  | Pending => subst hs; exact ⟨_, rfl, trivial⟩
  | Granted p n => subst hs; exact ⟨_, rfl, rfl⟩
  | Initialized p w br =>
    obtain ⟨bs, part, rfl, _, _⟩ := hs; exact ⟨_, rfl, rfl⟩
  | Sent c => subst hs; exact ⟨_, rfl, trivial⟩
  | Returned => subst hs; exact ⟨_, rfl, trivial⟩

theorem grant_refines (s : lease.TransmitState) (w : layout.NativeWire) (path : lease.TransmitPath)
    (t : Tx) (m : Mode) (a : Agreement) (hs : TxRel s t) (hw : WireOf w m a) :
    ∃ r, lease.TransmitState.impl.grant s w path = ok r ∧
      match s with
      | .Pending => ∃ g, r = .Ok g ∧ TxRel g (.granted (absTransport path) (extent a (header m))) ∧
          TxStep t (.granted (absTransport path) (extent a (header m))) ∧
          ∀ pr : PreparedRoute, pr.agreement = a → pr.headerLen = header m →
            pr.transport = absTransport path →
            PreparedTxStep pr t (.granted (absTransport path) (extent a (header m)))
      | _ => r = .Err .WrongPhase := by
  obtain ⟨hp, hl, _⟩ := hw
  obtain ⟨e, he, ho⟩ := outer_extent w.route_profile w.agreed_layout
  have hx : extent a (header m) = e.outer_bytes.val := by
    rw [extent_of_layout hl, header_of_profile hp, ho]
  cases s with
  | Pending =>
    subst hs
    refine ⟨.Ok (.Granted path e.outer_bytes), ?_, _, rfl, ?_, ?_, ?_⟩
    · simp [lease.TransmitState.impl.grant, layout.NativeWire.impl.layout, layout.NativeWire.impl.profile,
        header_len_eq, he, layout.LayoutExtent.impl.outer_len]
    · simp [TxRel, hx]
    · exact TxStep.grant _ _
    · intro pr ha hh ht
      rw [← ha, ← hh, ← ht]; exact PreparedTxStep.grant
  | Granted _ _ => exact ⟨_, rfl, rfl⟩
  | Initialized _ _ _ => exact ⟨_, rfl, rfl⟩
  | Sent _ => exact ⟨_, rfl, rfl⟩
  | Returned => exact ⟨_, rfl, rfl⟩

theorem layoutPartition_branch (a : Agreement) (h : Nat) (br : Branch) (part : Partition)
    (hp : layoutPartition a h br = some part) : part.branch = br := by
  cases br with
  | headerOnly =>
    simp only [layoutPartition] at hp
    split at hp
    · cases hp; rfl
    · cases hp
  | value =>
    simp only [layoutPartition] at hp
    cases hf : flatten [] 0 a.expected.size a.expected.layout with
    | none => simp [hf] at hp
    | some fs =>
      simp only [hf] at hp
      simp [guard] at hp
      split at hp
      · simp at hp; subst hp; rfl
      · simp at hp

theorem write_once_refines (s : lease.TransmitState) (w : layout.NativeWire) (frame : Slice U8)
    (t : Tx) (m : Mode) (a : Agreement) (hs : TxRel s t) (hw : WireOf w m a)
    (hal : 0 < a.expected.alignment)
    (hpart : (layoutPartition a (header m)).isSome) :
    ∃ r, lease.TransmitState.impl.write_once s w frame = ok r ∧
      TxResult r (writeAdmitted t a (header m) (oct frame)) ∧
      (r = .Err .WrongPhase ↔ ∀ p n, s ≠ .Granted p n) := by
  cases s with
  | Pending => subst hs; exact ⟨_, rfl, trivial, by simp⟩
  | Initialized _ _ _ =>
    obtain ⟨bs, part, rfl, _, _⟩ := hs; exact ⟨_, rfl, trivial, by simp⟩
  | Sent _ => subst hs; exact ⟨_, rfl, trivial, by simp⟩
  | Returned => subst hs; exact ⟨_, rfl, trivial, by simp⟩
  | Granted p cap =>
    subst hs
    obtain ⟨hp, hl, _⟩ := hw
    have hh := header_of_profile hp
    obtain ⟨e, he, ho⟩ := outer_extent w.route_profile w.agreed_layout
    have hx : extent a (headerOf w.route_profile) = e.outer_bytes.val := by
      rw [extent_of_layout hl, ho]
    have hge_hdr : headerOf w.route_profile ≤ e.outer_bytes.val := by
      have := roundUp_ge w.agreed_layout.alignment_bytes.val (headerOf w.route_profile)
        (by rw [← hl.2]; exact hal)
      omega
    rw [hh] at hpart ⊢
    have hfw := forwarding_ok_refines p w.agreed_layout (hdrU w.route_profile) a hl
    rw [hdrU_val] at hfw
    have hlen : (UScalar.cast UScalarTy.U64 (Slice.len frame)).val = frame.length := by
      rw [cast_u64_len]
    unfold lease.TransmitState.impl.write_once writeAdmitted
    simp only [layout.NativeWire.impl.layout, layout.NativeWire.impl.profile, header_len_eq, bind_ok, hfw,
      write_branch_eq, he, layout.LayoutExtent.impl.outer_len, guard, hx]
    cases hF : forwardingOK a (headerOf w.route_profile) (absTransport p)
    · simp [TxResult]
    · simp only [↓reduceIte]
      by_cases hcap : cap.val = e.outer_bytes.val
      · have hcap_eq : (cap != e.outer_bytes) = false := by
          simp [u64_eq_iff, hcap]
        simp only [hcap_eq, Bool.false_eq_true, ↓reduceIte]
        by_cases hshort : frame.length < headerOf w.route_profile
        · simp only [hshort, ↓reduceIte]
          refine ⟨.Err .Length, rfl, ?_, by simp⟩
          cases hB : writeBranch (headerOf w.route_profile) (oct frame)
          · obtain ⟨part, hpt⟩ := Option.isSome_iff_exists.mp hpart
            simp only [hpt, writeExtent, hx, oct_length]
            have hne : ¬ frame.length = e.outer_bytes.val := by omega
            simp [hne, TxResult]
          · have c0 : headerOf w.route_profile = 48 := by
              unfold writeBranch at hB; split at hB
              · rename_i h; exact h.1
              · cases hB
            simp only [writeExtent, layoutPartition, c0, ↓reduceIte, oct_length]
            have hne : ¬ frame.length = 48 := by omega
            simp [hne, TxResult]
        · simp only [hshort, ↓reduceIte]
          cases hB : writeBranch (headerOf w.route_profile) (oct frame)
          · obtain ⟨part, hpt⟩ := Option.isSome_iff_exists.mp hpart
            have hpb := layoutPartition_branch a _ .value part hpt
            simp only [concBranch, profile.NativeProfile.impl.write_extent, header_len_eq, he, bind_ok,
              layout.LayoutExtent.impl.outer_len, usize_to_u64_eq, hpt, writeExtent,
              hx, oct_length]
            by_cases c2 : frame.length = e.outer_bytes.val
            · have hne_f : (UScalar.cast UScalarTy.U64 (Slice.len frame) != e.outer_bytes) = false := by
                simp [u64_eq_iff, hlen, c2]
              have hgt_f : ¬ UScalar.cast UScalarTy.U64 (Slice.len frame) > cap := by
                intro hgt; change (UScalar.cast UScalarTy.U64 (Slice.len frame)).val > cap.val at hgt
                rw [hlen] at hgt; omega
              obtain ⟨rf4, hrf4, _⟩ := read_field_spec frame 4#usize 4#usize (by scalar_tac)
              simp only [hne_f, Bool.false_eq_true, ↓reduceIte, hgt_f, hrf4, bind_ok]
              cases rf4 <;> (
                simp only [bind_ok]
                refine ⟨_, rfl, ?_, by simp⟩
                simp only [hcap, c2, le_refl, and_self, ↓reduceIte, reduceCtorEq, false_implies,
                  TxResult, TxRel]
                exact ⟨oct frame, part, rfl, by rw [oct_length, hlen], hpb⟩)
            · have hne_t : (UScalar.cast UScalarTy.U64 (Slice.len frame) != e.outer_bytes) = true := by
                simp [hlen, c2]
              simp only [hne_t, ↓reduceIte]
              exact ⟨.Err .Length, rfl, by simp [c2, TxResult], by simp⟩
          · have c0 : headerOf w.route_profile = 48 := by
              unfold writeBranch at hB; split at hB
              · rename_i h; exact h.1
              · cases hB
            have h48 : 48 ≤ frame.length := by omega
            have h48_u : (core.convert.num.FromU64U32.from (hdrU w.route_profile)).val = 48 := by
              rw [from_u64_u32_val, hdrU_val, c0]
            have h48_128 : (48#u128).val = 48 := rfl
            obtain ⟨r4, h4, v4⟩ := read_field_some_of_le frame 4#usize 4#usize (by scalar_tac) (by scalar_tac)
            simp at v4
            simp only [concBranch, profile.NativeProfile.impl.write_extent, header_len_eq, u32_to_u64_eq,
              bind_ok, usize_to_u64_eq, h4, response_method_ok_eq, h48, decide_true, Bool.true_and,
              writeExtent, layoutPartition, c0, ↓reduceIte, oct_length]
            by_cases c2 : frame.length = 48
            · have hne_f : (UScalar.cast UScalarTy.U64 (Slice.len frame) !=
                  core.convert.num.FromU64U32.from (hdrU w.route_profile)) = false := by
                simp [u64_eq_iff, hlen, h48_u, c2]
              have hgt_f : ¬ UScalar.cast UScalarTy.U64 (Slice.len frame) > cap := by
                intro hgt; change (UScalar.cast UScalarTy.U64 (Slice.len frame)).val > cap.val at hgt
                rw [hlen] at hgt; omega
              simp only [hne_f, Bool.false_eq_true, ↓reduceIte, hgt_f]
              by_cases c3 : methodOK .response (oct frame) = true <;>
                by_cases c4 : E2E.field (oct frame) 4 4 = 48
              · simp only [c3, u128_eq_iff, v4, h48_128, c4, ↓reduceIte]
                have he48 : 48 ≤ e.outer_bytes.val := by omega
                refine ⟨_, rfl, ?_, by simp⟩
                simp only [hcap, c2, he48, and_self, ↓reduceIte, TxResult, TxRel]
                exact ⟨oct frame, ⟨.headerOnly, List.range 48, [], []⟩, rfl, by rw [oct_length, hlen], rfl⟩
              · simp only [c3, u128_eq_iff, v4, h48_128, c4, decide_false, Bool.false_eq_true, ↓reduceIte]
                exact ⟨.Err .ResponseHeader, rfl, by simp [TxResult], by simp⟩
              · simp only [c3, Bool.false_eq_true, ↓reduceIte]
                exact ⟨.Err .ResponseHeader, rfl, by simp [TxResult], by simp⟩
              · simp only [c3, Bool.false_eq_true, ↓reduceIte]
                exact ⟨.Err .ResponseHeader, rfl, by simp [TxResult], by simp⟩
            · have hne_t : (UScalar.cast UScalarTy.U64 (Slice.len frame) !=
                  core.convert.num.FromU64U32.from (hdrU w.route_profile)) = true := by
                simp [hlen, h48_u, c2]
              simp only [hne_t, ↓reduceIte]
              exact ⟨.Err .Length, rfl, by simp [c2, TxResult], by simp⟩
      · have hcap_ne : (cap != e.outer_bytes) = true := by simp [hcap]
        simp only [hcap_ne, ↓reduceIte]
        refine ⟨.Err .Capacity, rfl, ?_, by simp⟩
        cases hB : writeBranch (headerOf w.route_profile) (oct frame)
        · cases hpt : layoutPartition a (headerOf w.route_profile) .value
          · simp [TxResult]
          · simp [hcap, TxResult]
        · cases hpt : layoutPartition a (headerOf w.route_profile) .headerOnly
          · simp [TxResult]
          · simp [hcap, TxResult]

/-! ## Private header staging -/

theorem stage_refines (src : Slice U8) :
    ∃ r, lease.StagingBuffer.impl.stage src = ok r ∧
      match r with
      | none => (oct src).length ≠ 48
      | some b => octA b.header_image = oct src := by
  unfold lease.StagingBuffer.impl.stage
  by_cases h : src.val.length = 48
  · have hn : Slice.len src = lease.STAGED_HEADER_LEN := by
      apply UScalar.eq_of_val_eq; rw [Slice.len_val]; simp [lease.STAGED_HEADER_LEN, h]
    have hc : core.slice.Slice.copy_from_slice core.marker.CopyU8
        (Array.to_slice (Array.repeat 48#usize 0#u8)) src = ok src := by
      simp only [core.slice.Slice.copy_from_slice]
      have : Slice.len (Array.to_slice (Array.repeat 48#usize 0#u8)) = Slice.len src := by
        apply UScalar.eq_of_val_eq; simp [Array.to_slice, h]
      simp [this]
    have hr : lease.StagingBuffer.impl.stage src =
        ok (some ⟨Array.from_slice (Array.repeat 48#usize 0#u8) src⟩) := by
      unfold lease.StagingBuffer.impl.stage
      simp [hn, Array.to_slice_mut, hc, lift, bind_ok]
    unfold lease.StagingBuffer.impl.stage at hr
    refine ⟨_, hr, ?_⟩
    simp only [octA, oct]
    rw [Array.from_slice_val _ _ (by simpa using h)]
  · have hn : ¬ Slice.len src = lease.STAGED_HEADER_LEN := by
      intro e; apply h; have := congrArg UScalar.val e; rw [Slice.len_val] at this
      simpa [lease.STAGED_HEADER_LEN] using this
    have hb : (Slice.len src != lease.STAGED_HEADER_LEN) = true := by simpa using hn
    simp only [hb, ↓reduceIte]
    exact ⟨none, rfl, by simpa using h⟩

theorem image_refines (b : lease.StagingBuffer) :
    ∃ s, lease.StagingBuffer.impl.image b = ok s ∧ oct s = octA b.header_image :=
  ⟨_, rfl, oct_to_slice _⟩

theorem select_branch_refines (b : lease.StagingBuffer) :
    ∃ br, lease.StagingBuffer.impl.select_branch b = ok br ∧
      absBranch br = Native.AdmittedExtent.branch .tie (octA b.header_image) := by
  unfold lease.StagingBuffer.impl.select_branch
  have hlen : (Array.to_slice b.header_image).length = 48 := by
    simp [Slice.length, Array.to_slice]
  have hnlt : ¬ (Array.to_slice b.header_image).length < 48 := by omega
  simp only [lift, bind_ok, branch_eq, hnlt, ↓reduceIte, oct_to_slice]
  exact ⟨_, rfl, absBranch_conc _⟩

/-! ## Derived `PartialEq` -/

theorem lease_owner_eq_spec (x y : lease.ReturnStatus) :
    ∃ b, lease.ReturnStatus.Insts.CoreCmpPartialEqReturnStatus.eq x y = ok b ∧ (b = true ↔ x = y) := by
  cases x <;> cases y <;> simp [lease.ReturnStatus.Insts.CoreCmpPartialEqReturnStatus.eq, lease.ReturnStatus.read_discriminant]

theorem lease_progress_eq_spec (x y : lease.WaitProgress) :
    ∃ b, lease.WaitProgress.Insts.CoreCmpPartialEqWaitProgress.eq x y = ok b ∧ (b = true ↔ x = y) := by
  cases x <;> cases y <;> simp [lease.WaitProgress.Insts.CoreCmpPartialEqWaitProgress.eq, lease.WaitProgress.read_discriminant]

theorem lease_key_eq_spec (x y : lease.StorageKey) :
    ∃ b, lease.StorageKey.Insts.CoreCmpPartialEqStorageKey.eq x y = ok b ∧ (b = true ↔ x = y) := by
  obtain ⟨x1, x2, x3⟩ := x; obtain ⟨y1, y2, y3⟩ := y
  unfold lease.StorageKey.Insts.CoreCmpPartialEqStorageKey.eq
  by_cases h1 : x1 = y1 <;> by_cases h2 : x2 = y2 <;> by_cases h3 : x3 = y3 <;> simp [h1, h2, h3]

end UpWireNativeCore
