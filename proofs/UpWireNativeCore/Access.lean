-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Layout
import UpWireNativeCore.E2e

/-!
# `view` and `copy_plan`: trust, storage, access paths and the copy trace

Covers `PeerCompatibility::is_eligible`, `DirectAccessCheck::permits`, `ArrivalFrame::storage_ok`,
`AccessPath::{is_eligible,permits,judged_address}`, `CopyPreparation::{is_eligible,permits}` and
`CopyPlan::{record,staged_header_bytes,copied_payload_bytes}` against live
`UPProtocol.Spec.Wires.Native` and `UPProtocol.Spec.Profile.Wires.Native` (`legalAccessOK`,
`pathChecks`).
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native

namespace UpWireNativeCore

attribute [local simp] u64_eq_iff u32_eq_iff u128_eq_iff

theorem peer_eligible_eq (p : view.PeerCompatibility) :
    view.PeerCompatibility.impl.is_eligible p = ok (Trust.eligible (absTrust p)) := by
  obtain ⟨wl, rl, sh, sl⟩ := p
  cases wl with
  | none => cases sh <;> simp [view.PeerCompatibility.impl.is_eligible, Trust.eligible, absTrust]
  | some v =>
    simp only [view.PeerCompatibility.impl.is_eligible, Trust.eligible, absTrust, bind_ok, Option.any_some,
      Option.map_some]
    by_cases h1 : rl.val ≤ v.val <;> cases sh <;> simp [h1]

theorem direct_view_permits_eq (d : view.DirectAccessCheck) :
    view.DirectAccessCheck.impl.permits d = ok (exclusiveB d.exclusion && Trust.eligible (absTrust d.peer)) := by
  obtain ⟨p, ex⟩ := d
  cases ex <;> simp [view.DirectAccessCheck.impl.permits, exclusiveB, peer_eligible_eq]

theorem direct_view_permits_refines (d : view.DirectAccessCheck) (a : Agreement) (f : Frame)
    (hx : f.exclusive = exclusiveB d.exclusion) :
    ∃ b, view.DirectAccessCheck.impl.permits d = ok b ∧ b = permitted (.direct (absTrust d.peer)) a f :=
  ⟨_, direct_view_permits_eq d, by simp [permitted, hx]⟩

/-- `ArrivalFrame::storage_ok` refines `Native.storageOK` together with the overflow-free 64-bit
address range bound `f.base + f.capacity ≤ U64.max` (matching `Profile.Wires.Native.legalAccessOK`). -/
theorem storage_ok_refines (rf : view.ArrivalFrame) (a : Agreement) (f : Frame) (hf : FrameOf rf f) :
    view.ArrivalFrame.impl.storage_ok rf = ok (storageOK a f && decide (f.base + f.capacity ≤ U64.max)) := by
  obtain ⟨hb, hc, hi, _, hl, hp, _, _⟩ := hf
  unfold view.ArrivalFrame.impl.storage_ok storageOK
  simp only [lift, bind_ok, checked_add_is_some_iff]
  rw [hb, hc, hi, hl, hp]
  cases h : rf.presence <;> simp only [presentB, bind_ok, Bool.false_and, Bool.true_and, ↓reduceIte,
    Bool.false_eq_true]
  by_cases h0 : rf.base.val = 0 <;>
    by_cases hcap : rf.payload_len.val ≤ rf.capacity.val <;>
    by_cases hini : rf.payload_len.val ≤ rf.initialized.val <;>
    simp [h0, hcap, hini]

theorem service_balanced_eq (s : Option copy_plan.CopyService) :
    copy_plan.service_balanced s = ok ((absService s).all fun p => p.1 == p.2) := by
  cases s <;> simp [copy_plan.service_balanced, absService]

theorem reserved_and_safe_eq (c : copy_plan.CopyPreparation) :
    copy_plan.CopyPreparation.impl.reserved_and_safe c = ok (reservedB c.reservation && raceFreeB c.mechanism) := by
  obtain ⟨_, _, r, m⟩ := c
  cases r <;> cases m <;> simp [copy_plan.CopyPreparation.impl.reserved_and_safe, reservedB, raceFreeB]

/-- `CopyPreparation::is_eligible` refines `Native.eligiblePath` together with the overflow-free
64-bit destination range bound `destination + capacity ≤ U64.max` (matching
`Profile.Wires.Native.pathChecks`). -/
theorem copy_is_eligible_refines (c : copy_plan.CopyPreparation) (l : layout.NativeLayout) (h : U32)
    (s : Option copy_plan.CopyService) (a : Agreement) (hl : LayoutOf l a)
    (hp : a.path = absPath (.PrivateCopy c)) (hs : a.copyService = absService s) :
    copy_plan.CopyPreparation.impl.is_eligible c l h s =
      ok (eligiblePath a h.val && decide (c.destination.val + c.capacity.val ≤ U64.max)) := by
  unfold copy_plan.CopyPreparation.impl.is_eligible eligiblePath
  obtain ⟨e, he, _, ho⟩ := extent_spec l h
  rw [hp, hs, reserved_and_safe_eq, service_balanced_eq]
  simp only [absPath, layout.NativeLayout.impl.alignment, bind_ok, lift, checked_add_is_some_iff,
    divisible_eq, he, layout.LayoutExtent.impl.outer_len, from_u64_u32_val, extent_of_layout hl, ← ho]
  cases reservedB c.reservation <;> cases raceFreeB c.mechanism <;>
    cases ((absService s).all fun p => p.1 == p.2) <;> simp
  by_cases h1 : c.destination.val = 0 <;>
    by_cases hdiv : c.destination.val % l.alignment_bytes.val = 0 <;>
    simp [h1, hdiv, hl.2, Bool.and_comm]

/-- `CopyPreparation::permits` refines `Native.permitted` together with overflow-free 64-bit bounds
for both destination and source allocations (matching `Profile.Wires.Native.legalAccessOK`). -/
theorem copy_permits_refines (c : copy_plan.CopyPreparation) (l : layout.NativeLayout)
    (rf : view.ArrivalFrame) (s : Option copy_plan.CopyService) (a : Agreement) (f : Frame)
    (hl : LayoutOf l a) (hs : a.copyService = absService s) (hf : FrameOf rf f) :
    copy_plan.CopyPreparation.impl.permits c l rf s =
      ok (permitted (absPath (.PrivateCopy c)) a f &&
        decide (c.destination.val + c.capacity.val ≤ U64.max ∧ f.base + f.capacity ≤ U64.max)) := by
  obtain ⟨hb, hc, _, _, hlen, _, _, _⟩ := hf
  unfold copy_plan.CopyPreparation.impl.permits permitted
  rw [hs, reserved_and_safe_eq, service_balanced_eq]
  simp only [absPath, hb, hc, hlen, hl.2, lift, bind_ok, layout.NativeLayout.impl.alignment, divisible_eq,
    from_u64_u32_val]
  rcases checked_add_cases c.destination c.capacity with ⟨h1, h1'⟩ | ⟨z1, h1, h1'⟩ <;>
  rcases checked_add_cases rf.base rf.capacity with ⟨h2, h2'⟩ | ⟨z2, h2, h2'⟩
  · simp only [u64_max_eq] at h1' h2'
    simp [h1]; omega
  · simp only [u64_max_eq] at h1'
    simp [h1]; omega
  · simp only [u64_max_eq] at h2'
    simp [h1, h2]; omega
  · have hz1 : c.destination.val + c.capacity.val ≤ U64.max := by
      have hb : z1.val < 18446744073709551616 := by have := z1.hBounds; simpa using this
      rw [u64_max_eq]; omega
    have hz2 : rf.base.val + rf.capacity.val ≤ U64.max := by
      have hb : z2.val < 18446744073709551616 := by have := z2.hBounds; simpa using this
      rw [u64_max_eq]; omega
    simp only [h1, h2, hz1, hz2, and_self, decide_true, Bool.and_true]
    cases reservedB c.reservation <;> cases raceFreeB c.mechanism <;>
      cases ((absService s).all fun p => p.1 == p.2) <;> simp
    by_cases e1 : c.destination.val = 0 <;> by_cases e2 : c.destination.val = rf.base.val <;>
    by_cases e3 : c.destination.val % l.alignment_bytes.val = 0 <;>
    by_cases e4 : rf.payload_len.val ≤ c.capacity.val <;>
    by_cases e5 : c.destination.val + c.capacity.val ≤ rf.base.val <;>
    by_cases e6 : rf.base.val + rf.capacity.val ≤ c.destination.val <;>
    simp [e1, e2, e3, e4, e5, e6, h1', h2']

theorem access_is_eligible_refines (p : view.AccessPath) (l : layout.NativeLayout) (h : U32)
    (s : Option copy_plan.CopyService) (a : Agreement) (hl : LayoutOf l a)
    (hp : a.path = absPath p) (hs : a.copyService = absService s) :
    view.AccessPath.impl.is_eligible p l h s =
      ok (eligiblePath a h.val &&
        match p with
        | .Direct _ => true
        | .PrivateCopy c => decide (c.destination.val + c.capacity.val ≤ U64.max)) := by
  cases p with
  | Direct q =>
    simp only [view.AccessPath.impl.is_eligible, peer_eligible_eq, eligiblePath, hp, absPath, Bool.and_true]
  | PrivateCopy c =>
    simp only [view.AccessPath.impl.is_eligible]
    exact copy_is_eligible_refines c l h s a hl hp hs

theorem access_permits_refines (p : view.AccessPath) (l : layout.NativeLayout) (rf : view.ArrivalFrame)
    (s : Option copy_plan.CopyService) (a : Agreement) (f : Frame) (hl : LayoutOf l a)
    (hs : a.copyService = absService s) (hf : FrameOf rf f) :
    view.AccessPath.impl.permits p l rf s =
      ok (permitted (absPath p) a f &&
        match p with
        | .Direct _ => true
        | .PrivateCopy c =>
            decide (c.destination.val + c.capacity.val ≤ U64.max ∧ f.base + f.capacity ≤ U64.max)) := by
  cases p with
  | Direct q =>
    simp only [view.AccessPath.impl.permits, direct_view_permits_eq, permitted, absPath,
      hf.2.2.2.2.2.2.1, Bool.and_true]
  | PrivateCopy c =>
    simp only [view.AccessPath.impl.permits]
    exact copy_permits_refines c l rf s a f hl hs hf

/-- Bridge to live `UPProtocol.Spec.Profile.Wires.Native.legalAccessOK`: whenever `storage_ok` and
`AccessPath::permits` both accept an owned frame on a 64-bit platform (`addressLimit = 2 ^ 64`),
`Profile.Wires.Native.legalAccessOK` holds. -/
theorem storage_and_permits_imply_profile_legalAccessOK
    (ctx : UPProtocol.Profile.Wires.Native.ProfileContext) (p : view.AccessPath)
    (l : layout.NativeLayout) (rf : view.ArrivalFrame) (s : Option copy_plan.CopyService)
    (a : Agreement) (f : Frame)
    (hlim : ctx.addressLimit = 2 ^ 64) (hrec : f.records = .owned)
    (hl : LayoutOf l a) (hp : a.path = absPath p) (hs : a.copyService = absService s)
    (hf : FrameOf rf f)
    (hst : view.ArrivalFrame.impl.storage_ok rf = ok true)
    (hpm : view.AccessPath.impl.permits p l rf s = ok true) :
    UPProtocol.Profile.Wires.Native.legalAccessOK ctx a f = true := by
  rw [storage_ok_refines rf a f hf] at hst
  rw [access_permits_refines p l rf s a f hl hs hf] at hpm
  simp only [ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at hst hpm
  obtain ⟨hst_ok, hbase_cap⟩ := hst
  obtain ⟨hpm_ok, hpm_rng⟩ := hpm
  unfold storageOK at hst_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_ok
  obtain ⟨_, hbase0, hlen_cap, hlen_ini⟩ := hst_ok
  have hbase_lt : f.base < 2 ^ 64 := by
    rw [hf.1]; have := rf.base.hBounds; simpa using this
  have hbase_sum : f.base + f.capacity ≤ 2 ^ 64 := by
    simp only [u64_max_eq] at hbase_cap; omega
  unfold UPProtocol.Profile.Wires.Native.legalAccessOK
    UPProtocol.Profile.Wires.Native.payloadContained
    UPProtocol.Profile.Wires.Native.backingFree
  rw [hp, hrec, hlim]
  cases p with
  | Direct q =>
    unfold permitted at hpm_ok
    simp only [absPath, Bool.and_eq_true, decide_eq_true_eq] at hpm_ok ⊢
    exact ⟨hpm_ok.1, hlen_cap, hbase0, hbase_lt, hbase_sum, hlen_ini⟩
  | PrivateCopy c =>
    unfold permitted at hpm_ok
    simp only [absPath, Bool.and_eq_true, decide_eq_true_eq] at hpm_ok hpm_rng ⊢
    obtain ⟨⟨⟨hres, hsafe⟩, _⟩, hdest0, hne, _, hlen_dest, hdisj⟩ := hpm_ok
    have hdest_lt : c.destination.val < 2 ^ 64 := by
      have := c.destination.hBounds; simpa using this
    have hdest_sum : c.destination.val + c.capacity.val ≤ 2 ^ 64 := by
      have := hpm_rng.1; simp only [u64_max_eq] at this; omega
    exact ⟨⟨⟨⟨⟨hlen_cap, hbase0, hbase_lt, hbase_sum, hlen_ini⟩, hres⟩, hsafe⟩,
      hdest0, hdest_lt, hdest_sum, hne, hlen_dest⟩, hdisj⟩

/-- Bridge to live `UPProtocol.Spec.Profile.Wires.Native.pathChecks`: a reserved, race-free,
non-null copy destination whose `destination + capacity` overflows `U64.max` is refused by both
`CopyPreparation::is_eligible` and `Profile.Wires.Native.pathChecks` (`.addressRange U64.max`). -/
theorem copy_wrap_refused_matches_profile_pathChecks
    (ctx : UPProtocol.Profile.Wires.Native.ProfileContext) (c : copy_plan.CopyPreparation)
    (l : layout.NativeLayout) (h : U32) (s : Option copy_plan.CopyService) (a : Agreement)
    (hlim : ctx.addressLimit = U64.max) (hl : LayoutOf l a)
    (hp : a.path = absPath (.PrivateCopy c)) (hs : a.copyService = absService s)
    (hres : c.reservation = .Reserved) (hsafe : c.mechanism = .RaceFree)
    (hdest0 : c.destination.val ≠ 0) (hwrap : U64.max < c.destination.val + c.capacity.val) :
    copy_plan.CopyPreparation.impl.is_eligible c l h s = ok false ∧
      UPProtocol.Profile.Wires.Native.pathChecks ctx a h.val = some (.addressRange U64.max) := by
  simp only [u64_max_eq] at hwrap
  constructor
  · rw [copy_is_eligible_refines c l h s a hl hp hs]
    simp; omega
  · unfold UPProtocol.Profile.Wires.Native.pathChecks
    rw [hp, hlim]
    simp [absPath, hres, hsafe, reservedB, raceFreeB, hdest0]
    omega

theorem judged_address_refines (p : view.AccessPath) (rf : view.ArrivalFrame) (a : Agreement) (f : Frame)
    (hp : a.path = absPath p) (hf : FrameOf rf f) :
    ∃ r, view.AccessPath.impl.judged_address p rf = ok r ∧ r.val = judgedAddress a f := by
  cases p with
  | Direct q => exact ⟨rf.base, rfl, by simp [judgedAddress, hp, absPath, hf.1]⟩
  | PrivateCopy c => exact ⟨c.destination, rfl, by simp [judgedAddress, hp, absPath]⟩

theorem judged_storage_refines (p : view.AccessPath) (rf : view.ArrivalFrame) (a : Agreement) (f : Frame)
    (hp : a.path = absPath p) (hf : FrameOf rf f) :
    ∃ r, view.AccessPath.impl.judged_storage p rf = ok r ∧
      r.1.val = judgedAddress a f ∧
      r.2.val = match a.path with | .direct _ => f.capacity | .copy _ cap _ _ => cap := by
  cases p with
  | Direct q => exact ⟨(rf.base, rf.capacity), rfl, by simp [judgedAddress, hp, absPath, hf.1],
      by simp [hp, absPath, hf.2.1]⟩
  | PrivateCopy c => exact ⟨(c.destination, c.capacity), rfl, by simp [judgedAddress, hp, absPath],
      by simp [hp, absPath]⟩

/-! ## `ArrivalFrame` construction from `up-core` `LeaseEvidence` and getters -/

theorem arrival_frame_from_lease_evidence_refines (ev : up_core.frame.LeaseEvidence)
    (payload_len : U64) (presence : view.PayloadPresence) (encoding_id : U16)
    (writer : Option view.WriterEvidence) :
    ∃ r, view.ArrivalFrame.impl.from_lease_evidence ev payload_len presence encoding_id writer = ok r ∧
      match r with
      | .Ok rf =>
          ev.payload_base.val ≠ 0 ∧
          0 < ev.payload_align.val ∧
          (ev.payload_align.val &&& (ev.payload_align.val - 1)) = 0 ∧
          ev.initialized_len.val ≤ ev.extent.val ∧
          (ev.payload_base.val &&& (ev.payload_align.val - 1)) = 0 ∧
          ev.payload_base.val + ev.extent.val ≤ Usize.max ∧
          rf.base.val = ev.payload_base.val ∧
          rf.capacity.val = ev.extent.val ∧
          rf.initialized.val = ev.initialized_len.val ∧
          rf.generation = ev.generation ∧
          rf.payload_len = payload_len ∧
          rf.presence = presence ∧
          rf.exclusion = (match ev.access_class with | .Held => .Exclusive | .SourceAccess => .Shared) ∧
          rf.encoding_id = encoding_id ∧
          rf.writer = writer
      | .Err e =>
          absRefusal e = some .storage ∧
          (ev.payload_base.val = 0 ∨
            ¬ (0 < ev.payload_align.val ∧
               (ev.payload_align.val &&& (ev.payload_align.val - 1)) = 0 ∧
               ev.initialized_len.val ≤ ev.extent.val ∧
               (ev.payload_base.val &&& (ev.payload_align.val - 1)) = 0 ∧
               ev.payload_base.val + ev.extent.val ≤ Usize.max)) := by
  unfold view.ArrivalFrame.impl.from_lease_evidence
  by_cases h0 : ev.payload_base = 0#usize
  · simp only [h0, ↓reduceIte]
    exact ⟨.Err .Storage, rfl, rfl, Or.inl rfl⟩
  · have h0v : ev.payload_base.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
    simp only [h0, ↓reduceIte, lease_evidence_is_valid_eq, h0v, false_or, bind_ok]
    by_cases hv : 0 < ev.payload_align.val ∧
        (ev.payload_align.val &&& (ev.payload_align.val - 1)) = 0 ∧
        ev.initialized_len.val ≤ ev.extent.val ∧
        (ev.payload_base.val &&& (ev.payload_align.val - 1)) = 0 ∧
        ev.payload_base.val + ev.extent.val ≤ Usize.max
    · have hdec : decide (0 < ev.payload_align.val ∧
          (ev.payload_align.val &&& (ev.payload_align.val - 1)) = 0 ∧
          ev.initialized_len.val ≤ ev.extent.val ∧
          (ev.payload_base.val &&& (ev.payload_align.val - 1)) = 0 ∧
          ev.payload_base.val + ev.extent.val ≤ Usize.max) = true := decide_eq_true hv
      rw [hdec]
      simp only [↓reduceIte, usize_to_u64_eq, u32_to_u64_eq, bind_ok]
      cases ev.access_class <;> (
        simp only [bind_ok]
        exact ⟨.Ok _, rfl, h0v, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2,
          cast_u64_usize _, from_u64_u32_val _, from_u64_u32_val _, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · have hdec : decide (0 < ev.payload_align.val ∧
          (ev.payload_align.val &&& (ev.payload_align.val - 1)) = 0 ∧
          ev.initialized_len.val ≤ ev.extent.val ∧
          (ev.payload_base.val &&& (ev.payload_align.val - 1)) = 0 ∧
          ev.payload_base.val + ev.extent.val ≤ Usize.max) = false := decide_eq_false hv
      rw [hdec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨.Err .Storage, rfl, rfl, hv⟩

theorem arrival_frame_base_refines (rf : view.ArrivalFrame) (f : Frame) (hf : FrameOf rf f) :
    ∃ v, view.ArrivalFrame.impl.base rf = ok v ∧ v.val = f.base := ⟨_, rfl, hf.1.symm⟩

theorem arrival_frame_capacity_refines (rf : view.ArrivalFrame) (f : Frame) (hf : FrameOf rf f) :
    ∃ v, view.ArrivalFrame.impl.capacity rf = ok v ∧ v.val = f.capacity := ⟨_, rfl, hf.2.1.symm⟩

theorem arrival_frame_initialized_refines (rf : view.ArrivalFrame) (f : Frame) (hf : FrameOf rf f) :
    ∃ v, view.ArrivalFrame.impl.initialized rf = ok v ∧ v.val = f.initialized := ⟨_, rfl, hf.2.2.1.symm⟩

theorem arrival_frame_generation_refines (rf : view.ArrivalFrame) (f : Frame) (hf : FrameOf rf f) :
    ∃ v, view.ArrivalFrame.impl.generation rf = ok v ∧ v.val = f.generation := ⟨_, rfl, hf.2.2.2.1.symm⟩

theorem arrival_frame_payload_len_refines (rf : view.ArrivalFrame) (f : Frame) (hf : FrameOf rf f) :
    ∃ v, view.ArrivalFrame.impl.payload_len rf = ok v ∧ v.val = f.packet.bytes.length :=
  ⟨_, rfl, hf.2.2.2.2.1.symm⟩

theorem arrival_frame_presence_refines (rf : view.ArrivalFrame) (f : Frame) (hf : FrameOf rf f) :
    ∃ v, view.ArrivalFrame.impl.presence rf = ok v ∧ presentB v = f.packet.present :=
  ⟨_, rfl, hf.2.2.2.2.2.1.symm⟩

theorem arrival_frame_exclusion_refines (rf : view.ArrivalFrame) (f : Frame) (hf : FrameOf rf f) :
    ∃ v, view.ArrivalFrame.impl.exclusion rf = ok v ∧ exclusiveB v = f.exclusive :=
  ⟨_, rfl, hf.2.2.2.2.2.2.1.symm⟩

theorem arrival_frame_encoding_id_refines (rf : view.ArrivalFrame) (f : Frame) (hf : FrameOf rf f) :
    ∃ v, view.ArrivalFrame.impl.encoding_id rf = ok v ∧ v.val = f.packet.encoding :=
  ⟨_, rfl, hf.2.2.2.2.2.2.2.symm⟩

theorem arrival_frame_writer_refines (rf : view.ArrivalFrame) :
    ∃ v, view.ArrivalFrame.impl.writer rf = ok v ∧ v = rf.writer := ⟨_, rfl, rfl⟩

/-! ## Copy trace (`Native.copyTrace`) -/

theorem record_refines (staged : Option profile.AdmittedExtent) (len : Option U64) :
    ∃ p, copy_plan.CopyPlan.impl.record staged len = ok p ∧ p.staged = staged ∧ p.witnessed_len = len :=
  ⟨_, rfl, rfl, rfl⟩

theorem staged_header_bytes_refines (plan : copy_plan.CopyPlan) {m : Mode} {a : Agreement} {f : Frame}
    (r : Report) (img : Option (CopyWitness m a f)) (hs : r.staged = plan.staged.map absAdmitted)
    (hi : img.map (fun w => w.image.length) = plan.witnessed_len.map (·.val)) :
    ∃ o, copy_plan.CopyPlan.impl.staged_header_bytes plan = ok o ∧ (o.map (·.val)).toList = (copyTrace r img).1 := by
  obtain ⟨st, wl⟩ := plan
  simp only [Option.map] at hs hi
  cases st with
  | none =>
    cases img <;> cases wl <;>
      simp_all [copy_plan.CopyPlan.impl.staged_header_bytes, copyTrace]
  | some x =>
    cases x <;> cases img <;> cases wl <;>
      simp_all [copy_plan.CopyPlan.impl.staged_header_bytes, copyTrace, absAdmitted]
    exact ⟨_, rfl, rfl⟩

theorem copied_payload_bytes_refines (plan : copy_plan.CopyPlan) {m : Mode} {a : Agreement} {f : Frame}
    (r : Report) (img : Option (CopyWitness m a f)) (hs : r.staged = plan.staged.map absAdmitted)
    (hi : img.map (fun w => w.image.length) = plan.witnessed_len.map (·.val)) :
    ∃ o, copy_plan.CopyPlan.impl.copied_payload_bytes plan = ok o ∧ (o.map (·.val)).toList = (copyTrace r img).2 := by
  obtain ⟨st, wl⟩ := plan
  simp only [Option.map] at hs hi
  cases st with
  | none =>
    cases img <;> cases wl <;>
      simp_all [copy_plan.CopyPlan.impl.copied_payload_bytes, copyTrace]
  | some x =>
    cases x <;> cases img <;> cases wl <;>
      simp_all [copy_plan.CopyPlan.impl.copied_payload_bytes, copyTrace, absAdmitted] <;>
      exact ⟨_, rfl, rfl⟩

end UpWireNativeCore
