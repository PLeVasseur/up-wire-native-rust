-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Layout

/-!
# `view` and `copy_plan`: trust, storage, access paths and the copy trace

Covers `PeerCompatibility::is_eligible`, `DirectAccessCheck::permits`, `ArrivalFrame::storage_ok`,
`AccessPath::{is_eligible,permits,judged_address}`, `CopyPreparation::{is_eligible,permits}` and
`CopyPlan::{record,staged_header_bytes,copied_payload_bytes}` against `Native.{Trust.eligible,eligiblePath,
storageOK,permitted,judgedAddress,copyTrace}`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native

namespace UpWireNativeCore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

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

theorem storage_ok_refines (rf : view.ArrivalFrame) (a : Agreement) (f : Frame) (hf : FrameOf rf f) :
    view.ArrivalFrame.impl.storage_ok rf = ok (storageOK a f) := by
  obtain ⟨hb, hc, hi, _, hl, hp, _, _⟩ := hf
  unfold view.ArrivalFrame.impl.storage_ok storageOK
  rw [hb, hc, hi, hl, hp]
  cases h : rf.presence <;> simp [presentB]

theorem service_balanced_eq (s : Option copy_plan.CopyService) :
    copy_plan.service_balanced s = ok ((absService s).all fun p => p.1 == p.2) := by
  cases s <;> simp [copy_plan.service_balanced, absService]

theorem reserved_and_safe_eq (c : copy_plan.CopyPreparation) :
    copy_plan.CopyPreparation.impl.reserved_and_safe c = ok (reservedB c.reservation && raceFreeB c.mechanism) := by
  obtain ⟨_, _, r, m⟩ := c
  cases r <;> cases m <;> simp [copy_plan.CopyPreparation.impl.reserved_and_safe, reservedB, raceFreeB]

theorem copy_is_eligible_refines (c : copy_plan.CopyPreparation) (l : layout.NativeLayout) (h : U32)
    (s : Option copy_plan.CopyService) (a : Agreement) (hl : LayoutOf l a)
    (hp : a.path = absPath (.PrivateCopy c)) (hs : a.copyService = absService s) :
    copy_plan.CopyPreparation.impl.is_eligible c l h s = ok (eligiblePath a h.val) := by
  unfold copy_plan.CopyPreparation.impl.is_eligible eligiblePath
  obtain ⟨e, he, _, ho⟩ := extent_spec l h
  rw [hp, hs, reserved_and_safe_eq, service_balanced_eq]
  simp only [absPath, layout.NativeLayout.impl.alignment, bind_ok, lift, divisible_eq, he,
    layout.LayoutExtent.impl.outer_len, cast_u64_u32, extent_of_layout hl, ← ho]
  cases reservedB c.reservation <;> cases raceFreeB c.mechanism <;>
    cases ((absService s).all fun p => p.1 == p.2) <;> simp
  by_cases h1 : c.destination.val = 0 <;> simp [h1, hl.2]

theorem checked_add_cases (x y : U64) :
    (U64.checked_add x y = none ∧ 18446744073709551615 < x.val + y.val) ∨
      (∃ z, U64.checked_add x y = some z ∧ z.val = x.val + y.val) := by
  have h := core.num.checked_add_UScalar_bv_spec x y
  simp only [U64.checked_add]
  split at h
  · rename_i z hz; exact Or.inr ⟨z, hz, h.2.1⟩
  · rename_i hz; exact Or.inl ⟨hz, by simpa using h⟩

theorem copy_permits_refines (c : copy_plan.CopyPreparation) (l : layout.NativeLayout)
    (rf : view.ArrivalFrame) (s : Option copy_plan.CopyService) (a : Agreement) (f : Frame)
    (hl : LayoutOf l a) (hs : a.copyService = absService s) (hf : FrameOf rf f) :
    copy_plan.CopyPreparation.impl.permits c l rf s = ok (permitted (absPath (.PrivateCopy c)) a f) := by
  obtain ⟨hb, hc, _, _, hlen, _, _, _⟩ := hf
  unfold copy_plan.CopyPreparation.impl.permits permitted
  rw [hs, reserved_and_safe_eq, service_balanced_eq]
  simp only [absPath, hb, hc, hlen, hl.2, lift, bind_ok, layout.NativeLayout.impl.alignment, divisible_eq,
    cast_u64_u32]
  have hbase : rf.base.val ≤ 18446744073709551615 := by scalar_tac
  have hdst : c.destination.val ≤ 18446744073709551615 := by scalar_tac
  have hcap1 : c.capacity.val ≤ 18446744073709551615 := by scalar_tac
  have hcap2 : rf.capacity.val ≤ 18446744073709551615 := by scalar_tac
  rcases checked_add_cases c.destination c.capacity with ⟨h1, h1'⟩ | ⟨z1, h1, h1'⟩ <;>
  rcases checked_add_cases rf.base rf.capacity with ⟨h2, h2'⟩ | ⟨z2, h2, h2'⟩ <;>
  simp only [h1, h2, bind_ok] <;>
  cases reservedB c.reservation <;> cases raceFreeB c.mechanism <;>
    cases ((absService s).all fun p => p.1 == p.2) <;> (try simp) <;>
  by_cases e1 : c.destination.val = 0 <;> by_cases e2 : c.destination.val = rf.base.val <;>
  by_cases e3 : c.destination.val % l.alignment_bytes.val = 0 <;>
  by_cases e4 : rf.payload_len.val ≤ c.capacity.val <;>
  (try simp [e1, e2, e3, e4, h1', h2', h1, h2]) <;> omega

theorem access_is_eligible_refines (p : view.AccessPath) (l : layout.NativeLayout) (h : U32)
    (s : Option copy_plan.CopyService) (a : Agreement) (hl : LayoutOf l a)
    (hp : a.path = absPath p) (hs : a.copyService = absService s) :
    view.AccessPath.impl.is_eligible p l h s = ok (eligiblePath a h.val) := by
  cases p with
  | Direct q =>
    simp only [view.AccessPath.impl.is_eligible, peer_eligible_eq, eligiblePath, hp, absPath]
  | PrivateCopy c =>
    simp only [view.AccessPath.impl.is_eligible]
    exact copy_is_eligible_refines c l h s a hl hp hs

theorem access_permits_refines (p : view.AccessPath) (l : layout.NativeLayout) (rf : view.ArrivalFrame)
    (s : Option copy_plan.CopyService) (a : Agreement) (f : Frame) (hl : LayoutOf l a)
    (hs : a.copyService = absService s) (hf : FrameOf rf f) :
    view.AccessPath.impl.permits p l rf s = ok (permitted (absPath p) a f) := by
  cases p with
  | Direct q =>
    simp only [view.AccessPath.impl.permits, direct_view_permits_eq, permitted, absPath, hf.2.2.2.2.2.2.1]
  | PrivateCopy c =>
    simp only [view.AccessPath.impl.permits]
    exact copy_permits_refines c l rf s a f hl hs hf

theorem judged_address_refines (p : view.AccessPath) (rf : view.ArrivalFrame) (a : Agreement) (f : Frame)
    (hp : a.path = absPath p) (hf : FrameOf rf f) :
    ∃ r, view.AccessPath.impl.judged_address p rf = ok r ∧ r.val = judgedAddress a f := by
  cases p with
  | Direct q => exact ⟨rf.base, rfl, by simp [judgedAddress, hp, absPath, hf.1]⟩
  | PrivateCopy c => exact ⟨c.destination, rfl, by simp [judgedAddress, hp, absPath]⟩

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
      simp_all [copy_plan.CopyPlan.impl.staged_header_bytes, copyTrace, absAdmitted] <;>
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
