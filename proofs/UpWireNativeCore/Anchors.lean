-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Headline

/-!
# Spec anchors for the A01 obligations

Every headline in `UpWireNativeCore.Headline` is kept unchanged. A01 requires each obligation's
statement to name a declaration of a blob-verified `UPProtocol.Spec` module. The headlines of the
52 operations below (43 derived `Clone`s, 8 derived `PartialEq::eq` and `CopyPlan::record`) state
their result only in Rust terms. Each `*_anchored` theorem restates that result unchanged and adds
the pinned-spec view it feeds:

* `Clone`: the clone has the same spec abstraction (`Native.Atom`, `Native.Span`, `SetupCause`,
  `Native.Path`, `Native.Trust`, `Native.Frame`, `Native.Writer`, `Native.AdmittedExtent`,
  `Native.Branch`, `Native.Shape`, `Rpc.Owner`, `Native.Bound`, `Native.Wait`, `Native.Signal`,
  `Native.Progress`, `Native.Key`, `Native.Transport`, `Native.Tx`, ...), or stands for the same
  spec agreement / mode (`LayoutOf`, `SetupOf`, `WireOf`, `ProfileOf`).
* `PartialEq::eq`: equality is decided exactly as equality of the spec abstraction where that
  abstraction is injective (`Branch`, `AdmittedExtent`, `Rpc.Owner`, `Progress`, `Key`); for
  `NativeLayout`, `LayoutExtent` and `NativeWireError` a `true` result implies the same spec view.
* `CopyPlan::record`: the recorded staged extent is the spec `AdmittedExtent` it was given.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native
open UpWireNativeCore

namespace UpWireNativeCore.Headline

/-! ## `copy_plan` -/

theorem storage_reservation_clone_anchored (x : copy_plan.StorageReservation) :
    ∃ r, copy_plan.StorageReservation.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ d c m, (absPath (.PrivateCopy ⟨d, c, r, m⟩) : Path) = absPath (.PrivateCopy ⟨d, c, x, m⟩)) := by
  obtain ⟨r, h, hr⟩ := storage_reservation_clone_refines x
  exact ⟨r, h, hr, fun _ _ _ => by rw [hr]⟩

theorem copy_mechanism_clone_anchored (x : copy_plan.CopyMechanism) :
    ∃ r, copy_plan.CopyMechanism.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ a al, (absTransport (.Forwarding a al r) : Transport) = absTransport (.Forwarding a al x)) := by
  obtain ⟨r, h, hr⟩ := copy_mechanism_clone_refines x
  exact ⟨r, h, hr, fun _ _ => by rw [hr]⟩

theorem copy_service_clone_anchored (x : copy_plan.CopyService) :
    ∃ r, copy_plan.CopyService.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ a : Agreement, a.copyService = absService (some r) ↔ a.copyService = absService (some x)) := by
  obtain ⟨r, h, hr⟩ := copy_service_clone_refines x
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

theorem copy_preparation_clone_anchored (x : copy_plan.CopyPreparation) :
    ∃ r, copy_plan.CopyPreparation.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absPath (.PrivateCopy r) : Path) = absPath (.PrivateCopy x)) := by
  obtain ⟨r, h, hr⟩ := copy_preparation_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem copy_plan_clone_anchored (x : copy_plan.CopyPlan) :
    ∃ r, copy_plan.CopyPlan.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (r.staged.map absAdmitted : Option Native.AdmittedExtent) = x.staged.map absAdmitted) := by
  obtain ⟨r, h, hr⟩ := copy_plan_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem copy_plan_record_anchored (staged : Option profile.AdmittedExtent) (len : Option U64) :
    ∃ p, copy_plan.CopyPlan.impl.record staged len = ok p ∧ (p.staged = staged ∧ p.witnessed_len = len ∧
      (p.staged.map absAdmitted : Option Native.AdmittedExtent) = staged.map absAdmitted) := by
  obtain ⟨p, h, hs, hl⟩ := copy_plan_record_refines staged len
  exact ⟨p, h, hs, hl, by rw [hs]⟩

/-! ## `layout` -/

theorem scalar_kind_clone_anchored (x : layout.ScalarKind) :
    ∃ r, layout.ScalarKind.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      width (absAtom r) = width (absAtom x)) := by
  obtain ⟨r, h, hr⟩ := scalar_kind_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem field_span_clone_anchored (x : layout.FieldSpan) :
    ∃ r, layout.FieldSpan.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absSpan r : Span) = absSpan x) := by
  obtain ⟨r, h, hr⟩ := field_span_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem native_wire_error_clone_anchored (x : layout.NativeWireError) :
    ∃ r, layout.NativeWireError.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absCause r : Option SetupCause) = absCause x ∧ (absRefusal r : Option Refusal) = absRefusal x) := by
  obtain ⟨r, h, hr⟩ := native_wire_error_clone_refines x
  exact ⟨r, h, hr, by rw [hr], by rw [hr]⟩

theorem native_layout_clone_anchored (x : layout.NativeLayout) :
    ∃ r, layout.NativeLayout.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ a : Agreement, LayoutOf r a ↔ LayoutOf x a) := by
  obtain ⟨r, h, hr⟩ := native_layout_clone_refines x
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

theorem layout_extent_clone_anchored (x : layout.LayoutExtent) :
    ∃ r, layout.LayoutExtent.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (a : Agreement) (h : Nat), (r.offset_bytes.val = offset a h ↔ x.offset_bytes.val = offset a h) ∧
        (r.outer_bytes.val = extent a h ↔ x.outer_bytes.val = extent a h)) := by
  obtain ⟨r, h, hr⟩ := layout_extent_clone_refines x
  exact ⟨r, h, hr, fun _ _ => by rw [hr]; exact ⟨Iff.rfl, Iff.rfl⟩⟩

theorem layout_agreement_clone_anchored (x : layout.LayoutAgreement) :
    ∃ r, layout.LayoutAgreement.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (p : DeploymentProfile) (q : layout.WireSetup) (m : Mode) (a : Agreement),
        SetupOf p { q with value_layout := { q.value_layout with agreement := r } } m a ↔
          SetupOf p { q with value_layout := { q.value_layout with agreement := x } } m a) := by
  obtain ⟨r, h, hr⟩ := layout_agreement_clone_refines x
  exact ⟨r, h, hr, fun _ _ _ _ => by rw [hr]⟩

theorem declaration_check_clone_anchored (x : layout.DeclarationCheck) :
    ∃ r, layout.DeclarationCheck.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (p : DeploymentProfile) (q : layout.WireSetup) (m : Mode) (a : Agreement),
        SetupOf p { q with value_layout := { q.value_layout with declaration := r } } m a ↔
          SetupOf p { q with value_layout := { q.value_layout with declaration := x } } m a) := by
  obtain ⟨r, h, hr⟩ := declaration_check_clone_refines x
  exact ⟨r, h, hr, fun _ _ _ _ => by rw [hr]⟩

theorem release_check_clone_anchored (x : layout.ReleaseCheck) :
    ∃ r, layout.ReleaseCheck.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (p : DeploymentProfile) (a : Agreement), ReleaseOf p r a ↔ ReleaseOf p x a) := by
  obtain ⟨r, h, hr⟩ := release_check_clone_refines x
  exact ⟨r, h, hr, fun _ _ => by rw [hr]⟩

theorem registry_state_clone_anchored (x : layout.RegistryState) :
    ∃ r, layout.RegistryState.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ d : Rpc.Deployment, RegistryOf r d ↔ RegistryOf x d) := by
  obtain ⟨r, h, hr⟩ := registry_state_clone_refines x
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

theorem extent_ceiling_clone_anchored (x : layout.ExtentCeiling) :
    ∃ r, layout.ExtentCeiling.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (p : DeploymentProfile) (q : layout.WireSetup) (m : Mode) (a : Agreement),
        SetupOf p { q with ceiling := r } m a ↔ SetupOf p { q with ceiling := x } m a) := by
  obtain ⟨r, h, hr⟩ := extent_ceiling_clone_refines x
  exact ⟨r, h, hr, fun _ _ _ _ => by rw [hr]⟩

theorem layout_evidence_clone_anchored (x : layout.LayoutEvidence) :
    ∃ r, layout.LayoutEvidence.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (p : DeploymentProfile) (q : layout.WireSetup) (m : Mode) (a : Agreement),
        SetupOf p { q with value_layout := r } m a ↔ SetupOf p { q with value_layout := x } m a) := by
  obtain ⟨r, h, hr⟩ := layout_evidence_clone_refines x
  exact ⟨r, h, hr, fun _ _ _ _ => by rw [hr]⟩

theorem encoding_evidence_clone_anchored (x : layout.EncodingEvidence) :
    ∃ r, layout.EncodingEvidence.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (p : DeploymentProfile) (q : layout.WireSetup) (m : Mode) (a : Agreement),
        SetupOf p { q with encoding := r } m a ↔ SetupOf p { q with encoding := x } m a) := by
  obtain ⟨r, h, hr⟩ := encoding_evidence_clone_refines x
  exact ⟨r, h, hr, fun _ _ _ _ => by rw [hr]⟩

theorem access_evidence_clone_anchored (x : layout.AccessEvidence) :
    ∃ r, layout.AccessEvidence.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (p : DeploymentProfile) (q : layout.WireSetup) (m : Mode) (a : Agreement),
        SetupOf p { q with access := r } m a ↔ SetupOf p { q with access := x } m a) := by
  obtain ⟨r, h, hr⟩ := access_evidence_clone_refines x
  exact ⟨r, h, hr, fun _ _ _ _ => by rw [hr]⟩

theorem writer_requirement_clone_anchored (x : layout.WriterRequirement) :
    ∃ r, layout.WriterRequirement.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (p : DeploymentProfile) (q : layout.WireSetup) (m : Mode) (a : Agreement),
        SetupOf p { q with writer := r } m a ↔ SetupOf p { q with writer := x } m a) := by
  obtain ⟨r, h, hr⟩ := writer_requirement_clone_refines x
  exact ⟨r, h, hr, fun _ _ _ _ => by rw [hr]⟩

theorem native_layout_eq_anchored (x y : layout.NativeLayout) :
    ∃ b, layout.NativeLayout.Insts.CoreCmpPartialEqNativeLayout.eq x y = ok b ∧ ((b = true ↔ x = y) ∧
      (b = true → ∀ a : Agreement, LayoutOf x a ↔ LayoutOf y a)) := by
  obtain ⟨b, h, hb⟩ := native_layout_eq_refines x y
  exact ⟨b, h, hb, fun t _ => by rw [hb.1 t]⟩

theorem layout_extent_eq_anchored (x y : layout.LayoutExtent) :
    ∃ b, layout.LayoutExtent.Insts.CoreCmpPartialEqLayoutExtent.eq x y = ok b ∧ ((b = true ↔ x = y) ∧
      (b = true → ∀ (a : Agreement) (h : Nat),
        (x.offset_bytes.val = offset a h ↔ y.offset_bytes.val = offset a h) ∧
        (x.outer_bytes.val = extent a h ↔ y.outer_bytes.val = extent a h))) := by
  obtain ⟨b, h, hb⟩ := layout_extent_eq_refines x y
  exact ⟨b, h, hb, fun t _ _ => by rw [hb.1 t]; exact ⟨Iff.rfl, Iff.rfl⟩⟩

theorem native_wire_error_eq_anchored (x y : layout.NativeWireError) :
    ∃ b, layout.NativeWireError.Insts.CoreCmpPartialEqNativeWireError.eq x y = ok b ∧ ((b = true ↔ x = y) ∧
      (b = true → (absCause x : Option SetupCause) = absCause y ∧
        (absRefusal x : Option Refusal) = absRefusal y)) := by
  obtain ⟨b, h, hb⟩ := native_wire_error_eq_refines x y
  exact ⟨b, h, hb, fun t => by rw [hb.1 t]; exact ⟨rfl, rfl⟩⟩

/-! ## `view` -/

theorem writer_evidence_clone_anchored (x : view.WriterEvidence) :
    ∃ r, view.WriterEvidence.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (fp : U64) (a : Agreement) (w : Option Writer), WriterOf fp a (some r) w ↔ WriterOf fp a (some x) w) := by
  obtain ⟨r, h, hr⟩ := writer_evidence_clone_refines x
  exact ⟨r, h, hr, fun _ _ _ => by rw [hr]⟩

theorem payload_presence_clone_anchored (x : view.PayloadPresence) :
    ∃ r, view.PayloadPresence.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ f : Frame, f.packet.present = presentB r ↔ f.packet.present = presentB x) := by
  obtain ⟨r, h, hr⟩ := payload_presence_clone_refines x
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

theorem writer_exclusion_clone_anchored (x : view.WriterExclusion) :
    ∃ r, view.WriterExclusion.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ f : Frame, f.exclusive = exclusiveB r ↔ f.exclusive = exclusiveB x) := by
  obtain ⟨r, h, hr⟩ := writer_exclusion_clone_refines x
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

theorem sharing_mode_clone_anchored (x : view.SharingMode) :
    ∃ r, view.SharingMode.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ p : view.PeerCompatibility, (absTrust { p with sharing := r } : Trust) = absTrust { p with sharing := x }) := by
  obtain ⟨r, h, hr⟩ := sharing_mode_clone_refines x
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

theorem peer_compatibility_clone_anchored (x : view.PeerCompatibility) :
    ∃ r, view.PeerCompatibility.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      Trust.eligible (absTrust r) = Trust.eligible (absTrust x)) := by
  obtain ⟨r, h, hr⟩ := peer_compatibility_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem access_path_clone_anchored (x : view.AccessPath) :
    ∃ r, view.AccessPath.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ (absPath r : Path) = absPath x) := by
  obtain ⟨r, h, hr⟩ := access_path_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem direct_view_check_clone_anchored (x : view.DirectAccessCheck) :
    ∃ r, view.DirectAccessCheck.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (Path.direct (absTrust r.peer) : Path) = Path.direct (absTrust x.peer) ∧
        exclusiveB r.exclusion = exclusiveB x.exclusion) := by
  obtain ⟨r, h, hr⟩ := direct_view_check_clone_refines x
  exact ⟨r, h, hr, by rw [hr], by rw [hr]⟩

/-! ## `profile` -/

theorem native_profile_clone_anchored (x : profile.NativeProfile) :
    ∃ r, profile.NativeProfile.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ m : Mode, ProfileOf r m ↔ ProfileOf x m) := by
  obtain ⟨r, h, hr⟩ := native_profile_clone_refines x
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

theorem access_branch_clone_anchored (x : profile.AccessBranch) :
    ∃ r, profile.AccessBranch.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absBranch r : Branch) = absBranch x) := by
  obtain ⟨r, h, hr⟩ := access_branch_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem admitted_extent_clone_anchored (x : profile.AdmittedExtent) :
    ∃ r, profile.AdmittedExtent.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absAdmitted r : Native.AdmittedExtent) = absAdmitted x) := by
  obtain ⟨r, h, hr⟩ := admitted_extent_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem verified_shape_clone_anchored (x : profile.VerifiedShape) :
    ∃ r, profile.VerifiedShape.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      Shape.value (absShape r) = Shape.value (absShape x)) := by
  obtain ⟨r, h, hr⟩ := verified_shape_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem access_branch_eq_anchored (x y : profile.AccessBranch) :
    ∃ b, profile.AccessBranch.Insts.CoreCmpPartialEqAccessBranch.eq x y = ok b ∧
      (b = true ↔ (absBranch x : Branch) = absBranch y) := by
  obtain ⟨b, h, hb⟩ := access_branch_eq_refines x y
  refine ⟨b, h, hb.trans ?_⟩
  cases x <;> cases y <;> simp [absBranch]

theorem admitted_extent_eq_anchored (x y : profile.AdmittedExtent) :
    ∃ b, profile.AdmittedExtent.Insts.CoreCmpPartialEqAdmittedExtent.eq x y = ok b ∧
      (b = true ↔ (absAdmitted x : Native.AdmittedExtent) = absAdmitted y) := by
  obtain ⟨b, h, hb⟩ := admitted_extent_eq_refines x y
  refine ⟨b, h, hb.trans ?_⟩
  cases x <;> cases y <;> simp [absAdmitted]

/-! ## `lease` -/

theorem lease_owner_clone_anchored (x : lease.ReturnStatus) :
    ∃ r, lease.ReturnStatus.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absOwner r : Rpc.Owner) = absOwner x) := by
  obtain ⟨r, h, hr⟩ := lease_owner_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem return_timing_clone_anchored (x : lease.ReturnTiming) :
    ∃ r, lease.ReturnTiming.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ o : Rpc.Owner, Rpc.returnOwner o (immediateB r) = Rpc.returnOwner o (immediateB x)) := by
  obtain ⟨r, h, hr⟩ := return_timing_clone_refines x
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

theorem deadline_bound_clone_anchored (x : lease.DeadlineBound) :
    ∃ r, lease.DeadlineBound.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ c : Clock, timely (absBound (c := c) r) = timely (absBound (c := c) x)) := by
  obtain ⟨r, h, hr⟩ := deadline_bound_clone_refines x
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

theorem lease_wait_clone_anchored (x : lease.WaitPolicy) :
    ∃ r, lease.WaitPolicy.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ Wait.live (absWait r) = Wait.live (absWait x)) := by
  obtain ⟨r, h, hr⟩ := lease_wait_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem lease_signal_clone_anchored (x : lease.WaitSignal) :
    ∃ r, lease.WaitSignal.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ (absSignal r : Signal) = absSignal x) := by
  obtain ⟨r, h, hr⟩ := lease_signal_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem lease_progress_clone_anchored (x : lease.WaitProgress) :
    ∃ r, lease.WaitProgress.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      Progress.isFailed (absProgress r) = Progress.isFailed (absProgress x)) := by
  obtain ⟨r, h, hr⟩ := lease_progress_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem lease_key_clone_anchored (x : lease.StorageKey) :
    ∃ r, lease.StorageKey.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ (absKey r : Key) = absKey x) := by
  obtain ⟨r, h, hr⟩ := lease_key_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem transmit_path_clone_anchored (x : lease.TransmitPath) :
    ∃ r, lease.TransmitPath.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absTransport r : Transport) = absTransport x) := by
  obtain ⟨r, h, hr⟩ := transmit_path_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

theorem transmit_error_clone_anchored (x : lease.TransmitError) :
    ∃ r, lease.TransmitError.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ t : Option Tx, TxResult (.Err r) t ↔ TxResult (.Err x) t) := by
  obtain ⟨r, h, hr⟩ := transmit_error_clone_refines x
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

theorem transmit_state_clone_anchored (x : lease.TransmitState) :
    ∃ r, lease.TransmitState.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧ ∀ t : Tx, TxRel r t ↔ TxRel x t) := by
  obtain ⟨r, h, hr⟩ := transmit_state_clone_refines x
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

theorem lease_owner_eq_anchored (x y : lease.ReturnStatus) :
    ∃ b, lease.ReturnStatus.Insts.CoreCmpPartialEqReturnStatus.eq x y = ok b ∧
      (b = true ↔ (absOwner x : Rpc.Owner) = absOwner y) := by
  obtain ⟨b, h, hb⟩ := lease_owner_eq_refines x y
  refine ⟨b, h, hb.trans ?_⟩
  cases x <;> cases y <;> simp [absOwner]

theorem lease_progress_eq_anchored (x y : lease.WaitProgress) :
    ∃ b, lease.WaitProgress.Insts.CoreCmpPartialEqWaitProgress.eq x y = ok b ∧
      (b = true ↔ (absProgress x : Progress) = absProgress y) := by
  obtain ⟨b, h, hb⟩ := lease_progress_eq_refines x y
  refine ⟨b, h, hb.trans ?_⟩
  cases x <;> cases y <;> simp [absProgress]

theorem lease_key_eq_anchored (x y : lease.StorageKey) :
    ∃ b, lease.StorageKey.Insts.CoreCmpPartialEqStorageKey.eq x y = ok b ∧
      (b = true ↔ (absKey x : Key) = absKey y) := by
  obtain ⟨b, h, hb⟩ := lease_key_eq_refines x y
  refine ⟨b, h, hb.trans ?_⟩
  obtain ⟨a1, a2, a3⟩ := x
  obtain ⟨b1, b2, b3⟩ := y
  simp only [absKey, Key.mk.injEq, lease.StorageKey.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨UScalar.eq_of_val_eq h1, UScalar.eq_of_val_eq h2, UScalar.eq_of_val_eq h3⟩

theorem sender_membership_clone_anchored (x : arrival.SenderMembership) :
    ∃ r, arrival.SenderMembership.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (p : Plan) (s : RawSource), declaredB r = member p s ↔ declaredB x = member p s) := by
  obtain ⟨r, h, hr⟩ := sender_membership_clone_refines x
  exact ⟨r, h, hr, fun _ _ => by rw [hr]⟩

theorem call_tie_check_clone_anchored (x : arrival.CallTieCheck) :
    ∃ r, arrival.CallTieCheck.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (c : Rpc.Client) (t : Rpc.Tenure),
        matchedB r = (Rpc.correlate c t).isSome ↔ matchedB x = (Rpc.correlate c t).isSome) := by
  obtain ⟨r, h, hr⟩ := call_tie_check_clone_refines x
  exact ⟨r, h, hr, fun _ _ => by rw [hr]⟩

theorem borrow_error_clone_anchored (x : lease.BorrowError) :
    ∃ r, lease.BorrowError.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      (absBorrowError r : Option Refusal) = absBorrowError x) := by
  obtain ⟨r, h, hr⟩ := borrow_error_clone_refines x
  exact ⟨r, h, hr, by rw [hr]⟩

end UpWireNativeCore.Headline
