-- SPDX-License-Identifier: Apache-2.0
import UpWireNative.Funs

/-!
# Derived `Clone` identity proofs — `UpWireNativeCore.Clone`

Proves every extracted `CoreCloneClone.clone` definition in `UpWireNative.Funs` (`44/44` `Copy`
types across `up_wire_e2e`, `arrival`, `copy_plan`, `layout`, `lease`, `profile`, and `view`)
returns `ok x` without panicking or mutating its input.
-/

open Aeneas Aeneas.Std Result

namespace UpWireNativeCore.Clone

/-! ## `up_wire_e2e` -/

theorem data_id_clone (x : up_wire_e2e.data_id.DataId) :
    up_wire_e2e.data_id.DataId.Insts.CoreCloneClone.clone x = ok x := rfl

theorem covered_span_clone (x : up_wire_e2e.profile1.CoveredSpan) :
    up_wire_e2e.profile1.CoveredSpan.Insts.CoreCloneClone.clone x = ok x := rfl

/-! ## `arrival` -/

theorem call_state_clone (x : arrival.CallState) :
    arrival.CallState.Insts.CoreCloneClone.clone x = ok x := rfl

theorem call_tenure_clone (x : arrival.CallTenure) :
    arrival.CallTenure.Insts.CoreCloneClone.clone x = ok x := rfl

/-! ## `copy_plan` -/

theorem storage_reservation_clone (x : copy_plan.StorageReservation) :
    copy_plan.StorageReservation.Insts.CoreCloneClone.clone x = ok x := rfl

theorem copy_mechanism_clone (x : copy_plan.CopyMechanism) :
    copy_plan.CopyMechanism.Insts.CoreCloneClone.clone x = ok x := rfl

theorem copy_service_clone (x : copy_plan.CopyService) :
    copy_plan.CopyService.Insts.CoreCloneClone.clone x = ok x := rfl

theorem copy_preparation_clone (x : copy_plan.CopyPreparation) :
    copy_plan.CopyPreparation.Insts.CoreCloneClone.clone x = ok x := rfl

theorem copy_plan_clone (x : copy_plan.CopyPlan) :
    copy_plan.CopyPlan.Insts.CoreCloneClone.clone x = ok x := rfl

/-! ## `layout` -/

theorem extent_ceiling_clone (x : layout.ExtentCeiling) :
    layout.ExtentCeiling.Insts.CoreCloneClone.clone x = ok x := rfl

theorem scalar_kind_clone (x : layout.ScalarKind) :
    layout.ScalarKind.Insts.CoreCloneClone.clone x = ok x := rfl

theorem field_span_clone (x : layout.FieldSpan) :
    layout.FieldSpan.Insts.CoreCloneClone.clone x = ok x := rfl

theorem native_wire_error_clone (x : layout.NativeWireError) :
    layout.NativeWireError.Insts.CoreCloneClone.clone x = ok x := rfl

theorem native_layout_clone (x : layout.NativeLayout) :
    layout.NativeLayout.Insts.CoreCloneClone.clone x = ok x := rfl

theorem layout_extent_clone (x : layout.LayoutExtent) :
    layout.LayoutExtent.Insts.CoreCloneClone.clone x = ok x := rfl

theorem layout_agreement_clone (x : layout.LayoutAgreement) :
    layout.LayoutAgreement.Insts.CoreCloneClone.clone x = ok x := rfl

theorem declaration_check_clone (x : layout.DeclarationCheck) :
    layout.DeclarationCheck.Insts.CoreCloneClone.clone x = ok x := rfl

theorem registry_state_clone (x : layout.RegistryState) :
    layout.RegistryState.Insts.CoreCloneClone.clone x = ok x := rfl

theorem layout_evidence_clone (x : layout.LayoutEvidence) :
    layout.LayoutEvidence.Insts.CoreCloneClone.clone x = ok x := rfl

theorem encoding_evidence_clone (x : layout.EncodingEvidence) :
    layout.EncodingEvidence.Insts.CoreCloneClone.clone x = ok x := rfl

theorem access_evidence_clone (x : layout.AccessEvidence) :
    layout.AccessEvidence.Insts.CoreCloneClone.clone x = ok x := rfl

theorem writer_requirement_clone (x : layout.WriterRequirement) :
    layout.WriterRequirement.Insts.CoreCloneClone.clone x = ok x := rfl

/-! ## `lease` -/

theorem return_status_clone (x : lease.ReturnStatus) :
    lease.ReturnStatus.Insts.CoreCloneClone.clone x = ok x := rfl

theorem return_timing_clone (x : lease.ReturnTiming) :
    lease.ReturnTiming.Insts.CoreCloneClone.clone x = ok x := rfl

theorem deadline_bound_clone (x : lease.DeadlineBound) :
    lease.DeadlineBound.Insts.CoreCloneClone.clone x = ok x := rfl

theorem wait_policy_clone (x : lease.WaitPolicy) :
    lease.WaitPolicy.Insts.CoreCloneClone.clone x = ok x := rfl

theorem wait_signal_clone (x : lease.WaitSignal) :
    lease.WaitSignal.Insts.CoreCloneClone.clone x = ok x := rfl

theorem wait_progress_clone (x : lease.WaitProgress) :
    lease.WaitProgress.Insts.CoreCloneClone.clone x = ok x := rfl

theorem storage_key_clone (x : lease.StorageKey) :
    lease.StorageKey.Insts.CoreCloneClone.clone x = ok x := rfl

theorem borrow_error_clone (x : lease.BorrowError) :
    lease.BorrowError.Insts.CoreCloneClone.clone x = ok x := rfl

theorem transmit_path_clone (x : lease.TransmitPath) :
    lease.TransmitPath.Insts.CoreCloneClone.clone x = ok x := rfl

theorem transmit_error_clone (x : lease.TransmitError) :
    lease.TransmitError.Insts.CoreCloneClone.clone x = ok x := rfl

theorem transmit_state_clone (x : lease.TransmitState) :
    lease.TransmitState.Insts.CoreCloneClone.clone x = ok x := rfl

/-! ## `profile` -/

theorem native_profile_clone (x : profile.NativeProfile) :
    profile.NativeProfile.Insts.CoreCloneClone.clone x = ok x := rfl

theorem access_branch_clone (x : profile.AccessBranch) :
    profile.AccessBranch.Insts.CoreCloneClone.clone x = ok x := rfl

theorem admitted_extent_clone (x : profile.AdmittedExtent) :
    profile.AdmittedExtent.Insts.CoreCloneClone.clone x = ok x := rfl

theorem verified_shape_clone (x : profile.VerifiedShape) :
    profile.VerifiedShape.Insts.CoreCloneClone.clone x = ok x := rfl

/-! ## `view` -/

theorem sharing_mode_clone (x : view.SharingMode) :
    view.SharingMode.Insts.CoreCloneClone.clone x = ok x := rfl

theorem peer_compatibility_clone (x : view.PeerCompatibility) :
    view.PeerCompatibility.Insts.CoreCloneClone.clone x = ok x := rfl

theorem writer_exclusion_clone (x : view.WriterExclusion) :
    view.WriterExclusion.Insts.CoreCloneClone.clone x = ok x := rfl

theorem payload_presence_clone (x : view.PayloadPresence) :
    view.PayloadPresence.Insts.CoreCloneClone.clone x = ok x := rfl

theorem writer_evidence_clone (x : view.WriterEvidence) :
    view.WriterEvidence.Insts.CoreCloneClone.clone x = ok x := rfl

theorem direct_access_check_clone (x : view.DirectAccessCheck) :
    view.DirectAccessCheck.Insts.CoreCloneClone.clone x = ok x := rfl

theorem access_path_clone (x : view.AccessPath) :
    view.AccessPath.Insts.CoreCloneClone.clone x = ok x := rfl

end UpWireNativeCore.Clone
