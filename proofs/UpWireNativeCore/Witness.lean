-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Clone
import UpWireNativeCore.Headline

/-!
# Non-Vacuity Witnesses — `UpWireNativeCore.Witness`

Applies every headline refinement theorem in `UpWireNativeCore.Headline` (including all fixed
P0/P1 safety-boundary theorems, derived `PartialEq::eq`, protected setup, protected borrowing,
and `UPProtocol.Spec.Profile.Wires.Native` bridges) and all `43/43` derived `Clone` proofs in
`UpWireNativeCore.Clone` to concrete extracted Rust values and live `up-spec-lean4` `v0.12.1`
spec fixtures, proving every relational premise (`LayoutOf`, `WireOf`, `FrameOf`, `WriterOf`,
`SetupOf`, `RangeSafe`, `LeaseOf`, `TxRel`) so no obligation is vacuous.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native
open UpWireNativeCore UpWireNativeCore.Clone UpWireNativeCore.Headline

namespace UpWireNativeCore.Witness

/-! ## Spec fixtures -/

/-- An 8-byte, 8-aligned `u8[8]` value. -/
def ident0 : Identity := ⟨"T", 8, 8, .scalar .u8 8 8, "abi", true⟩

/-- A plain route (identifier `0xF001`) on a reserved race-free private copy at 64. -/
def agr0 : Agreement :=
  { route := "r", expected := ident0, built := ident0, encoding := 61441, release := none,
    peerGeneration := 0, deployment := ⟨none, []⟩, path := .copy 64 64 true true, copyService := none }

/-- The agreed writer, generation 0, no deployment hash. -/
def writer0 : Writer := { identity := ident0, generation := 0, hash := none }

/-- An 8-byte present arrival at 256 with exclusive writer evidence. -/
def frm0 : Frame :=
  { packet := { bytes := List.replicate 8 0, sender := ⟨"", 0, 0, 0, 0⟩, status := none,
                encoding := 61441, present := true },
    base := 256, capacity := 64, writer := some writer0, generation := 0, initialized := 8,
    exclusive := true, records := .owned }

theorem setup_agr0 : setup agr0 0 = none := by decide

theorem loan0_some : (borrow .plain agr0 frm0 .idle).loan.isSome = true := by decide

/-- The live lease the spec issues for `frm0`. -/
def lease0 : Lease := ((borrow .plain agr0 frm0 .idle).loan.get loan0_some).2

/-! ## Rust fixtures -/

def layout0 : layout.NativeLayout := { size_bytes := 8#u32, alignment_bytes := 8#u32 }
def prep0 : copy_plan.CopyPreparation :=
  { destination := 64#u64, capacity := 64#u64, reservation := .Reserved, mechanism := .RaceFree }
def path0 : view.AccessPath := .PrivateCopy prep0
def peer0 : view.PeerCompatibility :=
  { writer_level := some 2#u32, reader_level := 2#u32, sharing := .OneWay, service_level := 2#u32 }
def ev0 : view.WriterEvidence := { fingerprint := 7#u64, generation := 0#u64, selector := none }
def ceil0 : layout.ExtentCeiling := layout.ExtentCeiling.impl.V1
def writerReq0 : layout.WriterRequirement := { fingerprint := 7#u64, generation := 0#u64, selector := none }
def wire0 : layout.NativeWire :=
  { agreed_layout := layout0, route_profile := .Plain, extent_ceiling := ceil0, encoding_raw := 61441#u16,
    access_path := path0, service := none, writer := writerReq0 }
def rf0 : view.ArrivalFrame :=
  { base := 256#u64, capacity := 64#u64, initialized := 8#u64, generation := 0#u64, payload_len := 8#u64,
    presence := .Present, exclusion := .Exclusive, encoding_id := 61441#u16, writer := some ev0 }
def layoutEv0 : layout.LayoutEvidence :=
  { value := layout0, agreement := .Matching, declaration := .Flattened, release := .Missing }
def encodingEv0 : layout.EncodingEvidence := { encoding_id := 61441#u16, registry := .Unselected }
def accessEv0 : layout.AccessEvidence := { path := path0, copy_service := none }
def setup0 : layout.WireSetup :=
  { route := .Plain, ceiling := ceil0, value_layout := layoutEv0, encoding := encodingEv0,
    access := accessEv0, writer := writerReq0 }
def key0 : lease.StorageKey := { source_base := 256#u64, storage_generation := 0#u64, backing_address := 64#u64 }
def nlease0 : lease.NativeLease :=
  { lease_key := key0, holder := .Held, agreed_layout := layout0, header_bytes := 0#u32 }
def bound0 : lease.DeadlineBound := { limit := 10#u64, observed := some 3#u64 }
def wait0 : lease.WaitPolicy := .Bounded bound0 (some bound0)
def payload8 : Slice U8 := Slice.from (List.replicate 8 0#u8) (by scalar_tac)
def header48 : Slice U8 := Slice.from (List.replicate 48 0#u8) (by scalar_tac)
def emptySlice : Slice U8 := Slice.from ([] : List U8) (by scalar_tac)
def spans0 : Slice layout.FieldSpan := Slice.from [{ offset := 0#u32, size := 8#u32 }] (by scalar_tac)
def stage0 : lease.StagingBuffer := { header_image := Array.make 48#usize (List.replicate 48 0#u8) (by simp) }
def plan0 : copy_plan.CopyPlan := { staged := none, witnessed_len := none }
def report0 : Report := { outcome := .error .storage }
def extent0 : layout.LayoutExtent := { offset_bytes := 0#u64, outer_bytes := 8#u64 }

def pending0 : arrival.PendingArrival := { wire := wire0, frame := rf0, extent := .Value, screened := true }
def arrival0 : arrival.AdmittedArrival :=
  { image := payload8, branch := .Value, lease_key := key0, agreed_layout := layout0,
    route_profile := .Plain, screened := true }
def screenCheck0 : arrival.ScreenCheck :=
  { call_tie := .Matched, sender := .Declared, wait := .Idle, call_deadline := 0#u64,
    response_created := none, response_ttl := none }
def screened0 : arrival.ScreenedArrival := { wire := wire0, frame := rf0 }

/-! ## Premises -/

theorem layoutOf0 : LayoutOf layout0 agr0 := ⟨rfl, rfl⟩
theorem wireOf0 : WireOf wire0 .plain agr0 := ⟨rfl, layoutOf0, rfl, rfl, rfl, rfl, rfl⟩
theorem frameOf0 : FrameOf rf0 frm0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem writerOf0 : WriterOf wire0.writer.fingerprint agr0 rf0.writer frm0.writer :=
  ⟨⟨fun _ => rfl, fun _ => rfl⟩, rfl, rfl⟩
theorem writerOfEv0 : WriterOf wire0.writer.fingerprint agr0 (some ev0) (some writer0) :=
  ⟨⟨fun _ => rfl, fun _ => rfl⟩, rfl, rfl⟩
theorem rangeSafe0 : RangeSafe agr0 frm0 := by
  refine ⟨?_, ?_⟩ <;> simp [agr0, frm0, u64_max_eq]
theorem innerAddr0 : judgedAddress agr0 frm0 + offset agr0 (header .plain) ≤ U64.max := by
  simp [judgedAddress, agr0, offset, header, ident0, u64_max_eq]
theorem setupOf0 : SetupOf .v1 setup0 .plain agr0 := by
  refine ⟨ceiling_v1.symm, rfl, layoutOf0, ⟨fun _ => rfl, fun _ => rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, rfl,
    ?_, by decide, rfl, rfl, rfl⟩
  simp [setup0, accessEv0, path0, prep0, u64_max_eq]
theorem arrivalOf0 : ArrivalOf arrival0 .plain agr0 frm0 := ⟨rfl, layoutOf0, rfl, rfl⟩
theorem preflight0_ok : Native.preflight .plain agr0 frm0 = .ok .value := by decide
theorem screenedSpec0 : ScreenedSpec .plain agr0 frm0 .idle none none := ⟨.inl rfl, rfl⟩
theorem screenCheckOf0 : ScreenCheckOf screenCheck0 .plain frm0 .idle none none := ⟨rfl, trivial⟩

/-- The wire that the crate builds from `setup0`, chosen from its proved setup result. -/
theorem setup0_ok : ∃ w, layout.NativeWire.impl.setup setup0 = ok (.Ok w) := by
  obtain ⟨r, hr, h, _⟩ := native_wire_setup_refines .v1 setup0 .plain agr0 setupOf0
  cases r with
  | Ok w => exact ⟨w, hr⟩
  | Err e =>
    obtain ⟨issue, hsome, _⟩ := h
    exact absurd (setup_agr0.symm.trans hsome) (by intro hc; cases hc)

/-- The pending arrival that the crate builds for `rf0`. -/
theorem precopy0_ok : ∃ pa, layout.NativeWire.impl.precopy wire0 rf0 = ok (.Ok pa) := by
  obtain ⟨r, hr, _, h⟩ :=
    native_wire_precopy_refines wire0 rf0 .plain agr0 frm0 wireOf0 frameOf0 writerOf0 rangeSafe0
  have h := h setup_agr0
  have hp : Native.precopy .plain agr0 frm0 = .ok .value := by rfl
  rw [hp] at h
  cases r with
  | Ok pa => exact ⟨pa, hr⟩
  | Err e => exact absurd h (by simp [ExRel])

theorem leaseOf0 : LeaseOf nlease0 lease0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The extent `layout0` computes at `H = 0`, chosen from its proved `native_layout_extent_refines`
result (offset 0, outer length 8). -/
noncomputable def extentOf0 : layout.LayoutExtent :=
  Classical.choose (native_layout_extent_refines layout0 0#u32 agr0 layoutOf0)
theorem extent0_ok : layout.NativeLayout.impl.extent layout0 0#u32 = ok extentOf0 :=
  (Classical.choose_spec (native_layout_extent_refines layout0 0#u32 agr0 layoutOf0)).1
theorem part0 : (layoutPartition agr0 (header .plain)).isSome := by
  have hfl : flatten [] 0 8 (.scalar .u8 8 8) = some [⟨[], .u8, ⟨0, 8⟩⟩] := by decide
  simp (disch := decide) only [layoutPartition, header, agr0, ident0, hfl, readable, positions,
    List.mergeSort_eq_self, List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.bind_eq_bind,
    Option.bind, offset, extent]
  decide

/-! ## Core headline witnesses -/

theorem access_branch_eq_w : type_of% (access_branch_eq_refines .Value .HeaderOnly) :=
  access_branch_eq_refines .Value .HeaderOnly
theorem access_path_is_eligible_w :
    type_of% (access_path_is_eligible_refines path0 layout0 0#u32 none agr0 layoutOf0 rfl rfl) :=
  access_path_is_eligible_refines path0 layout0 0#u32 none agr0 layoutOf0 rfl rfl
theorem access_path_judged_address_w :
    type_of% (access_path_judged_address_refines path0 rf0 agr0 frm0 rfl frameOf0) :=
  access_path_judged_address_refines path0 rf0 agr0 frm0 rfl frameOf0
theorem access_path_permits_w :
    type_of% (access_path_permits_refines path0 layout0 rf0 none agr0 frm0 layoutOf0 rfl frameOf0) :=
  access_path_permits_refines path0 layout0 rf0 none agr0 frm0 layoutOf0 rfl frameOf0
theorem admitted_extent_branch_w : type_of% (admitted_extent_branch_refines .EqualExtent header48) :=
  admitted_extent_branch_refines .EqualExtent header48
theorem admitted_extent_branch_truncated_w :
    profile.AdmittedExtent.impl.branch .EqualExtent emptySlice = ok (.Err .Length) := by
  obtain ⟨r, hr, h⟩ := admitted_extent_branch_refines .EqualExtent emptySlice
  cases r with
  | Err e =>
    obtain ⟨_, rfl⟩ := h
    exact hr
  | Ok br =>
    have h48 : 48 ≤ (oct emptySlice).length := h.1
    simp [emptySlice, oct] at h48
theorem admitted_extent_eq_w : type_of% (admitted_extent_eq_refines .Value .EqualExtent) :=
  admitted_extent_eq_refines .Value .EqualExtent
theorem arrival_frame_storage_ok_w : type_of% (arrival_frame_storage_ok_refines rf0 agr0 frm0 frameOf0) :=
  arrival_frame_storage_ok_refines rf0 agr0 frm0 frameOf0
theorem copy_plan_copied_payload_bytes_w :
    type_of% (copy_plan_copied_payload_bytes_refines plan0 (m := .plain) (a := agr0) (f := frm0) report0 none rfl rfl) :=
  copy_plan_copied_payload_bytes_refines plan0 (m := .plain) (a := agr0) (f := frm0) report0 none rfl rfl
theorem copy_plan_record_w : type_of% (copy_plan_record_refines (some .Value) (some 8#u64)) :=
  copy_plan_record_refines (some .Value) (some 8#u64)
theorem copy_plan_staged_header_bytes_w :
    type_of% (copy_plan_staged_header_bytes_refines plan0 (m := .plain) (a := agr0) (f := frm0) report0 none rfl rfl) :=
  copy_plan_staged_header_bytes_refines plan0 (m := .plain) (a := agr0) (f := frm0) report0 none rfl rfl
theorem copy_preparation_is_eligible_w :
    type_of% (copy_preparation_is_eligible_refines prep0 layout0 0#u32 none agr0 layoutOf0 rfl rfl) :=
  copy_preparation_is_eligible_refines prep0 layout0 0#u32 none agr0 layoutOf0 rfl rfl
theorem copy_preparation_permits_w :
    type_of% (copy_preparation_permits_refines prep0 layout0 rf0 none agr0 frm0 layoutOf0 rfl frameOf0) :=
  copy_preparation_permits_refines prep0 layout0 rf0 none agr0 frm0 layoutOf0 rfl frameOf0
theorem deadline_bound_is_timely_w : type_of% (deadline_bound_is_timely_refines (c := .monotonic) bound0) :=
  deadline_bound_is_timely_refines (c := .monotonic) bound0
theorem direct_view_check_permits_w :
    type_of% (direct_view_check_permits_refines { peer := peer0, exclusion := .Exclusive } agr0 frm0 rfl) :=
  direct_view_check_permits_refines { peer := peer0, exclusion := .Exclusive } agr0 frm0 rfl
theorem layout_extent_eq_w : type_of% (layout_extent_eq_refines extent0 extent0) :=
  layout_extent_eq_refines extent0 extent0
theorem layout_extent_exceeds_ceiling_w :
    type_of% (layout_extent_exceeds_ceiling_refines layout0 0#u32 agr0 layoutOf0 extentOf0 extent0_ok ceil0) :=
  layout_extent_exceeds_ceiling_refines layout0 0#u32 agr0 layoutOf0 extentOf0 extent0_ok ceil0
theorem layout_extent_outer_len_w :
    type_of% (layout_extent_outer_len_refines layout0 0#u32 agr0 layoutOf0 extentOf0 extent0_ok) :=
  layout_extent_outer_len_refines layout0 0#u32 agr0 layoutOf0 extentOf0 extent0_ok
theorem layout_extent_value_offset_w :
    type_of% (layout_extent_value_offset_refines layout0 0#u32 agr0 layoutOf0 extentOf0 extent0_ok) :=
  layout_extent_value_offset_refines layout0 0#u32 agr0 layoutOf0 extentOf0 extent0_ok
theorem lease_key_backing_w : type_of% (lease_key_backing_refines key0) :=
  lease_key_backing_refines key0
theorem lease_key_base_w : type_of% (lease_key_base_refines key0) :=
  lease_key_base_refines key0
theorem lease_key_eq_w : type_of% (lease_key_eq_refines key0 key0) :=
  lease_key_eq_refines key0 key0
theorem lease_key_for_frame_w : type_of% (lease_key_for_frame_refines rf0 path0 frm0 frameOf0) :=
  lease_key_for_frame_refines rf0 path0 frm0 frameOf0
theorem lease_key_generation_w : type_of% (lease_key_generation_refines key0) :=
  lease_key_generation_refines key0
theorem lease_owner_eq_w : type_of% (lease_owner_eq_refines .Held .Deferred) :=
  lease_owner_eq_refines .Held .Deferred
theorem lease_owner_release_w : type_of% (lease_owner_release_refines .Held .Later) :=
  lease_owner_release_refines .Held .Later
theorem lease_progress_eq_w : type_of% (lease_progress_eq_refines .Pending .Success) :=
  lease_progress_eq_refines .Pending .Success
theorem lease_progress_is_failed_w : type_of% (lease_progress_is_failed_refines .Failed) :=
  lease_progress_is_failed_refines .Failed
theorem lease_progress_settle_nested_w :
    type_of% (lease_progress_settle_nested_refines .Pending wait0 .Success) :=
  lease_progress_settle_nested_refines .Pending wait0 .Success
theorem lease_progress_settle_w : type_of% (lease_progress_settle_refines .Pending wait0 .Accepted) :=
  lease_progress_settle_refines .Pending wait0 .Accepted
theorem lease_wait_advance_w : type_of% (lease_wait_advance_refines wait0 .Accepted) :=
  lease_wait_advance_refines wait0 .Accepted
theorem lease_wait_is_live_w : type_of% (lease_wait_is_live_refines wait0) :=
  lease_wait_is_live_refines wait0
theorem lease_wait_wall_reading_w : type_of% (lease_wait_wall_reading_refines wait0) :=
  lease_wait_wall_reading_refines wait0
theorem native_layout_alignment_w : type_of% (native_layout_alignment_refines layout0 agr0 layoutOf0) :=
  native_layout_alignment_refines layout0 agr0 layoutOf0
theorem native_layout_eq_w : type_of% (native_layout_eq_refines layout0 layout0) :=
  native_layout_eq_refines layout0 layout0
theorem native_layout_extent_w : type_of% (native_layout_extent_refines layout0 0#u32 agr0 layoutOf0) :=
  native_layout_extent_refines layout0 0#u32 agr0 layoutOf0
theorem native_layout_new_w : type_of% (native_layout_new_refines 8#u32 8#u32) :=
  native_layout_new_refines 8#u32 8#u32
theorem native_layout_new_non_pow2_w :
    layout.NativeLayout.impl.new 12#u32 3#u32 = ok (.Err .Layout) := by
  obtain ⟨r, hr, h⟩ := native_layout_new_refines 12#u32 3#u32
  cases r with
  | Ok l =>
    have hpow : (3 &&& (3 - 1)) = 0 := h.2.1
    exact absurd hpow (by decide)
  | Err e =>
    cases e <;> simp [absCause] at h
    exact hr
theorem native_layout_size_w : type_of% (native_layout_size_refines layout0 agr0 layoutOf0) :=
  native_layout_size_refines layout0 agr0 layoutOf0
theorem native_layout_spans_ordered_w :
    type_of% (native_layout_spans_ordered_refines layout0 spans0 agr0 layoutOf0) :=
  native_layout_spans_ordered_refines layout0 spans0 agr0 layoutOf0
theorem native_layout_value_offset_w :
    type_of% (native_layout_value_offset_refines layout0 0#u32 agr0 layoutOf0) :=
  native_layout_value_offset_refines layout0 0#u32 agr0 layoutOf0
theorem native_lease_header_len_w : type_of% (native_lease_header_len_refines nlease0 lease0 leaseOf0) :=
  native_lease_header_len_refines nlease0 lease0 leaseOf0
theorem native_lease_issue_plain_w :
    type_of% (native_lease_issue_plain_refines arrival0 agr0 frm0 .idle none none
      arrivalOf0 rfl preflight0_ok rfl screenedSpec0) :=
  native_lease_issue_plain_refines arrival0 agr0 frm0 .idle none none
    arrivalOf0 rfl preflight0_ok rfl screenedSpec0
theorem native_borrow_plain_w :
    type_of% (native_borrow_pipeline_refines wire0 rf0 screenCheck0 payload8 .plain agr0 frm0
      .idle none none wireOf0 setup_agr0 frameOf0 writerOf0 rangeSafe0 rfl screenCheckOf0) :=
  native_borrow_pipeline_refines wire0 rf0 screenCheck0 payload8 .plain agr0 frm0
    .idle none none wireOf0 setup_agr0 frameOf0 writerOf0 rangeSafe0 rfl screenCheckOf0
theorem native_lease_key_w : type_of% (native_lease_key_refines nlease0 lease0 leaseOf0) :=
  native_lease_key_refines nlease0 lease0 leaseOf0
theorem native_lease_layout_w : type_of% (native_lease_layout_refines nlease0 lease0 leaseOf0) :=
  native_lease_layout_refines nlease0 lease0 leaseOf0
theorem native_lease_owner_w : type_of% (native_lease_owner_refines nlease0 lease0 leaseOf0) :=
  native_lease_owner_refines nlease0 lease0 leaseOf0
theorem native_lease_release_w :
    type_of% (native_lease_release_refines nlease0 .Immediate lease0 leaseOf0) :=
  native_lease_release_refines nlease0 .Immediate lease0 leaseOf0
theorem native_profile_admitted_extent_w :
    type_of% (native_profile_admitted_extent_refines .Plain layout0 8#u64 .plain agr0 rfl layoutOf0) :=
  native_profile_admitted_extent_refines .Plain layout0 8#u64 .plain agr0 rfl layoutOf0
theorem native_profile_event_ok_w : type_of% (native_profile_event_ok_refines .Plain wait0 .plain rfl) :=
  native_profile_event_ok_refines .Plain wait0 .plain rfl
theorem native_profile_header_len_w : type_of% (native_profile_header_len_refines .Plain .plain rfl) :=
  native_profile_header_len_refines .Plain .plain rfl
theorem native_profile_is_supported_header_w :
    type_of% (native_profile_is_supported_header_refines 48#u64) :=
  native_profile_is_supported_header_refines 48#u64
theorem native_profile_select_w :
    type_of% (native_profile_select_refines .Plain layout0 payload8 .plain agr0 rfl layoutOf0) :=
  native_profile_select_refines .Plain layout0 payload8 .plain agr0 rfl layoutOf0
theorem native_profile_select_response_w :
    type_of% (native_profile_select_response_refines 48#u64 header48) :=
  native_profile_select_response_refines 48#u64 header48
theorem native_profile_write_branch_w :
    type_of% (native_profile_write_branch_refines .Plain payload8 .plain rfl) :=
  native_profile_write_branch_refines .Plain payload8 .plain rfl
theorem native_profile_write_extent_w :
    type_of% (native_profile_write_extent_refines .Plain layout0 .Value .plain agr0 rfl layoutOf0) :=
  native_profile_write_extent_refines .Plain layout0 .Value .plain agr0 rfl layoutOf0
theorem native_wire_access_w : type_of% (native_wire_access_refines wire0 .plain agr0 wireOf0) :=
  native_wire_access_refines wire0 .plain agr0 wireOf0
theorem native_wire_encoding_id_w : type_of% (native_wire_encoding_id_refines wire0 .plain agr0 wireOf0) :=
  native_wire_encoding_id_refines wire0 .plain agr0 wireOf0
theorem native_wire_error_eq_w : type_of% (native_wire_error_eq_refines .Storage .Writer) :=
  native_wire_error_eq_refines .Storage .Writer
theorem native_wire_layout_w : type_of% (native_wire_layout_refines wire0 .plain agr0 wireOf0) :=
  native_wire_layout_refines wire0 .plain agr0 wireOf0
theorem native_wire_matches_writer_w :
    type_of% (native_wire_matches_writer_refines wire0 ev0 .plain agr0 writer0 wireOf0 writerOfEv0) :=
  native_wire_matches_writer_refines wire0 ev0 .plain agr0 writer0 wireOf0 writerOfEv0
theorem native_wire_precopy_w :
    type_of% (native_wire_precopy_refines wire0 rf0 .plain agr0 frm0 wireOf0 frameOf0 writerOf0 rangeSafe0) :=
  native_wire_precopy_refines wire0 rf0 .plain agr0 frm0 wireOf0 frameOf0 writerOf0 rangeSafe0
theorem native_wire_preflight_w :
    type_of% (native_wire_preflight_refines wire0 rf0 payload8 .plain agr0 frm0 wireOf0 frameOf0 writerOf0 rangeSafe0) :=
  native_wire_preflight_refines wire0 rf0 payload8 .plain agr0 frm0 wireOf0 frameOf0 writerOf0 rangeSafe0
theorem native_wire_profile_w : type_of% (native_wire_profile_refines wire0 .plain agr0 wireOf0) :=
  native_wire_profile_refines wire0 .plain agr0 wireOf0
theorem native_wire_setup_w : type_of% (native_wire_setup_refines .v1 setup0 .plain agr0 setupOf0) :=
  native_wire_setup_refines .v1 setup0 .plain agr0 setupOf0
theorem native_wire_value_identity_w :
    type_of% (native_wire_value_identity_refines wire0 rf0 .plain agr0 frm0 wireOf0 frameOf0 writerOf0) :=
  native_wire_value_identity_refines wire0 rf0 .plain agr0 frm0 wireOf0 frameOf0 writerOf0
theorem peer_compatibility_is_eligible_w : type_of% (peer_compatibility_is_eligible_refines peer0) :=
  peer_compatibility_is_eligible_refines peer0
theorem scalar_kind_width_w : type_of% (scalar_kind_width_refines .F64) :=
  scalar_kind_width_refines .F64
theorem staging_buffer_image_w : type_of% (staging_buffer_image_refines stage0) :=
  staging_buffer_image_refines stage0
theorem staging_buffer_select_branch_w : type_of% (staging_buffer_select_branch_refines stage0) :=
  staging_buffer_select_branch_refines stage0
theorem staging_buffer_stage_w : type_of% (staging_buffer_stage_refines header48) :=
  staging_buffer_stage_refines header48
theorem transmit_path_forwarding_ok_w :
    type_of% (transmit_path_forwarding_ok_refines (.Forwarding 64#u64 8#u64 .RaceFree) layout0 0#u32 agr0 layoutOf0) :=
  transmit_path_forwarding_ok_refines (.Forwarding 64#u64 8#u64 .RaceFree) layout0 0#u32 agr0 layoutOf0
theorem transmit_state_abandon_w : type_of% (transmit_state_abandon_refines .Pending .pending rfl) :=
  transmit_state_abandon_refines .Pending .pending rfl
theorem transmit_state_grant_w :
    type_of% (transmit_state_grant_refines .Pending wire0 .Owned .pending .plain agr0 rfl wireOf0) :=
  transmit_state_grant_refines .Pending wire0 .Owned .pending .plain agr0 rfl wireOf0
theorem transmit_state_write_once_w :
    type_of% (transmit_state_write_once_refines (.Granted .Owned 8#u64) wire0 payload8 (.granted .owned 8)
      .plain agr0 rfl wireOf0 (by decide) part0) :=
  transmit_state_write_once_refines (.Granted .Owned 8#u64) wire0 payload8 (.granted .owned 8)
    .plain agr0 rfl wireOf0 (by decide) part0
theorem transmit_state_transmit_w : type_of% (transmit_state_transmit_refines (.Sent 1#u8) (.sent 1) rfl) :=
  transmit_state_transmit_refines (.Sent 1#u8) (.sent 1) rfl
theorem verified_shape_exposes_value_w : type_of% (verified_shape_exposes_value_refines .TopicValue) :=
  verified_shape_exposes_value_refines .TopicValue
theorem pending_arrival_postcopy_w :
    type_of% (pending_arrival_postcopy_refines pending0 payload8 .plain agr0 frm0 wireOf0 frameOf0 writerOf0 innerAddr0) :=
  pending_arrival_postcopy_refines pending0 payload8 .plain agr0 frm0 wireOf0 frameOf0 writerOf0 innerAddr0
theorem pending_arrival_extent_w :
    type_of% (pending_arrival_extent_refines wire0 rf0 .plain agr0 frm0 wireOf0 frameOf0 writerOf0 rangeSafe0
      setup_agr0 (Classical.choose precopy0_ok) (Classical.choose_spec precopy0_ok)) :=
  pending_arrival_extent_refines wire0 rf0 .plain agr0 frm0 wireOf0 frameOf0 writerOf0 rangeSafe0
    setup_agr0 (Classical.choose precopy0_ok) (Classical.choose_spec precopy0_ok)
theorem native_wire_ceiling_w :
    type_of% (native_wire_ceiling_refines (Classical.choose setup0_ok) .v1 setup0 .plain agr0 setupOf0
      (Classical.choose_spec setup0_ok)) :=
  native_wire_ceiling_refines (Classical.choose setup0_ok) .v1 setup0 .plain agr0 setupOf0
    (Classical.choose_spec setup0_ok)
theorem admitted_arrival_image_w : type_of% (admitted_arrival_image_refines arrival0 .plain agr0 frm0 arrivalOf0) :=
  admitted_arrival_image_refines arrival0 .plain agr0 frm0 arrivalOf0
theorem admitted_arrival_branch_w :
    type_of% (admitted_arrival_branch_refines arrival0 payload8 .plain agr0 frm0 .value ⟨rfl, rfl, arrivalOf0⟩) :=
  admitted_arrival_branch_refines arrival0 payload8 .plain agr0 frm0 .value ⟨rfl, rfl, arrivalOf0⟩
theorem admitted_arrival_key_w : type_of% (admitted_arrival_key_refines arrival0 .plain agr0 frm0 arrivalOf0) :=
  admitted_arrival_key_refines arrival0 .plain agr0 frm0 arrivalOf0
theorem admitted_arrival_layout_w :
    type_of% (admitted_arrival_layout_refines arrival0 .plain agr0 frm0 arrivalOf0) :=
  admitted_arrival_layout_refines arrival0 .plain agr0 frm0 arrivalOf0
theorem admitted_arrival_header_len_w :
    type_of% (admitted_arrival_header_len_refines arrival0 .plain agr0 frm0 arrivalOf0) :=
  admitted_arrival_header_len_refines arrival0 .plain agr0 frm0 arrivalOf0
theorem extent_ceiling_new_w : type_of% (extent_ceiling_new_refines 65536#u32) :=
  extent_ceiling_new_refines 65536#u32
theorem extent_ceiling_try_from_u64_w : type_of% (extent_ceiling_try_from_u64_refines 4294967296#u64) :=
  extent_ceiling_try_from_u64_refines 4294967296#u64
theorem extent_ceiling_octets_w : type_of% (extent_ceiling_octets_refines ceil0) :=
  extent_ceiling_octets_refines ceil0
theorem native_wire_screen_w :
    type_of% (native_wire_screen_refines wire0 rf0 screenCheck0 .plain agr0 frm0 .idle none none
      wireOf0 frameOf0 screenCheckOf0) :=
  native_wire_screen_refines wire0 rf0 screenCheck0 .plain agr0 frm0 .idle none none
    wireOf0 frameOf0 screenCheckOf0
theorem screened_arrival_precopy_w :
    type_of% (screened_arrival_precopy_refines screened0 .plain agr0 frm0 wireOf0 frameOf0 writerOf0 rangeSafe0) :=
  screened_arrival_precopy_refines screened0 .plain agr0 frm0 wireOf0 frameOf0 writerOf0 rangeSafe0
theorem screened_arrival_preflight_w :
    type_of% (screened_arrival_preflight_refines screened0 payload8 .plain agr0 frm0 wireOf0 frameOf0 writerOf0 rangeSafe0) :=
  screened_arrival_preflight_refines screened0 payload8 .plain agr0 frm0 wireOf0 frameOf0 writerOf0 rangeSafe0
theorem pending_arrival_is_screened_w :
    type_of% (pending_arrival_is_screened_refines pending0 .plain agr0 frm0 (fun _ => .inl rfl)) :=
  pending_arrival_is_screened_refines pending0 .plain agr0 frm0 (fun _ => .inl rfl)
theorem admitted_arrival_profile_w :
    type_of% (admitted_arrival_profile_refines arrival0 .plain agr0 frm0 arrivalOf0) :=
  admitted_arrival_profile_refines arrival0 .plain agr0 frm0 arrivalOf0
theorem admitted_arrival_is_screened_w :
    type_of% (admitted_arrival_is_screened_refines arrival0 .plain agr0 frm0 (fun _ => .inl rfl)) :=
  admitted_arrival_is_screened_refines arrival0 .plain agr0 frm0 (fun _ => .inl rfl)

/-! ## `UPProtocol.Spec.Profile.Wires.Native` and overflow-refusal witnesses -/

def profileCtx64 : UPProtocol.Profile.Wires.Native.ProfileContext :=
  { record := { profile := UPProtocol.Profile.Wires.Native.profileName, identifier := 61441 },
    domain := .rustOnly,
    ports := { readerLevel := 2, writerLevel := some 2, serviceLevel := 2,
               direction := some .oneWay, demandsZeroCopy := false },
    addressLimit := 2 ^ 64,
    peerWriter := some writer0 }

def profileCtxU64Max : UPProtocol.Profile.Wires.Native.ProfileContext :=
  { profileCtx64 with addressLimit := U64.max }

theorem profile_legal_access_ok_w :
    UPProtocol.Profile.Wires.Native.legalAccessOK profileCtx64 agr0 frm0 = true := by
  have hst : view.ArrivalFrame.impl.storage_ok rf0 = ok true := by
    rw [storage_ok_refines rf0 agr0 frm0 frameOf0]
    have h1 : storageOK agr0 frm0 = true := by decide
    rw [h1, decide_eq_true rangeSafe0.1]; rfl
  have hpm : view.AccessPath.impl.permits path0 layout0 rf0 none = ok true := by
    rw [access_permits_refines path0 layout0 rf0 none agr0 frm0 layoutOf0 rfl frameOf0]
    have h1 : permitted (absPath path0) agr0 frm0 = true := by decide
    have h2 : prep0.destination.val + prep0.capacity.val ≤ U64.max := rangeSafe0.2
    rw [h1]
    simp only [path0, Bool.true_and]
    rw [decide_eq_true ⟨h2, rangeSafe0.1⟩]
  exact profile_legal_access_ok_refines profileCtx64 path0 layout0 rf0 none agr0 frm0
    rfl rfl layoutOf0 rfl rfl frameOf0 hst hpm

def prepWrap : copy_plan.CopyPreparation :=
  { destination := 18446744073709551608#u64, capacity := 16#u64,
    reservation := .Reserved, mechanism := .RaceFree }

def agrWrap : Agreement :=
  { agr0 with path := absPath (.PrivateCopy prepWrap) }

theorem copy_wrap_refused_profile_path_checks_w :
    copy_plan.CopyPreparation.impl.is_eligible prepWrap layout0 0#u32 none = ok false ∧
      UPProtocol.Profile.Wires.Native.pathChecks profileCtxU64Max agrWrap 0 =
        some (.addressRange U64.max) :=
  copy_wrap_refused_profile_path_checks profileCtxU64Max prepWrap layout0 0#u32 none agrWrap
    rfl layoutOf0 rfl rfl rfl rfl (by decide) (by simp [prepWrap, u64_max_eq])

def rfWrap : view.ArrivalFrame :=
  { rf0 with base := 18446744073709551615#u64, capacity := 64#u64 }

def frmWrap : Frame :=
  { frm0 with base := 18446744073709551615, capacity := 64 }

theorem arrival_frame_storage_ok_wrap_w :
    view.ArrivalFrame.impl.storage_ok rfWrap = ok false := by
  have hf : FrameOf rfWrap frmWrap := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨b, hb, hbeq⟩ := arrival_frame_storage_ok_refines rfWrap agr0 frmWrap hf
  have hlt : ¬ frmWrap.base + frmWrap.capacity ≤ U64.max := by simp [frmWrap, u64_max_eq]
  rw [hb, hbeq, decide_eq_false hlt, Bool.and_false]

/-! ## Protected setup and protected borrowing witnesses -/

/-- Protected setup with matching reserved `Registered 0xffff` and missing release realizes the
invalid singleton deployment `⟨some 0xffff, []⟩` and fails closed with `Identifier`. -/
def topicTable0 : Replay.Table :=
  { plan := { key := { kind := .publish, resource := 0, sink := none, locality := .missing },
              senders := [], configured := .unconfigured },
    policy := fun _ => { route := .topic, increasing := false, strict := false,
                         limit := ⟨1, by decide, by decide⟩ } }

def agrBad0xffff : Agreement :=
  { agr0 with encoding := 65535, deployment := ⟨some 65535, []⟩ }

def setupBad0xffff : layout.WireSetup :=
  { setup0 with
    route := .Topic,
    encoding := { encoding_id := 65535#u16, registry := .Registered 65535#u16 } }

theorem setupOfBad0xffff : SetupOf .v1 setupBad0xffff (.ingress topicTable0) agrBad0xffff := by
  refine ⟨ceiling_v1.symm, ⟨topicTable0, rfl, by decide⟩, layoutOf0, ⟨fun _ => rfl, fun _ => rfl⟩,
    rfl, registryOf_singleton 65535#u16, rfl, rfl, ?_, by decide, rfl, rfl, rfl⟩
  simp [setupBad0xffff, setup0, accessEv0, path0, prep0, u64_max_eq]

theorem native_wire_setup_bad0xffff_refines_w :
    type_of% (native_wire_setup_refines .v1 setupBad0xffff (.ingress topicTable0) agrBad0xffff setupOfBad0xffff) :=
  native_wire_setup_refines .v1 setupBad0xffff (.ingress topicTable0) agrBad0xffff setupOfBad0xffff

theorem native_wire_setup_bad0xffff_uncond_w :
    layout.NativeWire.impl.setup setupBad0xffff = ok (.Err .Identifier) :=
  native_wire_setup_protected_out_of_range_identifier setupBad0xffff 65535#u16
    (by decide) rfl (by decide) rfl (by decide)

private theorem readLE_writeLE : ∀ (w n : Nat), n < 256 ^ w → readLE (writeLE w n) = n
  | 0, n, h => by simp [readLE, writeLE]; omega
  | w + 1, n, h => by
    have hdiv : n / 256 < 256 ^ w := by rw [pow_succ'] at h; omega
    simp only [writeLE, readLE, BitVec.toNat_ofNat]
    rw [readLE_writeLE w (n / 256) hdiv]
    omega

private theorem readBE_writeBE (w n : Nat) (h : n < 256 ^ w) : readBE (writeBE w n) = n := by
  simp only [readBE, writeBE, List.reverse_reverse]
  exact readLE_writeLE w n h

private theorem writeLE_length : ∀ (w n : Nat), (writeLE w n).length = w
  | 0, _ => rfl
  | w + 1, n => by simp [writeLE, writeLE_length w]

private theorem writeBE_length (w n : Nat) : (writeBE w n).length = w := by
  simp [writeBE, writeLE_length]

/-- Valid protected Topic route agreement at private-use identifier `0xf000`. -/
def agrTopicValid : Agreement :=
  { agr0 with
    encoding := 61440,
    deployment := ⟨some 61440, []⟩,
    release := some ⟨ident0, 61440, [⟨0, 8⟩], "e2e-native-v1"⟩ }

def setupTopicValid : layout.WireSetup :=
  { setup0 with
    route := .Topic,
    value_layout := { layoutEv0 with release := .Complete },
    encoding := { encoding_id := 61440#u16, registry := .Registered 61440#u16 } }

def wireTopicValid : layout.NativeWire :=
  { wire0 with route_profile := .Topic, encoding_raw := 61440#u16 }

theorem setupTopicValid_ok : layout.NativeWire.impl.setup setupTopicValid = ok (.Ok wireTopicValid) := by
  obtain ⟨e, he, ho⟩ := outer_extent .Topic layout0
  have hid := identifier_refused_eq 32#u32 61440#u16 (.Registered 61440#u16) agrTopicValid.deployment
    (registryOf_singleton 61440#u16)
  have hid' : layout.identifier_refused 32#u32 61440#u16 (.Registered 61440#u16) = ok false := by
    rw [hid]; congr 1
  have hel := access_is_eligible_refines path0 layout0 32#u32 none agrTopicValid layoutOf0 rfl rfl
  have hv : eligiblePath agrTopicValid (32#u32).val = true := by decide
  have hrng : prep0.destination.val + prep0.capacity.val ≤ U64.max := by simp [prep0, u64_max_eq]
  have hel' : view.AccessPath.impl.is_eligible path0 layout0 32#u32 none = ok true := by
    rw [hel]; simp only [path0, hv, Bool.true_and]; rw [decide_eq_true hrng]
  have he' : layout.NativeLayout.impl.extent layout0 32#u32 = ok e := he
  have hce : layout.LayoutExtent.impl.exceeds_ceiling e ceil0 = ok false := by
    rw [exceeds_ceiling_eq, ho, ceil0, ceiling_v1]; congr 1
  have hpow : layout.is_power_of_two_u32 layout0.alignment_bytes = ok true := by
    rw [is_power_of_two_u32_eq]; congr 1
  simp only [layout.NativeWire.impl.setup, setupTopicValid, setup0, layoutEv0, encodingEv0, accessEv0,
    header_len_eq, hdrU, he', lift, is_supported_header_eq, supportedHeader,
    layout.NativeLayout.impl.alignment, hid', hel', hce, hpow, bind_ok, wireTopicValid, wire0]
  simp [layout0]

/-- Non-vacuity witness for unconditional `native_wire_setup_protected_private_range`. -/
theorem native_wire_setup_protected_private_range_w :
    type_of% (native_wire_setup_protected_private_range setupTopicValid wireTopicValid (by decide)
      setupTopicValid_ok) :=
  native_wire_setup_protected_private_range setupTopicValid wireTopicValid (by decide)
    setupTopicValid_ok

/-- Valid protected Topic plan with a declared empty-authority sender so `Identity.required = true`
and `Identity.member = true`. -/
def topicKeyValid : RouteKey :=
  { kind := .publish, resource := 0x8000, sink := none, locality := .explicitNone }

def topicSenderValid : RawSource := ⟨"", 1, 1, 1, 0x8000⟩

def topicRelValid : Relation :=
  { role := "pub", sender := topicSenderValid, key := topicKeyValid, configured := .unconfigured }

def topicPlanValid : Plan :=
  { key := topicKeyValid, senders := [topicRelValid], configured := .unconfigured }

def topicTableValid : Replay.Table :=
  { plan := topicPlanValid,
    policy := fun _ => { route := .topic, increasing := false, strict := false,
                         limit := ⟨1, by decide, by decide⟩ } }

def topicModeValid : Mode := .ingress topicTableValid

def topicPlanEmpty : Plan := { topicPlanValid with senders := [] }
def topicTableEmpty : Replay.Table := { topicTableValid with plan := topicPlanEmpty }
def topicModeEmpty : Mode := .ingress topicTableEmpty

private theorem topicTuple_isSome : (tuple topicKeyValid topicSenderValid).isSome = true := by decide

def topicTupleBytes : Bytes := (tuple topicKeyValid topicSenderValid).get topicTuple_isSome

private theorem tuple_topicValid : tuple topicKeyValid topicSenderValid = some topicTupleBytes := by
  simp [topicTupleBytes]

/-- Derived canonical E2E Data-ID for `(topicKeyValid, topicSenderValid)` without unfolding SHA-256. -/
def topicDataID : Nat := readBE ((sha256 topicTupleBytes).take 4)

private theorem topicDataID_lt : topicDataID < 256 ^ 4 := by
  have h1 := readBE_lt ((sha256 topicTupleBytes).take 4)
  have h2 : ((sha256 topicTupleBytes).take 4).length ≤ 4 := List.length_take_le _ _
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)

private theorem deriveID_topicValid : deriveID topicKeyValid topicSenderValid = some topicDataID := by
  simp [deriveID, tuple_topicValid, topicDataID]

private theorem validate_topicPlanValid : validate topicPlanValid = .ok [topicDataID] := by
  have h1 : topicPlanValid.key.locality ≠ .missing := by decide
  have h2 : (context topicPlanValid.key.locality).isNone = false := by decide
  have h3 : validRouteKey topicPlanValid.key = true := by decide
  have h4 : topicPlanValid.key.sink.any (fun dest => dest.authority.isEmpty) = false := by decide
  have h5 : checkRelation topicPlanValid topicRelValid = .ok topicDataID := by
    unfold checkRelation
    have hr1 : ({ topicRelValid.key with locality := topicPlanValid.key.locality } = topicPlanValid.key) := rfl
    have hr2 : topicRelValid.key.locality ≠ .missing := by decide
    have hr3 : context topicRelValid.key.locality = some "" := rfl
    have hr4 : context topicPlanValid.key.locality = some "" := rfl
    have hr5 : required topicPlanValid.key topicRelValid.sender = true := by decide
    have hr6 : authorityAgreement topicPlanValid.configured topicPlanValid.key.locality = .ok true := by decide
    have hr7 : authorityAgreement topicRelValid.configured topicRelValid.key.locality = .ok true := by decide
    have hr8 : (if topicPlanValid.key.kind == .request then (topicPlanValid.key.sink.map RawSource.resource).getD 0
        else topicRelValid.sender.resource) = (topicPlanValid.key.resource : Int) := by decide
    have hdrv : deriveID topicRelValid.key topicRelValid.sender = some topicDataID := deriveID_topicValid
    simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hdrv,
      ↓reduceIte, Pure.pure, Except.pure, ne_eq, not_true_eq_false]
  unfold validate
  simp only [h1, h2, h3, h4, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
  unfold collectIDs
  have h5' : checkRelation topicPlanValid topicRelValid = .ok topicDataID := h5
  change (do
    let n ← checkRelation topicPlanValid topicRelValid
    if topicRelValid.sender ∈ ([] : List RawSource) then
      throw (Issue.mk topicPlanValid.key topicRelValid.role (some topicRelValid.sender) .duplicateSender [topicRelValid.sender])
    if n ∈ ([] : List Nat) then
      throw (Issue.mk topicPlanValid.key topicRelValid.role (some topicRelValid.sender) .collision [topicRelValid.sender])
    collectIDs topicPlanValid (topicRelValid.sender :: []) (n :: []) []) = .ok [topicDataID]
  simp only [h5', List.not_mem_nil, ↓reduceIte, collectIDs, List.reverse_singleton,
    Bind.bind, Except.bind]

private theorem bindSource_topicValid :
    bindSource topicPlanValid topicSenderValid = .bound ⟨topicDataID, [topicDataID]⟩ := by
  have hm : member topicPlanValid topicSenderValid = true := by decide
  have hc : configureRoute topicPlanValid = some [topicDataID] := by
    unfold configureRoute enable
    split
    · rename_i why heq; rw [validate_topicPlanValid] at heq; cases heq
    · rename_i ids heq
      rw [validate_topicPlanValid] at heq
      cases heq; rfl
  have hdrv : deriveID topicPlanValid.key topicSenderValid = some topicDataID := deriveID_topicValid
  simp only [bindSource, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc, hdrv]

def topicFront : Bytes := writeBE 4 topicDataID ++ writeBE 4 40 ++ List.replicate 16 0
def topicPayload : Bytes := List.replicate 8 0
def topicCrcVal : Nat := (crc (topicFront ++ topicPayload)).toNat
def topicBytes : Bytes := topicFront ++ writeBE 8 topicCrcVal ++ topicPayload

private theorem topicFront_len : topicFront.length = 24 := by
  simp [topicFront, writeBE_length]

private theorem topicBytes_len : topicBytes.length = 40 := by
  simp [topicBytes, topicFront_len, writeBE_length, topicPayload]

private theorem topicBytes_take24 : topicBytes.take 24 = topicFront := by
  simp [topicBytes, topicFront_len]

private theorem topicBytes_field0 : E2E.field topicBytes 0 4 = topicDataID := by
  have hl : (writeBE 4 topicDataID).length = 4 := writeBE_length 4 topicDataID
  have hslice : (topicBytes.drop 0).take 4 = writeBE 4 topicDataID := by
    simp [topicBytes, topicFront, List.append_assoc, hl]
  rw [E2E.field, hslice]
  exact readBE_writeBE 4 topicDataID topicDataID_lt

private theorem topicBytes_field4 : E2E.field topicBytes 4 4 = 40 := by
  have hl0 : (writeBE 4 topicDataID).length = 4 := writeBE_length 4 topicDataID
  have hl4 : (writeBE 4 40).length = 4 := writeBE_length 4 40
  have hslice : (topicBytes.drop 4).take 4 = writeBE 4 40 := by
    simp [topicBytes, topicFront, List.append_assoc, hl0, hl4]
  rw [E2E.field, hslice]
  exact readBE_writeBE 4 40 (by norm_num)

private theorem topicBytes_stored : stored .topic topicBytes = topicCrcVal := by
  have hcrc_lt : topicCrcVal < 256 ^ 8 := by
    have := (crc (topicFront ++ topicPayload)).isLt
    change (crc (topicFront ++ topicPayload)).toNat < 256 ^ 8
    omega
  have hl8 : (writeBE 8 topicCrcVal).length = 8 := writeBE_length 8 topicCrcVal
  have hslice : (topicBytes.drop 24).take 8 = writeBE 8 topicCrcVal := by
    simp [topicBytes, List.append_assoc, topicFront_len, hl8]
  simp only [stored, headerSize, E2E.field, hslice]
  exact readBE_writeBE 8 topicCrcVal hcrc_lt

private theorem topicBytes_meaningful : meaningful agrTopicValid 32 topicBytes = topicPayload := by
  have hfront32 : (topicFront ++ writeBE 8 topicCrcVal).length = 32 := by
    simp [topicFront_len, writeBE_length]
  have hdrop : topicBytes.drop 32 = topicPayload := by
    unfold topicBytes
    rw [← hfront32, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
  have hoff : offset agrTopicValid 32 = 32 := by decide
  unfold meaningful
  rw [hoff]
  change (List.flatMap (fun (s : Span) => (topicBytes.drop (32 + s.offset)).take s.size) [⟨0, 8⟩]) = topicPayload
  simp [hdrop, topicPayload]

private theorem topicBytes_integrity :
    integrity .topic topicBytes (meaningful agrTopicValid 32 topicBytes) true = true := by
  simp [integrity, headerSize, methodOK, topicBytes_len, topicBytes_field4,
    topicBytes_take24, topicBytes_meaningful, topicBytes_stored, topicCrcVal]

/-- Valid 40-byte protected Topic arrival frame with declared sender and exact E2E header/CRC. -/
def frmTopicValid : Frame :=
  { packet := { bytes := topicBytes, sender := topicSenderValid, status := none,
                encoding := 61440, present := true },
    base := 256, capacity := 64, writer := some writer0, generation := 0, initialized := 40,
    exclusive := true, records := .owned }

def rfTopicValid : view.ArrivalFrame :=
  { rf0 with payload_len := 40#u64, initialized := 40#u64, encoding_id := 61440#u16 }

def topicSliceValid : Slice U8 :=
  Slice.from (topicBytes.map fun b => (⟨b⟩ : U8)) (by
    rw [List.length_map, topicBytes_len]
    simp only [Usize.max, Usize.numBits]
    rcases System.Platform.numBits_eq with h | h <;> simp [h])

private theorem oct_topicSliceValid : oct topicSliceValid = topicBytes := by
  simp [oct, topicSliceValid, List.map_map, Function.comp_def]

theorem setup_agrTopicValid : setup agrTopicValid 32 = none := by
  have hfl : flatten [] 0 agrTopicValid.expected.size agrTopicValid.expected.layout =
      some [⟨[], .u8, ⟨0, 8⟩⟩] := by decide
  have hcomp : completeFor .v1 agrTopicValid ⟨ident0, 61440, [⟨0, 8⟩], "e2e-native-v1"⟩
      [⟨[], .u8, ⟨0, 8⟩⟩] = true := by
    simp (disch := decide) only [completeFor, readable, positions, List.mergeSort_eq_self,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, agrTopicValid, agr0, ident0]
    decide
  unfold setup setupFor
  have h1 : supportedHeader 32 = true := by decide
  have h2 : ¬(agrTopicValid.expected ≠ agrTopicValid.built ∨ agrTopicValid.expected.alignment = 0) := by decide
  have h3 : ¬((32 = 0 ∧ ¬(0xf000 ≤ agrTopicValid.encoding ∧ agrTopicValid.encoding ≤ 0xfffe ∨
      agrTopicValid.encoding = 0)) ∨ (32 ≠ 0 ∧ (¬agrTopicValid.deployment.valid ∨
      agrTopicValid.deployment.native ≠ some agrTopicValid.encoding))) := by decide
  have h4 : ¬(32 ≠ 0 ∧ extent agrTopicValid 32 > Native.NativeProfile.v1.ceiling) := by decide
  have h5 : eligiblePath agrTopicValid 32 = true := by decide
  have h6 : agrTopicValid.expected.structured = true := by decide
  simp only [h1, h2, h3, h4, h5, h6, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hfl]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  have hrel : agrTopicValid.release = some ⟨ident0, 61440, [⟨0, 8⟩], "e2e-native-v1"⟩ := rfl
  rw [hrel]
  simp [hcomp]

theorem wireCheck_topicValid :
    (wireCheck topicModeValid agrTopicValid frmTopicValid.packet).outcome = .ok .topicValue := by
  have hm : member topicTableValid.plan frmTopicValid.packet.sender = true := by decide
  have hk : Replay.incoming topicTableValid.plan.key = .topic := by decide
  have hint : integrity .topic frmTopicValid.packet.bytes
      (meaningful agrTopicValid (headerSize .topic) frmTopicValid.packet.bytes) true = true :=
    topicBytes_integrity
  have hbs : bindSource topicTableValid.plan frmTopicValid.packet.sender =
      .bound ⟨topicDataID, [topicDataID]⟩ := bindSource_topicValid
  have hf0 : E2E.field frmTopicValid.packet.bytes 0 4 = topicDataID := topicBytes_field0
  have hcl : classifyID ⟨topicDataID, [topicDataID]⟩ topicDataID = none := by
    simp [classifyID]
  have helig : Replay.eligible (topicTableValid.policy topicDataID) = true := by decide
  have hon : Replay.onRoute topicTableValid.plan.key (topicTableValid.policy topicDataID).route = true := by
    decide
  have htr : (Replay.transact topicTableValid topicDataID (stamp frmTopicValid.packet.bytes)).stage =
      .committed (Replay.dispatch (topicTableValid.policy topicDataID) .init (stamp frmTopicValid.packet.bytes)) := by
    simp [Replay.transact, Replay.acquire, Replay.commit, Replay.put, topicTableValid]
  have href : (Replay.dispatch (topicTableValid.policy topicDataID) .init (stamp frmTopicValid.packet.bytes)).refusal = none := by
    simp [Replay.dispatch]
  unfold wireCheck topicModeValid ingress
  simp only [Id.run, Pure.pure]
  rw [hm]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hk]
  rw [hint]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hbs]
  dsimp only
  rw [hf0, hcl]
  rw [helig, hon]
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [htr]
  dsimp only
  rw [href]
  rfl

theorem wireOfTopicValid : WireOf wireTopicValid topicModeValid agrTopicValid :=
  ⟨⟨topicTableValid, rfl, by decide⟩, layoutOf0, rfl, rfl, rfl, rfl, rfl⟩

theorem frameOfTopicValid : FrameOf rfTopicValid frmTopicValid :=
  ⟨rfl, rfl, rfl, rfl, topicBytes_len, rfl, rfl, rfl⟩

theorem rangeSafeTopicValid : RangeSafe agrTopicValid frmTopicValid := by
  refine ⟨?_, ?_⟩ <;> simp [agrTopicValid, agr0, frmTopicValid, u64_max_eq]

theorem screenCheckOfTopicValid :
    ScreenCheckOf screenCheck0 topicModeValid frmTopicValid .idle none none :=
  ⟨rfl, by simp only [topicModeValid, topicTableValid, topicPlanValid, topicRelValid,
    topicSenderValid, frmTopicValid, screenCheck0, declaredB, member, required]; decide⟩

private theorem screen_topicValid_ok :
    layout.NativeWire.impl.screen wireTopicValid rfTopicValid screenCheck0 =
      ok (.Ok ⟨wireTopicValid, rfTopicValid⟩) := by
  simp [layout.NativeWire.impl.screen, wireTopicValid, wire0, rfTopicValid, rf0, screenCheck0,
    profile.NativeProfile.impl.event_ok, lease.WaitPolicy.impl.advance, lease.WaitPolicy.impl.is_live]

private theorem preflight_topicValid :
    Native.preflight topicModeValid agrTopicValid frmTopicValid = .ok .value := by
  have hpre : Native.precopy topicModeValid agrTopicValid frmTopicValid = .ok .value := by
    have hhdr : header topicModeValid = 32 := rfl
    have hst : storageOK agrTopicValid frmTopicValid = true := by
      simp [storageOK, frmTopicValid, topicBytes_len]
    have hpm : permitted agrTopicValid.path agrTopicValid frmTopicValid = true := by
      simp [permitted, agrTopicValid, agr0, ident0, frmTopicValid, topicBytes_len]
    have hadm : admittedExtent topicModeValid agrTopicValid frmTopicValid.packet.bytes.length = some .value := by
      rw [show frmTopicValid.packet.bytes.length = 40 from topicBytes_len]; decide
    have hvi : valueIdentity topicModeValid agrTopicValid frmTopicValid = .ok () := by
      simp [valueIdentity, matchesWriter, judgedAddress, offset, header, topicModeValid,
        agrTopicValid, agr0, ident0, frmTopicValid, writer0, Pure.pure, Except.pure]
    unfold Native.precopy
    rw [hhdr, setup_agrTopicValid]
    simp [hst, hpm, hadm, hvi, Bind.bind, Except.bind, Pure.pure, Except.pure]
  unfold Native.preflight
  rw [hpre]
  rfl

private theorem screenedSpec_topicValid :
    ScreenedSpec topicModeValid agrTopicValid frmTopicValid .idle none none := by
  have hm : member topicTableValid.plan frmTopicValid.packet.sender = true := by decide
  have hq : Rpc.screen topicTableValid.plan frmTopicValid.packet.sender
      (fun _ => eventOK topicModeValid .idle)
      (fun _ => frmTopicValid.packet.present && frmTopicValid.packet.encoding == agrTopicValid.encoding)
      (fun _ => ()) = .checked () := by
    unfold Rpc.screen
    rw [hm]
    rfl
  exact ⟨.inr ⟨topicTableValid.plan, _, hq⟩, hm, rfl, rfl, rfl⟩

/-- Non-vacuity witness for `native_profile_write_branch_refines` rejecting a truncated
`< 32`-octet `Topic` frame with `Length`. -/
theorem native_profile_write_branch_truncated_w :
    profile.NativeProfile.impl.write_branch .Topic payload8 = ok (.Err .Length) := by
  obtain ⟨r, hr, h⟩ := native_profile_write_branch_refines .Topic payload8 topicModeValid
    ⟨topicTableValid, rfl, by decide⟩
  cases r with
  | Err e =>
    obtain ⟨_, rfl⟩ := h
    exact hr
  | Ok br =>
    have hge : header topicModeValid ≤ (oct payload8).length := h.1
    simp [topicModeValid, topicTableValid, topicPlanValid, topicKeyValid, header, payload8, oct] at hge

/-- Non-vacuity witness for `native_lease_issue_protected` on a screened protected `Topic` arrival. -/
def arrivalTopicScreened : arrival.AdmittedArrival :=
  { arrival0 with image := topicSliceValid, route_profile := .Topic, screened := true }

theorem native_lease_issue_protected_w :
    lease.NativeLease.impl.issue_plain arrivalTopicScreened = ok (.Err .ProtectedProfile) :=
  native_lease_issue_protected arrivalTopicScreened (fun h => by cases h)

/-- Even a genuine Topic value which the full spec loans is outside Profile 1 plain issuance.
The screened Rust admission holds the exact payload and refuses the protected profile. -/
theorem native_borrow_protected_topic_refused_w :
    ∃ (sa : arrival.ScreenedArrival) (adm : arrival.AdmittedArrival)
      (v : View topicModeValid agrTopicValid frmTopicValid) (l : Lease),
      layout.NativeWire.impl.screen wireTopicValid rfTopicValid screenCheck0 = ok (.Ok sa) ∧
      arrival.ScreenedArrival.impl.preflight sa topicSliceValid = ok (.Ok adm) ∧
      adm.image = topicSliceValid ∧ adm.screened = true ∧
      lease.NativeLease.impl.issue_plain adm = ok (.Err .ProtectedProfile) ∧
      (Native.borrow topicModeValid agrTopicValid frmTopicValid .idle).loan = some (v, l) ∧
      l.owner = .held := by
  obtain ⟨_, hout, hadm⟩ := assessWithAge_of_screened screenedSpec_topicValid preflight_topicValid
  rw [wireCheck_topicValid] at hout
  have hlo := borrow_loan_of_ok hout hadm
  simp only [Shape.value, ↓reduceIte] at hlo
  obtain ⟨v, l, hloan, _, howner, _⟩ := hlo
  obtain ⟨r_scr, hr_scr, hscr⟩ :=
    native_borrow_pipeline_refines wireTopicValid rfTopicValid screenCheck0 topicSliceValid
      topicModeValid agrTopicValid frmTopicValid .idle none none
      wireOfTopicValid setup_agrTopicValid frameOfTopicValid writerOf0 rangeSafeTopicValid
      oct_topicSliceValid.symm screenCheckOfTopicValid
  rw [screen_topicValid_ok] at hr_scr
  simp only [ok.injEq] at hr_scr
  subst hr_scr
  obtain ⟨r_pre, hr_pre, hpre⟩ := hscr
  cases r_pre with
  | Err e =>
    obtain ⟨why, _, herr, _⟩ := hpre
    exact absurd (hout.symm.trans herr) (by intro h; cases h)
  | Ok adm =>
    obtain ⟨hbytes, hscreened, hrefused⟩ := hpre
    exact ⟨_, adm, v, l, screen_topicValid_ok, hr_pre, hbytes, hscreened, hrefused, hloan, howner⟩

/-- Protected empty sender-list witness: both live `Native.borrow` and Rust `NativeWire::screen`
refuse with `Membership`. -/
def screenCheckEmpty : arrival.ScreenCheck := { screenCheck0 with sender := .Undeclared }

theorem protected_empty_sender_refused_w :
    member topicPlanEmpty topicSenderValid = false ∧
    (Native.borrow topicModeEmpty agrTopicValid frmTopicValid .idle).loan = none ∧
    layout.NativeWire.impl.screen wireTopicValid rfTopicValid screenCheckEmpty =
      ok (.Err .Membership) := by
  have hm : member topicPlanEmpty topicSenderValid = false := by decide
  have hrust := native_wire_screen_protected_refuses_nonmember wireTopicValid rfTopicValid
    screenCheckEmpty (by decide) rfl (fun h => by cases h)
  have hwf : WireOf wireTopicValid topicModeEmpty agrTopicValid :=
    ⟨⟨topicTableEmpty, rfl, by decide⟩, layoutOf0, rfl, rfl, rfl, rfl, rfl⟩
  have hsc : ScreenCheckOf screenCheckEmpty topicModeEmpty frmTopicValid .idle none none :=
    ⟨rfl, by simp [topicModeEmpty, topicTableEmpty, frmTopicValid, screenCheckEmpty, screenCheck0, declaredB, hm]⟩
  obtain ⟨r, hr, hres⟩ := native_wire_screen_refines wireTopicValid rfTopicValid screenCheckEmpty
    topicModeEmpty agrTopicValid frmTopicValid .idle none none hwf frameOfTopicValid hsc
  rw [hrust] at hr
  simp only [ok.injEq] at hr
  subst hr
  obtain ⟨_, _, _, hloan⟩ := hres
  exact ⟨hm, hloan, hrust⟩

/-- Protected mismatched encoding-ID witness (`0xffff` on `0xf000` route):
both live `Native.borrow` and Rust `NativeWire::screen` refuse with `Unprotected`, and an
unscreened `AdmittedArrival` is unconditionally refused by `NativeLease::issue_plain`. -/
def rfTopicMismatch : view.ArrivalFrame := { rfTopicValid with encoding_id := 65535#u16 }
def frmTopicMismatch : Frame :=
  { frmTopicValid with packet := { frmTopicValid.packet with encoding := 65535 } }
def arrivalTopicUnscreened : arrival.AdmittedArrival :=
  { arrival0 with image := topicSliceValid, route_profile := .Topic, screened := false }

private theorem screen_topicMismatch_err :
    layout.NativeWire.impl.screen wireTopicValid rfTopicMismatch screenCheck0 =
      ok (.Err .Unprotected) := by
  simp [layout.NativeWire.impl.screen, wireTopicValid, wire0, rfTopicMismatch, rfTopicValid, rf0,
    screenCheck0, profile.NativeProfile.impl.event_ok, lease.WaitPolicy.impl.advance,
    lease.WaitPolicy.impl.is_live]

theorem protected_mismatched_encoding_refused_w :
    (Native.borrow topicModeValid agrTopicValid frmTopicMismatch .idle).loan = none ∧
    layout.NativeWire.impl.screen wireTopicValid rfTopicMismatch screenCheck0 =
      ok (.Err .Unprotected) ∧
    (∀ sa, layout.NativeWire.impl.screen wireTopicValid rfTopicMismatch screenCheck0 ≠ ok (.Ok sa)) ∧
    lease.NativeLease.impl.issue_plain arrivalTopicUnscreened =
      ok (.Err .Unscreened) := by
  have hfm : FrameOf rfTopicMismatch frmTopicMismatch :=
    ⟨rfl, rfl, rfl, rfl, topicBytes_len, rfl, rfl, rfl⟩
  have hsc : ScreenCheckOf screenCheck0 topicModeValid frmTopicMismatch .idle none none :=
    ⟨rfl, by simp only [topicModeValid, topicTableValid, topicPlanValid, topicRelValid,
      topicSenderValid, frmTopicMismatch, frmTopicValid, screenCheck0, declaredB, member, required]; decide⟩
  obtain ⟨r, hr, hres⟩ := native_wire_screen_refines wireTopicValid rfTopicMismatch screenCheck0
    topicModeValid agrTopicValid frmTopicMismatch .idle none none wireOfTopicValid hfm hsc
  rw [screen_topicMismatch_err] at hr
  simp only [ok.injEq] at hr
  subst hr
  obtain ⟨_, _, _, hloan⟩ := hres
  have hne : ∀ sa, layout.NativeWire.impl.screen wireTopicValid rfTopicMismatch screenCheck0 ≠ ok (.Ok sa) :=
    fun sa => native_wire_screen_protected_refuses_mismatch wireTopicValid rfTopicMismatch screenCheck0 sa
      (by decide) (.inr (by decide))
  have hun : lease.NativeLease.impl.issue_plain arrivalTopicUnscreened =
      ok (.Err .Unscreened) :=
    native_lease_issue_unscreened arrivalTopicUnscreened rfl
  exact ⟨hloan, screen_topicMismatch_err, hne, hun⟩

/-! ## Derived `Clone` witnesses (`43/43`) -/

theorem sender_membership_clone_w : type_of% (sender_membership_clone .Declared) :=
  sender_membership_clone .Declared
theorem call_tie_check_clone_w : type_of% (call_tie_check_clone .Matched) :=
  call_tie_check_clone .Matched
theorem storage_reservation_clone_w : type_of% (storage_reservation_clone .Reserved) :=
  storage_reservation_clone .Reserved
theorem copy_mechanism_clone_w : type_of% (copy_mechanism_clone .RaceFree) :=
  copy_mechanism_clone .RaceFree
theorem copy_service_clone_w :
    type_of% (copy_service_clone { reader_level := 2#u32, service_level := 2#u32 }) :=
  copy_service_clone { reader_level := 2#u32, service_level := 2#u32 }
theorem copy_preparation_clone_w : type_of% (copy_preparation_clone prep0) :=
  copy_preparation_clone prep0
theorem copy_plan_clone_w : type_of% (copy_plan_clone plan0) :=
  copy_plan_clone plan0
theorem extent_ceiling_clone_w : type_of% (extent_ceiling_clone ceil0) :=
  extent_ceiling_clone ceil0
theorem scalar_kind_clone_w : type_of% (scalar_kind_clone .F64) :=
  scalar_kind_clone .F64
theorem field_span_clone_w : type_of% (field_span_clone { offset := 0#u32, size := 8#u32 }) :=
  field_span_clone { offset := 0#u32, size := 8#u32 }
theorem native_wire_error_clone_w : type_of% (native_wire_error_clone .Storage) :=
  native_wire_error_clone .Storage
theorem native_layout_clone_w : type_of% (native_layout_clone layout0) :=
  native_layout_clone layout0
theorem layout_extent_clone_w : type_of% (layout_extent_clone extent0) :=
  layout_extent_clone extent0
theorem layout_agreement_clone_w : type_of% (layout_agreement_clone .Matching) :=
  layout_agreement_clone .Matching
theorem declaration_check_clone_w : type_of% (declaration_check_clone .Flattened) :=
  declaration_check_clone .Flattened
theorem release_check_clone_w : type_of% (release_check_clone .Complete) :=
  release_check_clone .Complete
theorem registry_state_clone_w : type_of% (registry_state_clone (.Registered 61440#u16)) :=
  registry_state_clone (.Registered 61440#u16)
theorem layout_evidence_clone_w : type_of% (layout_evidence_clone layoutEv0) :=
  layout_evidence_clone layoutEv0
theorem encoding_evidence_clone_w : type_of% (encoding_evidence_clone encodingEv0) :=
  encoding_evidence_clone encodingEv0
theorem access_evidence_clone_w : type_of% (access_evidence_clone accessEv0) :=
  access_evidence_clone accessEv0
theorem writer_requirement_clone_w : type_of% (writer_requirement_clone writerReq0) :=
  writer_requirement_clone writerReq0
theorem return_status_clone_w : type_of% (return_status_clone .Held) :=
  return_status_clone .Held
theorem return_timing_clone_w : type_of% (return_timing_clone .Immediate) :=
  return_timing_clone .Immediate
theorem deadline_bound_clone_w : type_of% (deadline_bound_clone bound0) :=
  deadline_bound_clone bound0
theorem wait_policy_clone_w : type_of% (wait_policy_clone wait0) :=
  wait_policy_clone wait0
theorem wait_signal_clone_w : type_of% (wait_signal_clone .Accepted) :=
  wait_signal_clone .Accepted
theorem wait_progress_clone_w : type_of% (wait_progress_clone .Pending) :=
  wait_progress_clone .Pending
theorem storage_key_clone_w : type_of% (storage_key_clone key0) :=
  storage_key_clone key0
theorem borrow_error_clone_w : type_of% (borrow_error_clone .ProtectedProfile) :=
  borrow_error_clone .ProtectedProfile
theorem transmit_path_clone_w : type_of% (transmit_path_clone .Owned) :=
  transmit_path_clone .Owned
theorem transmit_error_clone_w : type_of% (transmit_error_clone .WrongPhase) :=
  transmit_error_clone .WrongPhase
theorem transmit_state_clone_w : type_of% (transmit_state_clone .Pending) :=
  transmit_state_clone .Pending
theorem native_profile_clone_w : type_of% (native_profile_clone .Plain) :=
  native_profile_clone .Plain
theorem access_branch_clone_w : type_of% (access_branch_clone .Value) :=
  access_branch_clone .Value
theorem admitted_extent_clone_w : type_of% (admitted_extent_clone .EqualExtent) :=
  admitted_extent_clone .EqualExtent
theorem verified_shape_clone_w : type_of% (verified_shape_clone .TopicValue) :=
  verified_shape_clone .TopicValue
theorem sharing_mode_clone_w : type_of% (sharing_mode_clone .OneWay) :=
  sharing_mode_clone .OneWay
theorem peer_compatibility_clone_w : type_of% (peer_compatibility_clone peer0) :=
  peer_compatibility_clone peer0
theorem writer_exclusion_clone_w : type_of% (writer_exclusion_clone .Exclusive) :=
  writer_exclusion_clone .Exclusive
theorem payload_presence_clone_w : type_of% (payload_presence_clone .Present) :=
  payload_presence_clone .Present
theorem writer_evidence_clone_w : type_of% (writer_evidence_clone ev0) :=
  writer_evidence_clone ev0
theorem direct_access_check_clone_w :
    type_of% (direct_access_check_clone { peer := peer0, exclusion := .Exclusive }) :=
  direct_access_check_clone { peer := peer0, exclusion := .Exclusive }
theorem access_path_clone_w : type_of% (access_path_clone path0) :=
  access_path_clone path0

end UpWireNativeCore.Witness
