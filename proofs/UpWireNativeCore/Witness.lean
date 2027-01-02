-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Clone
import UpWireNativeCore.Headline

/-!
# Non-Vacuity Witnesses — `UpWireNativeCore.Witness`

Applies every headline refinement theorem in `UpWireNativeCore.Headline` (including all
safety-boundary theorems, derived `PartialEq::eq`, private `ArrivalFrame` construction from
`up_core::LeaseEvidence`, pre-shifted protected setup, protected borrowing, Profile 1
multi-span verification, padding invariance, and `UPProtocol.Spec.Profile.Wires.Native` bridges)
and all `44/44` derived `Clone` proofs in `UpWireNativeCore.Clone` to concrete extracted Rust
values and live `up-spec-lean4` `v0.12.1` spec fixtures, proving every relational premise
(`LayoutOf`, `WireOf`, `WireProtectedOf`, `FrameOf`, `WriterOf`, `SetupOf`, `RangeSafe`,
`LeaseOf`, `TxRel`) so no obligation is vacuous.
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
def emptyCoveredSpans : Array up_wire_e2e.profile1.CoveredSpan 32#usize :=
  Array.repeat 32#usize { offset := 0#usize, len := 0#usize }
def emptyDeclaredSenders : Array up_wire_e2e.data_id.DataId 16#usize :=
  Array.repeat 16#usize { raw := 0#u32 }
def emptyDataIds : Slice up_wire_e2e.data_id.DataId :=
  Slice.from ([] : List up_wire_e2e.data_id.DataId) (by scalar_tac)
def wire0 : layout.NativeWire :=
  { agreed_layout := layout0, route_profile := .Plain, extent_ceiling := ceil0, encoding_raw := 61441#u16,
    access_path := path0, service := none, writer := writerReq0,
    covered_spans := emptyCoveredSpans, covered_span_count := 0#usize,
    declared_senders := emptyDeclaredSenders, declared_sender_count := 0#usize }
def rf0 : view.ArrivalFrame :=
  { base := 256#u64, capacity := 64#u64, initialized := 8#u64, generation := 0#u64, payload_len := 8#u64,
    presence := .Present, exclusion := .Exclusive, encoding_id := 61441#u16, writer := some ev0 }
def leaseEv0 : up_core.frame.LeaseEvidence :=
  { payload_base := 256#usize, payload_align := 8#u32, extent := 64#u32, initialized_len := 8#u32,
    generation := 0#u64, access_class := .Held }
def layoutEv0 : layout.LayoutEvidence :=
  { value := layout0, agreement := .Matching, declaration := .Flattened, spans := none }
def encodingEv0 : layout.EncodingEvidence := { encoding_id := 61441#u16, registry := .Unselected }
def accessEv0 : layout.AccessEvidence := { path := path0, copy_service := none }
def setup0 : layout.WireSetup :=
  { route := .Plain, ceiling := ceil0, value_layout := layoutEv0, encoding := encodingEv0,
    access := accessEv0, writer := writerReq0, declared_senders := emptyDataIds }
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

def pending0 : arrival.PendingArrival :=
  { wire := wire0, frame := rf0, extent := .Value, screened := true, expected_sender := none, reply := none }
def arrival0 : arrival.AdmittedArrival :=
  { wire := wire0, image := payload8, branch := .Value, lease_key := key0, screened := true,
    expected_sender := none, reply := none }
def screenCheck0 : arrival.ScreenCheck :=
  { wait := .Idle, sender := none, response := none }
def screened0 : arrival.ScreenedArrival :=
  { wire := wire0, frame := rf0, expected_sender := none, reply := none }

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
    ?_, by decide, rfl, fun h => absurd rfl h, rfl, rfl⟩
  simp [setup0, accessEv0, path0, prep0, u64_max_eq]
theorem arrivalOf0 : ArrivalOf arrival0 .plain agr0 frm0 := ⟨rfl, layoutOf0, rfl, rfl⟩
theorem preflight0_ok : Native.preflight .plain agr0 frm0 = .ok .value := by decide
theorem screenedSpec0 : ScreenedSpec .plain agr0 frm0 .idle none none := ⟨.inl rfl, rfl⟩
theorem screenCheckOf0 : ScreenCheckOf wire0 screenCheck0 .plain frm0 .idle none none := ⟨rfl, trivial⟩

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
theorem access_path_judged_storage_w :
    type_of% (access_path_judged_storage_refines path0 rf0 agr0 frm0 rfl frameOf0) :=
  access_path_judged_storage_refines path0 rf0 agr0 frm0 rfl frameOf0
theorem image_matches_judged_storage_w :
    type_of% (image_matches_judged_storage_refines 64#u64 64#u64 payload8) :=
  image_matches_judged_storage_refines 64#u64 64#u64 payload8
theorem arrival_frame_from_lease_evidence_w :
    type_of% (arrival_frame_from_lease_evidence_refines leaseEv0 8#u64 .Present 61441#u16 (some ev0)) :=
  arrival_frame_from_lease_evidence_refines leaseEv0 8#u64 .Present 61441#u16 (some ev0)
theorem arrival_frame_base_w : type_of% (arrival_frame_base_refines rf0 frm0 frameOf0) :=
  arrival_frame_base_refines rf0 frm0 frameOf0
theorem arrival_frame_capacity_w : type_of% (arrival_frame_capacity_refines rf0 frm0 frameOf0) :=
  arrival_frame_capacity_refines rf0 frm0 frameOf0
theorem arrival_frame_initialized_w : type_of% (arrival_frame_initialized_refines rf0 frm0 frameOf0) :=
  arrival_frame_initialized_refines rf0 frm0 frameOf0
theorem arrival_frame_generation_w : type_of% (arrival_frame_generation_refines rf0 frm0 frameOf0) :=
  arrival_frame_generation_refines rf0 frm0 frameOf0
theorem arrival_frame_payload_len_w : type_of% (arrival_frame_payload_len_refines rf0 frm0 frameOf0) :=
  arrival_frame_payload_len_refines rf0 frm0 frameOf0
theorem arrival_frame_presence_w : type_of% (arrival_frame_presence_refines rf0 frm0 frameOf0) :=
  arrival_frame_presence_refines rf0 frm0 frameOf0
theorem arrival_frame_exclusion_w : type_of% (arrival_frame_exclusion_refines rf0 frm0 frameOf0) :=
  arrival_frame_exclusion_refines rf0 frm0 frameOf0
theorem arrival_frame_encoding_id_w : type_of% (arrival_frame_encoding_id_refines rf0 frm0 frameOf0) :=
  arrival_frame_encoding_id_refines rf0 frm0 frameOf0
theorem arrival_frame_writer_w : type_of% (arrival_frame_writer_refines rf0) :=
  arrival_frame_writer_refines rf0
theorem native_wire_covered_spans_w : type_of% (native_wire_covered_spans_refines wire0) :=
  native_wire_covered_spans_refines wire0
theorem native_wire_declared_senders_w : type_of% (native_wire_declared_senders_refines wire0) :=
  native_wire_declared_senders_refines wire0
theorem native_wire_is_declared_sender_w :
    type_of% (native_wire_is_declared_sender_refines wire0 { raw := 1#u32 }) :=
  native_wire_is_declared_sender_refines wire0 { raw := 1#u32 }
theorem screen_check_plain_w : type_of% (screen_check_plain_refines .Idle) :=
  screen_check_plain_refines .Idle
theorem screen_check_ingress_w : type_of% (screen_check_ingress_refines .Idle { raw := 1#u32 }) :=
  screen_check_ingress_refines .Idle { raw := 1#u32 }
theorem native_lease_issue_protected_plain_w :
    lease.NativeLease.impl.issue_protected arrival0 = ok (.Err .PlainProfile) :=
  native_lease_issue_protected_plain arrival0 rfl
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
theorem admitted_arrival_plain_image_w :
    arrival.AdmittedArrival.impl.plain_image arrival0 = ok (some payload8) :=
  admitted_arrival_plain_image_refines arrival0
theorem admitted_arrival_image_len_w :
    type_of% (admitted_arrival_image_len_refines arrival0 .plain agr0 frm0 arrivalOf0) :=
  admitted_arrival_image_len_refines arrival0 .plain agr0 frm0 arrivalOf0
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
    rfl, registryOf_singleton 65535#u16, rfl, rfl, ?_, by decide, rfl, fun _ => by simp [setupBad0xffff, setup0, emptyDataIds], rfl, rfl⟩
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

def topicDataIdRust : up_wire_e2e.data_id.DataId :=
  { raw := UScalar.ofNatCore topicDataID (by
      have := topicDataID_lt
      change topicDataID < 2 ^ 32; omega) }

private theorem topicDataIdRust_val : topicDataIdRust.raw.val = topicDataID := by
  simp [topicDataIdRust, UScalar.ofNatCore_val_eq]

def topicDeclaredSlice : Slice up_wire_e2e.data_id.DataId :=
  Slice.from [topicDataIdRust] (by scalar_tac)

def setupTopicValid : layout.WireSetup :=
  { setup0 with
    route := .Topic,
    value_layout := { layoutEv0 with spans := some spans0 },
    encoding := { encoding_id := 61440#u16, registry := .Registered 61440#u16 },
    declared_senders := topicDeclaredSlice }

private theorem spansOfTopicValid : SpansOf .v1 (some spans0) agrTopicValid := by
  refine spansOf_of_complete .v1 spans0 agrTopicValid ⟨ident0, 61440, [⟨0, 8⟩], "e2e-native-v1"⟩
    (by simp [spans0]) rfl (by simp [spans0, absSpan]) ?_ (Or.inr (by simp [spans0]))
  intro fs hfl
  have hfl_eq : flatten [] 0 agrTopicValid.expected.size agrTopicValid.expected.layout =
      some [⟨[], .u8, ⟨0, 8⟩⟩] := by decide
  rw [hfl_eq] at hfl; cases hfl
  simp (disch := decide) only [completeFor, readable, positions, List.mergeSort_eq_self,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, agrTopicValid, agr0, ident0]
  decide

theorem setupOfTopicValid : SetupOf .v1 setupTopicValid topicModeValid agrTopicValid := by
  refine ⟨ceiling_v1.symm, ⟨topicTableValid, rfl, by decide⟩, layoutOf0,
    ⟨fun _ => rfl, fun _ => rfl⟩, rfl, registryOf_singleton 61440#u16, rfl, rfl,
    ?_, by decide, spansOfTopicValid, fun _ => by simp [setupTopicValid, topicDeclaredSlice], rfl, rfl⟩
  simp [setupTopicValid, setup0, accessEv0, path0, prep0, u64_max_eq]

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

theorem setupTopicValid_ok :
    ∃ w, layout.NativeWire.impl.setup setupTopicValid = ok (.Ok w) ∧
      WireOf w topicModeValid agrTopicValid ∧ w.writer = setupTopicValid.writer ∧
      (∃ rel, agrTopicValid.release = some rel ∧
        SpansShifted (coveredSpansOf w) (offset agrTopicValid (header topicModeValid) - header topicModeValid) rel.spans) ∧
      declaredSendersOf w = [topicDataIdRust] := by
  obtain ⟨r, hr, h, _⟩ := native_wire_setup_refines .v1 setupTopicValid topicModeValid agrTopicValid setupOfTopicValid
  cases r with
  | Ok w =>
    obtain ⟨_, hw, hwr, _, hprot⟩ := h
    obtain ⟨hsp, hds⟩ := hprot (by decide)
    exact ⟨w, hr, hw, hwr, hsp, by simpa [setupTopicValid, topicDeclaredSlice] using hds⟩
  | Err e =>
    obtain ⟨issue, hsome, _⟩ := h
    exact absurd (setup_agrTopicValid.symm.trans hsome) (by intro hc; cases hc)

noncomputable def wireTopicValid : layout.NativeWire := Classical.choose setupTopicValid_ok

theorem wireTopicValid_setup :
    layout.NativeWire.impl.setup setupTopicValid = ok (.Ok wireTopicValid) :=
  (Classical.choose_spec setupTopicValid_ok).1

/-- Non-vacuity witness for unconditional `native_wire_setup_protected_private_range`. -/
theorem native_wire_setup_protected_private_range_w :
    type_of% (native_wire_setup_protected_private_range setupTopicValid wireTopicValid (by decide)
      wireTopicValid_setup) :=
  native_wire_setup_protected_private_range setupTopicValid wireTopicValid (by decide)
    wireTopicValid_setup

theorem wireOfTopicValid : WireOf wireTopicValid topicModeValid agrTopicValid :=
  (Classical.choose_spec setupTopicValid_ok).2.1

theorem wireTopicValid_writer : wireTopicValid.writer = writerReq0 :=
  (Classical.choose_spec setupTopicValid_ok).2.2.1

theorem wireTopicValid_senders : declaredSendersOf wireTopicValid = [topicDataIdRust] :=
  (Classical.choose_spec setupTopicValid_ok).2.2.2.2

theorem wireProtectedOfTopicValid : WireProtectedOf wireTopicValid topicModeValid agrTopicValid := by
  obtain ⟨rel, hrel, hsh⟩ := (Classical.choose_spec setupTopicValid_ok).2.2.2.1
  refine ⟨wireOfTopicValid, by decide, rel, hrel, ?_, hsh⟩
  cases hrel; decide

theorem writerOfTopicValid :
    WriterOf wireTopicValid.writer.fingerprint agrTopicValid rfTopicValid.writer frmTopicValid.writer := by
  rw [wireTopicValid_writer]; exact writerOf0

theorem frameOfTopicValid : FrameOf rfTopicValid frmTopicValid :=
  ⟨rfl, rfl, rfl, rfl, topicBytes_len, rfl, rfl, rfl⟩

theorem rangeSafeTopicValid : RangeSafe agrTopicValid frmTopicValid := by
  refine ⟨?_, ?_⟩ <;> simp [agrTopicValid, agr0, frmTopicValid, u64_max_eq]

def screenCheckTopicValid : arrival.ScreenCheck :=
  { wait := .Idle, sender := some topicDataIdRust, response := none }

theorem screenCheckOfTopicValid :
    ScreenCheckOf wireTopicValid screenCheckTopicValid topicModeValid frmTopicValid .idle none none := by
  refine ⟨rfl, ?_⟩
  simp only [topicModeValid, topicTableValid, topicPlanValid, topicRelValid, topicSenderValid,
    frmTopicValid, screenCheckTopicValid, senderInWire, wireTopicValid_senders, List.map_cons,
    List.map_nil, List.mem_singleton, decide_true]
  decide

private theorem wireTopicValid_profile : wireTopicValid.route_profile = .Topic := by
  have hp := wireOfTopicValid.1
  cases h : wireTopicValid.route_profile <;> simp [h, ProfileOf, topicModeValid, topicTableValid, topicPlanValid, topicKeyValid] at hp ⊢

private theorem wireTopicValid_enc : wireTopicValid.encoding_raw = 61440#u16 :=
  (native_wire_setup_protected_private_range setupTopicValid wireTopicValid (by decide) wireTopicValid_setup).2.2.2.1

private theorem screen_topicValid_ok :
    layout.NativeWire.impl.screen wireTopicValid rfTopicValid screenCheckTopicValid =
      ok (.Ok ⟨wireTopicValid, rfTopicValid, some topicDataIdRust, none⟩) := by
  unfold layout.NativeWire.impl.screen
  rw [wireTopicValid_profile]
  simp only [screenCheckTopicValid, wire_is_declared_sender_eq, wireTopicValid_senders,
    List.map_cons, List.map_nil, List.mem_singleton, decide_true, ↓reduceIte, bind_ok,
    profile.NativeProfile.impl.event_ok, lease.WaitPolicy.impl.advance, lease.WaitPolicy.impl.is_live,
    rfTopicValid, rf0, uncurry_apply_pair, wireTopicValid_enc]
  simp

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
noncomputable def arrivalTopicScreened : arrival.AdmittedArrival :=
  { arrival0 with wire := wireTopicValid, image := topicSliceValid, screened := true,
                  expected_sender := some topicDataIdRust }

theorem native_lease_issue_protected_w :
    lease.NativeLease.impl.issue_plain arrivalTopicScreened = ok (.Err .ProtectedProfile) := by
  have hp : arrivalTopicScreened.wire.route_profile ≠ .Plain := by
    simp [arrivalTopicScreened, wireTopicValid_profile]
  exact native_lease_issue_protected arrivalTopicScreened hp

/-- Non-vacuity witness for the no-value-view-before-CRC rule (`plain_image` returns `none` on
protected Topic arrivals). -/
theorem admitted_arrival_plain_image_protected_none_w :
    arrival.AdmittedArrival.impl.plain_image arrivalTopicScreened = ok none := by
  rw [admitted_arrival_plain_image_refines]
  simp [arrivalTopicScreened, wireTopicValid_profile]

/-- End-to-end protected Topic borrowing witness: `screen` -> `preflight` -> `plain_image = none` ->
`issue_protected = Ok pl`, refining live `Native.borrow` and yielding a live `ProtectedLease`. -/
theorem protected_borrow_topic_ok_w :
    ∃ (sa : arrival.ScreenedArrival) (adm : arrival.AdmittedArrival) (pl : lease.ProtectedLease)
      (v : View topicModeValid agrTopicValid frmTopicValid) (l : Lease),
      layout.NativeWire.impl.screen wireTopicValid rfTopicValid screenCheckTopicValid = ok (.Ok sa) ∧
      arrival.ScreenedArrival.impl.preflight sa topicSliceValid = ok (.Ok adm) ∧
      adm.image = topicSliceValid ∧ adm.screened = true ∧
      arrival.AdmittedArrival.impl.plain_image adm = ok none ∧
      lease.NativeLease.impl.issue_plain adm = ok (.Err .ProtectedProfile) ∧
      lease.NativeLease.impl.issue_protected adm = ok (.Ok pl) ∧
      pl.verified.frame_octets = topicSliceValid ∧
      pl.lease.holder = .Held ∧
      (Native.borrow topicModeValid agrTopicValid frmTopicValid .idle).loan = some (v, l) ∧
      LeaseOf pl.lease l ∧ l.owner = .held := by
  obtain ⟨_, hout, hadm⟩ := assessWithAge_of_screened screenedSpec_topicValid preflight_topicValid
  rw [wireCheck_topicValid] at hout
  have hlo := borrow_loan_of_ok hout hadm
  simp only [Shape.value, ↓reduceIte] at hlo
  obtain ⟨v, l, hloan, _, howner, _⟩ := hlo
  have hnum : ∀ d, screenCheckTopicValid.sender = some d →
      d.raw.val ∈ (declaredSendersOf wireTopicValid).map (·.raw.val) →
      WireNumbersOf wireTopicValid d topicTableValid.plan frmTopicValid.packet.sender := by
    intro d hd _
    simp only [screenCheckTopicValid, Option.some.injEq] at hd
    subst hd
    exact ⟨⟨topicDataID, [topicDataID]⟩, bindSource_topicValid, topicDataIdRust_val.symm,
      by simp [wireTopicValid_senders, topicDataIdRust_val]⟩
  obtain ⟨r_scr, hr_scr, hscr⟩ :=
    protected_borrow_pipeline_refines wireTopicValid rfTopicValid screenCheckTopicValid topicSliceValid
      topicModeValid agrTopicValid frmTopicValid .idle none none
      wireProtectedOfTopicValid setup_agrTopicValid frameOfTopicValid writerOfTopicValid
      rangeSafeTopicValid oct_topicSliceValid.symm screenCheckOfTopicValid hnum
  rw [screen_topicValid_ok] at hr_scr
  simp only [ok.injEq] at hr_scr
  subst hr_scr
  obtain ⟨r_pre, hr_pre, hpre⟩ := hscr
  cases r_pre with
  | Err e =>
    obtain ⟨why, _, herr, _⟩ := hpre
    exact absurd (hout.symm.trans herr) (by intro h; cases h)
  | Ok adm =>
    obtain ⟨hbytes, hscreened, hplain_none, r_prot, hr_prot, hprot⟩ := hpre
    have hplain_ref : lease.NativeLease.impl.issue_plain adm = ok (.Err .ProtectedProfile) := by
      have hp : adm.wire.route_profile ≠ .Plain := by
        intro hp0
        rw [admitted_arrival_plain_image_refines, hp0] at hplain_none
        simp at hplain_none
      simpa [hscreened] using native_lease_issue_protected adm hp
    cases r_prot with
    | Err e =>
      obtain ⟨fault, _, hwc, _⟩ := hprot
      change (Native.wireCheck topicModeValid agrTopicValid frmTopicValid.packet).outcome = _ at hwc
      rw [wireCheck_topicValid] at hwc; cases hwc
    | Ok pl =>
      obtain ⟨hfo, hheld, _, hloan_fn⟩ := hprot
      have helig : Replay.eligible (topicTableValid.policy topicDataID) = true := by decide
      have hon : Replay.onRoute topicTableValid.plan.key (topicTableValid.policy topicDataID).route = true := by
        decide
      have htr : (Replay.transact topicTableValid topicDataID (stamp (oct topicSliceValid))).stage =
          .committed (Replay.dispatch (topicTableValid.policy topicDataID) .init (stamp (oct topicSliceValid))) := by
        simp [Replay.transact, Replay.acquire, Replay.commit, Replay.put, topicTableValid]
      have href : (Replay.dispatch (topicTableValid.policy topicDataID) .init (stamp (oct topicSliceValid))).refusal = none := by
        simp [Replay.dispatch]
      obtain ⟨v', l', hloan', hlof', _, _⟩ :=
        hloan_fn ⟨topicDataID, [topicDataID]⟩ _ bindSource_topicValid helig hon htr href
      have hl_eq : l' = l := by
        change (Native.borrow topicModeValid agrTopicValid frmTopicValid .idle).loan = _ at hloan'
        rw [hloan] at hloan'; cases hloan'; rfl
      subst l'
      exact ⟨_, adm, pl, v, l, screen_topicValid_ok, hr_pre, hbytes, hscreened, hplain_none,
        hplain_ref, hr_prot, hfo, hheld, hloan, hlof', howner⟩

/-- Witnesses for all 10 `ProtectedLease` methods applied to the live protected Topic lease, plus
`verify_spans_padding_invariant` and `native_lease_issue_protected_unscreened`. -/
noncomputable def plTopicValid : lease.ProtectedLease :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec protected_borrow_topic_ok_w))

theorem protected_lease_all_methods_w :
    ∃ (l : Lease), LeaseOf plTopicValid.lease l ∧
      (∃ k, lease.ProtectedLease.impl.key plTopicValid = ok k ∧ absKey k = l.identity) ∧
      (∃ o, lease.ProtectedLease.impl.owner plTopicValid = ok o ∧ absOwner o = l.owner) ∧
      (∃ x, lease.ProtectedLease.impl.layout plTopicValid = ok x ∧ x.size_bytes.val = l.layout.size ∧
        x.alignment_bytes.val = l.layout.alignment) ∧
      (∃ h, lease.ProtectedLease.impl.header_len plTopicValid = ok h ∧ h.val = l.headerLen) ∧
      lease.ProtectedLease.impl.verified plTopicValid = ok plTopicValid.verified ∧
      (∃ d, lease.ProtectedLease.impl.data_id plTopicValid = ok d) ∧
      (∃ s, lease.ProtectedLease.impl.stamp plTopicValid = ok s) ∧
      (∃ n, lease.ProtectedLease.impl.span_count plTopicValid = ok n) ∧
      (∃ r, lease.ProtectedLease.impl.span plTopicValid 0#usize = ok r) ∧
      (∃ r, lease.ProtectedLease.impl.release plTopicValid .Immediate = ok r) := by
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec protected_borrow_topic_ok_w))
  obtain ⟨_, l, _, _, _, _, _, _, _, _, _, _, hlof, _⟩ := hspec
  obtain ⟨d, hd, _⟩ := protected_lease_data_id_refines plTopicValid
  obtain ⟨s, hs, _⟩ := protected_lease_stamp_refines plTopicValid
  obtain ⟨n, hn, _⟩ := protected_lease_span_count_refines plTopicValid
  obtain ⟨sp, hsp, _⟩ := protected_lease_span_refines plTopicValid 0#usize
  obtain ⟨rl, hrl, _⟩ := protected_lease_release_refines plTopicValid .Immediate l hlof
  exact ⟨l, hlof, protected_lease_key_refines plTopicValid l hlof,
    protected_lease_owner_refines plTopicValid l hlof,
    protected_lease_layout_refines plTopicValid l hlof,
    protected_lease_header_len_refines plTopicValid l hlof,
    protected_lease_verified_refines plTopicValid,
    ⟨d, hd⟩, ⟨s, hs⟩, ⟨n, hn⟩, ⟨sp, hsp⟩, ⟨rl, hrl⟩⟩

theorem verify_spans_padding_invariant_w :
    type_of% (verify_spans_padding_invariant .Topic topicDataIdRust topicDeclaredSlice
      topicSliceValid topicSliceValid
      (Slice.from [{ offset := 0#usize, len := 8#usize }] (by scalar_tac))
      rfl rfl (fun _ _ => rfl)) :=
  verify_spans_padding_invariant .Topic topicDataIdRust topicDeclaredSlice
    topicSliceValid topicSliceValid
    (Slice.from [{ offset := 0#usize, len := 8#usize }] (by scalar_tac))
    rfl rfl (fun _ _ => rfl)

/-- Protected empty sender-list witness: both live `Native.borrow` and Rust `NativeWire::screen`
refuse with `Membership`. -/
def screenCheckEmpty : arrival.ScreenCheck := { wait := .Idle, sender := none, response := none }

theorem protected_empty_sender_refused_w :
    member topicPlanEmpty topicSenderValid = false ∧
    (Native.borrow topicModeEmpty agrTopicValid frmTopicValid .idle).loan = none ∧
    layout.NativeWire.impl.screen wireTopicValid rfTopicValid screenCheckEmpty =
      ok (.Err .Membership) := by
  have hm : member topicPlanEmpty topicSenderValid = false := by decide
  have hprot : headerOf wireTopicValid.route_profile ≠ 0 := by
    simp [wireTopicValid_profile, headerOf]
  have hrust := native_wire_screen_protected_refuses_nonmember wireTopicValid rfTopicValid
    screenCheckEmpty hprot rfl (fun h => by rw [wireTopicValid_profile] at h; cases h)
  have hwf : WireOf wireTopicValid topicModeEmpty agrTopicValid :=
    ⟨by rw [wireTopicValid_profile]; exact ⟨topicTableEmpty, rfl, by decide⟩,
      wireOfTopicValid.2.1, wireOfTopicValid.2.2.1,
      wireOfTopicValid.2.2.2.1, wireOfTopicValid.2.2.2.2.1, wireOfTopicValid.2.2.2.2.2.1,
      wireOfTopicValid.2.2.2.2.2.2⟩
  have hsc : ScreenCheckOf wireTopicValid screenCheckEmpty topicModeEmpty frmTopicValid .idle none none :=
    ⟨rfl, by simp [topicModeEmpty, topicTableEmpty, frmTopicValid, screenCheckEmpty, senderInWire, hm]⟩
  obtain ⟨r, hr, hres⟩ := native_wire_screen_refines wireTopicValid rfTopicValid screenCheckEmpty
    topicModeEmpty agrTopicValid frmTopicValid .idle none none hwf frameOfTopicValid hsc
  rw [hrust] at hr
  simp only [ok.injEq] at hr
  subst hr
  obtain ⟨_, _, _, hloan⟩ := hres
  exact ⟨hm, hloan, hrust⟩

/-- Protected mismatched encoding-ID witness (`0xffff` on `0xf000` route):
both live `Native.borrow` and Rust `NativeWire::screen` refuse with `Unprotected`, and an
unscreened `AdmittedArrival` is unconditionally refused by both `issue_plain` and `issue_protected`. -/
def rfTopicMismatch : view.ArrivalFrame := { rfTopicValid with encoding_id := 65535#u16 }
def frmTopicMismatch : Frame :=
  { frmTopicValid with packet := { frmTopicValid.packet with encoding := 65535 } }
noncomputable def arrivalTopicUnscreened : arrival.AdmittedArrival :=
  { arrivalTopicScreened with screened := false }

private theorem screen_topicMismatch_err :
    layout.NativeWire.impl.screen wireTopicValid rfTopicMismatch screenCheckTopicValid =
      ok (.Err .Unprotected) := by
  unfold layout.NativeWire.impl.screen
  rw [wireTopicValid_profile]
  simp only [screenCheckTopicValid, wire_is_declared_sender_eq, wireTopicValid_senders,
    List.map_cons, List.map_nil, List.mem_singleton, decide_true, ↓reduceIte, bind_ok,
    profile.NativeProfile.impl.event_ok, lease.WaitPolicy.impl.advance, lease.WaitPolicy.impl.is_live,
    rfTopicMismatch, rfTopicValid, rf0, uncurry_apply_pair, wireTopicValid_enc]
  simp

theorem protected_mismatched_encoding_refused_w :
    (Native.borrow topicModeValid agrTopicValid frmTopicMismatch .idle).loan = none ∧
    layout.NativeWire.impl.screen wireTopicValid rfTopicMismatch screenCheckTopicValid =
      ok (.Err .Unprotected) ∧
    (∀ sa, layout.NativeWire.impl.screen wireTopicValid rfTopicMismatch screenCheckTopicValid ≠ ok (.Ok sa)) ∧
    lease.NativeLease.impl.issue_plain arrivalTopicUnscreened = ok (.Err .Unscreened) ∧
    lease.NativeLease.impl.issue_protected arrivalTopicUnscreened = ok (.Err .Unscreened) := by
  have hfm : FrameOf rfTopicMismatch frmTopicMismatch :=
    ⟨rfl, rfl, rfl, rfl, topicBytes_len, rfl, rfl, rfl⟩
  have hsc : ScreenCheckOf wireTopicValid screenCheckTopicValid topicModeValid frmTopicMismatch .idle none none := by
    refine ⟨rfl, ?_⟩
    simp only [topicModeValid, topicTableValid, topicPlanValid, topicRelValid, topicSenderValid,
      frmTopicMismatch, frmTopicValid, screenCheckTopicValid, senderInWire, wireTopicValid_senders,
      List.map_cons, List.map_nil, List.mem_singleton, decide_true]
    decide
  obtain ⟨r, hr, hres⟩ := native_wire_screen_refines wireTopicValid rfTopicMismatch screenCheckTopicValid
    topicModeValid agrTopicValid frmTopicMismatch .idle none none wireOfTopicValid hfm hsc
  rw [screen_topicMismatch_err] at hr
  simp only [ok.injEq] at hr
  subst hr
  obtain ⟨_, _, _, hloan⟩ := hres
  have hprot : headerOf wireTopicValid.route_profile ≠ 0 := by
    simp [wireTopicValid_profile, headerOf]
  have hne : ∀ sa, layout.NativeWire.impl.screen wireTopicValid rfTopicMismatch screenCheckTopicValid ≠ ok (.Ok sa) :=
    fun sa => native_wire_screen_protected_refuses_mismatch wireTopicValid rfTopicMismatch screenCheckTopicValid sa
      hprot (.inr (by rw [wireTopicValid_enc]; decide))
  have hun : lease.NativeLease.impl.issue_plain arrivalTopicUnscreened = ok (.Err .Unscreened) :=
    native_lease_issue_unscreened arrivalTopicUnscreened rfl
  have hunP : lease.NativeLease.impl.issue_protected arrivalTopicUnscreened = ok (.Err .Unscreened) :=
    native_lease_issue_protected_unscreened arrivalTopicUnscreened rfl
  exact ⟨hloan, screen_topicMismatch_err, hne, hun, hunP⟩

/-! ## Protected `Response` correlation and issuance witness -/

def respKeyValid : RouteKey :=
  { kind := .response, resource := 0x0001, sink := some ⟨"", 2, 2, 1, 0⟩, locality := .explicitNone }

def respSenderValid : RawSource := ⟨"", 1, 1, 1, 0x0001⟩

def respRelValid : Relation :=
  { role := "srv", sender := respSenderValid, key := respKeyValid, configured := .unconfigured }

def respPlanValid : Plan :=
  { key := respKeyValid, senders := [respRelValid], configured := .unconfigured }

def respTenure0 : Rpc.Tenure := ⟨1, 7, 1⟩

def respClient0 : Rpc.Client :=
  { plan := respPlanValid, tenure := respTenure0, clientID := 42, sent := ⟨1, 1⟩, deadline := 100,
    openCall := true, claimed := false }

def respReplyExp0 : up_wire_e2e.response.ReplyExpectation :=
  { client_id := { raw := 42#u32 },
    sent_stamp := { incarnation := { raw := 1#u128 }, counter := { raw := 1#u64 } },
    outer_commstatus := { raw := 1#i32 } }

def pendingCall0 : arrival.PendingCall :=
  { tenure := { method := 1#u32, request_id := 7#u64, generation := 1#u64 },
    route_method := 1#u32, state := .Open, deadline := 100#u64, reply := respReplyExp0 }

def respScreen0 : arrival.ResponseScreen :=
  { call := pendingCall0, observed := pendingCall0.tenure, response_created := none, response_ttl := none }

theorem screen_check_response_w :
    type_of% (screen_check_response_refines .Idle { raw := 1#u32 } respScreen0) :=
  screen_check_response_refines .Idle { raw := 1#u32 } respScreen0

theorem pending_call_correlates_w :
    arrival.PendingCall.impl.correlates pendingCall0 pendingCall0.tenure = ok true := by
  have hpc : PendingCallOf pendingCall0 respClient0
      { bytes := [], sender := respSenderValid, status := some 1, encoding := 61440, present := true } :=
    ⟨rfl, rfl, rfl, ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩, rfl, rfl, rfl, by decide⟩
  obtain ⟨b, hb, hbeq⟩ := Headline.pending_call_correlates_refines pendingCall0 pendingCall0.tenure
    respClient0 respTenure0 _ hpc rfl
  have hc : (Rpc.correlate respClient0 respTenure0).isSome = true := by decide
  rw [hb, hbeq, hc]

/-- Valid protected Response route key (`sink = none`, method `0x0001`). -/
def respKeyVal : RouteKey :=
  { kind := .response, resource := 0x0001, sink := none, locality := .explicitNone }

def respRelVal : Relation :=
  { role := "srv", sender := respSenderValid, key := respKeyVal, configured := .unconfigured }

def respPlanVal : Plan :=
  { key := respKeyVal, senders := [respRelVal], configured := .unconfigured }

def respClientVal : Rpc.Client :=
  { plan := respPlanVal, tenure := respTenure0, clientID := 42, sent := ⟨1, 1⟩, deadline := 100,
    openCall := true, claimed := false }

def respModeValid : Mode := .reply respClientVal respTenure0

def agrRespValid : Agreement := agrTopicValid

private theorem respTuple_isSome : (tuple respKeyVal respSenderValid).isSome = true := by decide

def respTupleBytes : Bytes := (tuple respKeyVal respSenderValid).get respTuple_isSome

private theorem tuple_respValid : tuple respKeyVal respSenderValid = some respTupleBytes := by
  simp [respTupleBytes]

/-- Derived canonical E2E Data-ID for `(respKeyVal, respSenderValid)` without unfolding SHA-256. -/
def respDataID : Nat := readBE ((sha256 respTupleBytes).take 4)

private theorem respDataID_lt : respDataID < 256 ^ 4 := by
  have h1 := readBE_lt ((sha256 respTupleBytes).take 4)
  have h2 : ((sha256 respTupleBytes).take 4).length ≤ 4 := List.length_take_le _ _
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)

def respDataIdRust : up_wire_e2e.data_id.DataId :=
  { raw := UScalar.ofNatCore respDataID (by
      have := respDataID_lt
      change respDataID < 2 ^ 32; omega) }

private theorem respDataIdRust_val : respDataIdRust.raw.val = respDataID := by
  simp [respDataIdRust, UScalar.ofNatCore_val_eq]

def respDeclaredSlice : Slice up_wire_e2e.data_id.DataId :=
  Slice.from [respDataIdRust] (by scalar_tac)

def setupRespValid : layout.WireSetup :=
  { setupTopicValid with
    route := .Response,
    declared_senders := respDeclaredSlice }

theorem setupOfRespValid : SetupOf .v1 setupRespValid respModeValid agrRespValid := by
  refine ⟨ceiling_v1.symm, ⟨respClientVal, respTenure0, rfl⟩, layoutOf0,
    ⟨fun _ => rfl, fun _ => rfl⟩, rfl, registryOf_singleton 61440#u16, rfl, rfl,
    ?_, by decide, spansOfTopicValid, fun _ => by simp [setupRespValid, respDeclaredSlice], rfl, rfl⟩
  simp [setupRespValid, setupTopicValid, setup0, accessEv0, path0, prep0, u64_max_eq]

private theorem deriveID_respValid : deriveID respKeyVal respSenderValid = some respDataID := by
  simp [deriveID, tuple_respValid, respDataID]

private theorem validate_respPlanVal : validate respPlanVal = .ok [respDataID] := by
  have h1 : respPlanVal.key.locality ≠ .missing := by decide
  have h2 : (context respPlanVal.key.locality).isNone = false := by decide
  have h3 : validRouteKey respPlanVal.key = true := by decide
  have h4 : respPlanVal.key.sink.any (fun dest => dest.authority.isEmpty) = false := by decide
  have h5 : checkRelation respPlanVal respRelVal = .ok respDataID := by
    unfold checkRelation
    have hr1 : ({ respRelVal.key with locality := respPlanVal.key.locality } = respPlanVal.key) := rfl
    have hr2 : respRelVal.key.locality ≠ .missing := by decide
    have hr3 : context respRelVal.key.locality = some "" := rfl
    have hr4 : context respPlanVal.key.locality = some "" := rfl
    have hr5 : required respPlanVal.key respRelVal.sender = true := by decide
    have hr6 : authorityAgreement respPlanVal.configured respPlanVal.key.locality = .ok true := by decide
    have hr7 : authorityAgreement respRelVal.configured respRelVal.key.locality = .ok true := by decide
    have hr8 : (if respPlanVal.key.kind == .request then (respPlanVal.key.sink.map RawSource.resource).getD 0
        else respRelVal.sender.resource) = (respPlanVal.key.resource : Int) := by decide
    have hdrv : deriveID respRelVal.key respRelVal.sender = some respDataID := deriveID_respValid
    simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hdrv,
      ↓reduceIte, Pure.pure, Except.pure, ne_eq, not_true_eq_false]
  unfold validate
  simp only [h1, h2, h3, h4, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
  unfold collectIDs
  have h5' : checkRelation respPlanVal respRelVal = .ok respDataID := h5
  change (do
    let n ← checkRelation respPlanVal respRelVal
    if respRelVal.sender ∈ ([] : List RawSource) then
      throw (Issue.mk respPlanVal.key respRelVal.role (some respRelVal.sender) .duplicateSender [respRelVal.sender])
    if n ∈ ([] : List Nat) then
      throw (Issue.mk respPlanVal.key respRelVal.role (some respRelVal.sender) .collision [respRelVal.sender])
    collectIDs respPlanVal (respRelVal.sender :: []) (n :: []) []) = .ok [respDataID]
  simp only [h5', List.not_mem_nil, ↓reduceIte, collectIDs, List.reverse_singleton,
    Bind.bind, Except.bind]

private theorem bindSource_respValid :
    bindSource respPlanVal respSenderValid = .bound ⟨respDataID, [respDataID]⟩ := by
  have hm : member respPlanVal respSenderValid = true := by decide
  have hc : configureRoute respPlanVal = some [respDataID] := by
    unfold configureRoute enable
    split
    · rename_i why heq; rw [validate_respPlanVal] at heq; cases heq
    · rename_i ids heq
      rw [validate_respPlanVal] at heq
      cases heq; rfl
  have hdrv : deriveID respPlanVal.key respSenderValid = some respDataID := deriveID_respValid
  simp only [bindSource, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc, hdrv]

/-- 40-byte Profile 1 Response header front (`[0,40)`) for a 56-byte Value reply matching
`respClientVal` (`clientID = 42`, `stamp = ⟨1, 1⟩`, `result = 0`, `status = 0`, `refusal = 0`). -/
def respFront : Bytes :=
  writeBE 4 respDataID ++ writeBE 4 56 ++ writeBE 6 1 ++ writeBE 10 1 ++
    writeBE 4 42 ++ [3, 0, 0, 0, 0] ++ List.replicate 7 0

def respPayload : Bytes := List.replicate 8 0
def respCrcVal : Nat := (crc (respFront ++ respPayload)).toNat
def respBytes : Bytes := respFront ++ writeBE 8 respCrcVal ++ respPayload

private theorem respFront_len : respFront.length = 40 := by
  simp [respFront, writeBE_length]

private theorem respBytes_len : respBytes.length = 56 := by
  simp [respBytes, respFront_len, writeBE_length, respPayload]

private theorem respBytes_take40 : respBytes.take 40 = respFront := by
  simp [respBytes, respFront_len]

private theorem respBytes_field0 : E2E.field respBytes 0 4 = respDataID := by
  have hl : (writeBE 4 respDataID).length = 4 := writeBE_length 4 respDataID
  have hslice : (respBytes.drop 0).take 4 = writeBE 4 respDataID := by
    simp [respBytes, respFront, List.append_assoc, hl]
  rw [E2E.field, hslice]
  exact readBE_writeBE 4 respDataID respDataID_lt

private theorem respBytes_field4 : E2E.field respBytes 4 4 = 56 := by
  have hl0 : (writeBE 4 respDataID).length = 4 := writeBE_length 4 respDataID
  have hl4 : (writeBE 4 56).length = 4 := writeBE_length 4 56
  have hslice : (respBytes.drop 4).take 4 = writeBE 4 56 := by
    simp [respBytes, respFront, List.append_assoc, hl0, hl4]
  rw [E2E.field, hslice]
  exact readBE_writeBE 4 56 (by norm_num)

private theorem respBytes_field8 : E2E.field respBytes 8 6 = 1 := by
  have hpre : (writeBE 4 respDataID ++ writeBE 4 56).length = 8 := by simp [writeBE_length]
  have hl8 : (writeBE 6 1).length = 6 := writeBE_length 6 1
  have hassoc : respBytes = (writeBE 4 respDataID ++ writeBE 4 56) ++ (writeBE 6 1 ++
      (writeBE 10 1 ++ (writeBE 4 42 ++ ([3, 0, 0, 0, 0] ++
        (List.replicate 7 0 ++ (writeBE 8 respCrcVal ++ respPayload)))))) := by
    simp [respBytes, respFront, List.append_assoc]
  have hdrop : respBytes.drop 8 = writeBE 6 1 ++ (writeBE 10 1 ++ (writeBE 4 42 ++
      ([3, 0, 0, 0, 0] ++ (List.replicate 7 0 ++ (writeBE 8 respCrcVal ++ respPayload))))) := by
    rw [hassoc, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
  rw [E2E.field, hdrop, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  exact readBE_writeBE 6 1 (by norm_num)

private theorem respBytes_field14 : E2E.field respBytes 14 10 = 1 := by
  have hpre : (writeBE 4 respDataID ++ writeBE 4 56 ++ writeBE 6 1).length = 14 := by
    simp [writeBE_length]
  have hl14 : (writeBE 10 1).length = 10 := writeBE_length 10 1
  have hassoc : respBytes = (writeBE 4 respDataID ++ writeBE 4 56 ++ writeBE 6 1) ++
      (writeBE 10 1 ++ (writeBE 4 42 ++ ([3, 0, 0, 0, 0] ++
        (List.replicate 7 0 ++ (writeBE 8 respCrcVal ++ respPayload))))) := by
    simp [respBytes, respFront, List.append_assoc]
  have hdrop : respBytes.drop 14 = writeBE 10 1 ++ (writeBE 4 42 ++ ([3, 0, 0, 0, 0] ++
      (List.replicate 7 0 ++ (writeBE 8 respCrcVal ++ respPayload)))) := by
    rw [hassoc, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
  rw [E2E.field, hdrop, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  exact readBE_writeBE 10 1 (by norm_num)

private theorem respBytes_field24 : E2E.field respBytes 24 4 = 42 := by
  have hpre : (writeBE 4 respDataID ++ writeBE 4 56 ++ writeBE 6 1 ++ writeBE 10 1).length = 24 := by
    simp [writeBE_length]
  have hl24 : (writeBE 4 42).length = 4 := writeBE_length 4 42
  have hassoc : respBytes = (writeBE 4 respDataID ++ writeBE 4 56 ++ writeBE 6 1 ++ writeBE 10 1) ++
      (writeBE 4 42 ++ ([3, 0, 0, 0, 0] ++ (List.replicate 7 0 ++ (writeBE 8 respCrcVal ++ respPayload)))) := by
    simp [respBytes, respFront, List.append_assoc]
  have hdrop : respBytes.drop 24 = writeBE 4 42 ++ ([3, 0, 0, 0, 0] ++
      (List.replicate 7 0 ++ (writeBE 8 respCrcVal ++ respPayload))) := by
    rw [hassoc, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
  rw [E2E.field, hdrop, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  exact readBE_writeBE 4 42 (by norm_num)

private theorem respBytes_drop28 :
    respBytes.drop 28 = [3, 0, 0, 0, 0] ++ List.replicate 7 0 ++ writeBE 8 respCrcVal ++ respPayload := by
  have hpre : (writeBE 4 respDataID ++ writeBE 4 56 ++ writeBE 6 1 ++ writeBE 10 1 ++ writeBE 4 42).length = 28 := by
    simp [writeBE_length]
  have hassoc : respBytes = (writeBE 4 respDataID ++ writeBE 4 56 ++ writeBE 6 1 ++ writeBE 10 1 ++ writeBE 4 42) ++
      ([3, 0, 0, 0, 0] ++ List.replicate 7 0 ++ writeBE 8 respCrcVal ++ respPayload) := by
    simp [respBytes, respFront, List.append_assoc]
  rw [hassoc, ← hpre, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]

private theorem respBytes_field28 : E2E.field respBytes 28 1 = 3 := by
  rw [E2E.field, respBytes_drop28]; decide

private theorem respBytes_field29 : E2E.field respBytes 29 1 = 0 := by
  rw [E2E.field, show respBytes.drop 29 = (respBytes.drop 28).drop 1 by simp [List.drop_drop],
    respBytes_drop28]
  decide

private theorem respBytes_field30 : E2E.field respBytes 30 2 = 0 := by
  rw [E2E.field, show respBytes.drop 30 = (respBytes.drop 28).drop 2 by simp [List.drop_drop],
    respBytes_drop28]
  decide

private theorem respBytes_field32 : E2E.field respBytes 32 1 = 0 := by
  rw [E2E.field, show respBytes.drop 32 = (respBytes.drop 28).drop 4 by simp [List.drop_drop],
    respBytes_drop28]
  decide

private theorem respBytes_field33 : E2E.field respBytes 33 7 = 0 := by
  rw [E2E.field, show respBytes.drop 33 = (respBytes.drop 28).drop 5 by simp [List.drop_drop],
    respBytes_drop28]
  decide

private theorem respBytes_stored : stored .response respBytes = respCrcVal := by
  have hcrc_lt : respCrcVal < 256 ^ 8 := by
    have := (crc (respFront ++ respPayload)).isLt
    change (crc (respFront ++ respPayload)).toNat < 256 ^ 8
    omega
  have hl8 : (writeBE 8 respCrcVal).length = 8 := writeBE_length 8 respCrcVal
  have hslice : (respBytes.drop 40).take 8 = writeBE 8 respCrcVal := by
    simp [respBytes, List.append_assoc, respFront_len, hl8]
  simp only [stored, headerSize, E2E.field, hslice]
  exact readBE_writeBE 8 respCrcVal hcrc_lt

private theorem respBytes_meaningful : meaningful agrRespValid 48 respBytes = respPayload := by
  have hfront48 : (respFront ++ writeBE 8 respCrcVal).length = 48 := by
    simp [respFront_len, writeBE_length]
  have hdrop : respBytes.drop 48 = respPayload := by
    unfold respBytes
    rw [← hfront48, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
  have hoff : offset agrRespValid 48 = 48 := by decide
  unfold meaningful
  rw [hoff]
  change (List.flatMap (fun (s : Span) => (respBytes.drop (48 + s.offset)).take s.size) [⟨0, 8⟩]) = respPayload
  simp [hdrop, respPayload]

private theorem respBytes_integrity :
    integrity .response respBytes (meaningful agrRespValid 48 respBytes) true = true := by
  simp [integrity, headerSize, methodOK, responseTuple, respBytes_len, respBytes_field4,
    respBytes_field28, respBytes_field29, respBytes_field30, respBytes_field32, respBytes_field33,
    respBytes_take40, respBytes_meaningful, respBytes_stored, respCrcVal]

/-- Valid 56-byte protected Response Value arrival frame matching `respClientVal`. -/
def frmRespValid : Frame :=
  { packet := { bytes := respBytes, sender := respSenderValid, status := some 0,
                encoding := 61440, present := true },
    base := 256, capacity := 64, writer := some writer0, generation := 0, initialized := 56,
    exclusive := true, records := .owned }

def rfRespValid : view.ArrivalFrame :=
  { rf0 with payload_len := 56#u64, initialized := 56#u64, encoding_id := 61440#u16 }

def respSliceValid : Slice U8 :=
  Slice.from (respBytes.map fun b => (⟨b⟩ : U8)) (by
    rw [List.length_map, respBytes_len]
    simp only [Usize.max, Usize.numBits]
    rcases System.Platform.numBits_eq with h | h <;> simp [h])

private theorem oct_respSliceValid : oct respSliceValid = respBytes := by
  simp [oct, respSliceValid, List.map_map, Function.comp_def]

theorem setup_agrRespValid : setup agrRespValid 48 = none := by
  have hfl : flatten [] 0 agrRespValid.expected.size agrRespValid.expected.layout =
      some [⟨[], .u8, ⟨0, 8⟩⟩] := by decide
  have hcomp : completeFor .v1 agrRespValid ⟨ident0, 61440, [⟨0, 8⟩], "e2e-native-v1"⟩
      [⟨[], .u8, ⟨0, 8⟩⟩] = true := by
    simp (disch := decide) only [completeFor, readable, positions, List.mergeSort_eq_self,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, agrRespValid, agrTopicValid, agr0, ident0]
    decide
  unfold setup setupFor
  have h1 : supportedHeader 48 = true := by decide
  have h2 : ¬(agrRespValid.expected ≠ agrRespValid.built ∨ agrRespValid.expected.alignment = 0) := by decide
  have h3 : ¬((48 = 0 ∧ ¬(0xf000 ≤ agrRespValid.encoding ∧ agrRespValid.encoding ≤ 0xfffe ∨
      agrRespValid.encoding = 0)) ∨ (48 ≠ 0 ∧ (¬agrRespValid.deployment.valid ∨
      agrRespValid.deployment.native ≠ some agrRespValid.encoding))) := by decide
  have h4 : ¬(48 ≠ 0 ∧ extent agrRespValid 48 > Native.NativeProfile.v1.ceiling) := by decide
  have h5 : eligiblePath agrRespValid 48 = true := by decide
  have h6 : agrRespValid.expected.structured = true := by decide
  simp only [h1, h2, h3, h4, h5, h6, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hfl]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  have hrel : agrRespValid.release = some ⟨ident0, 61440, [⟨0, 8⟩], "e2e-native-v1"⟩ := rfl
  rw [hrel]
  simp [hcomp]

theorem verifyReplyWire_respValid :
    (Native.verifyReplyWire respClientVal agrRespValid frmRespValid.packet).outcome =
      .ok .responseValue := by
  have hm : member respClientVal.plan frmRespValid.packet.sender = true := by decide
  have hsel : selectResponse (extent agrRespValid 48) frmRespValid.packet.bytes = some .value := by
    unfold selectResponse
    have hext : extent agrRespValid 48 = 56 := by decide
    simp [frmRespValid, respBytes_len, hext]
  have hrow : decide (Branch.value = Branch.value ↔ E2E.field frmRespValid.packet.bytes 29 1 = 0) = true := by
    simp [frmRespValid, respBytes_field29]
  have hint : integrity .response frmRespValid.packet.bytes
      (meaningful agrRespValid 48 frmRespValid.packet.bytes) true = true := respBytes_integrity
  have hbs : bindSource respClientVal.plan frmRespValid.packet.sender =
      .bound ⟨respDataID, [respDataID]⟩ := bindSource_respValid
  have hf0 : E2E.field frmRespValid.packet.bytes 0 4 = respDataID := respBytes_field0
  have hcl : classifyID ⟨respDataID, [respDataID]⟩ respDataID = none := by simp [classifyID]
  have hstamp : E2E.stamp frmRespValid.packet.bytes = respClientVal.sent := by
    simp [E2E.stamp, frmRespValid, respBytes_field8, respBytes_field14, respClientVal]
  have hecho : Rpc.checkEcho ⟨respClientVal.clientID, respClientVal.sent, frmRespValid.packet.outer⟩
      frmRespValid.packet.bytes = none := by
    unfold Rpc.checkEcho
    have h24 : E2E.field frmRespValid.packet.bytes 24 4 = respClientVal.clientID := by
      simpa [frmRespValid, respClientVal] using respBytes_field24
    have h30 : (E2E.field frmRespValid.packet.bytes 30 2 : Int) = frmRespValid.packet.outer := by
      simp [frmRespValid, respBytes_field30, Rpc.Packet.outer]
    simp [h24, hstamp, h30]
  unfold Native.verifyReplyWire
  simp only [Id.run, Pure.pure]
  rw [hm]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hsel]
  dsimp only
  rw [hrow]
  simp only [↓reduceIte]
  rw [hint]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hbs]
  dsimp only
  rw [hf0, hcl]
  dsimp only
  rw [hecho]
  dsimp only
  change ({ outcome := Except.ok (match E2E.field frmRespValid.packet.bytes 29 1 with
    | 0 => Shape.responseValue | 1 => .failed | 2 => .finalControl | _ => .advisoryControl) } : Report).outcome =
    .ok .responseValue
  simp only [frmRespValid, respBytes_field29]

theorem setupRespValid_ok :
    ∃ w, layout.NativeWire.impl.setup setupRespValid = ok (.Ok w) ∧
      WireOf w respModeValid agrRespValid ∧ w.writer = setupRespValid.writer ∧
      (∃ rel, agrRespValid.release = some rel ∧
        SpansShifted (coveredSpansOf w) (offset agrRespValid (header respModeValid) - header respModeValid) rel.spans) ∧
      declaredSendersOf w = [respDataIdRust] := by
  obtain ⟨r, hr, h, _⟩ := native_wire_setup_refines .v1 setupRespValid respModeValid agrRespValid setupOfRespValid
  cases r with
  | Ok w =>
    obtain ⟨_, hw, hwr, _, hprot⟩ := h
    obtain ⟨hsp, hds⟩ := hprot (by decide)
    exact ⟨w, hr, hw, hwr, hsp, by simpa [setupRespValid, respDeclaredSlice] using hds⟩
  | Err e =>
    obtain ⟨issue, hsome, _⟩ := h
    exact absurd (setup_agrRespValid.symm.trans hsome) (by intro hc; cases hc)

noncomputable def wireRespValid : layout.NativeWire := Classical.choose setupRespValid_ok

theorem wireRespValid_setup :
    layout.NativeWire.impl.setup setupRespValid = ok (.Ok wireRespValid) :=
  (Classical.choose_spec setupRespValid_ok).1

theorem wireOfRespValid : WireOf wireRespValid respModeValid agrRespValid :=
  (Classical.choose_spec setupRespValid_ok).2.1

theorem wireRespValid_writer : wireRespValid.writer = writerReq0 :=
  (Classical.choose_spec setupRespValid_ok).2.2.1

theorem wireRespValid_senders : declaredSendersOf wireRespValid = [respDataIdRust] :=
  (Classical.choose_spec setupRespValid_ok).2.2.2.2

theorem wireProtectedOfRespValid : WireProtectedOf wireRespValid respModeValid agrRespValid := by
  obtain ⟨rel, hrel, hsh⟩ := (Classical.choose_spec setupRespValid_ok).2.2.2.1
  refine ⟨wireOfRespValid, by decide, rel, hrel, ?_, hsh⟩
  cases hrel; decide

theorem writerOfRespValid :
    WriterOf wireRespValid.writer.fingerprint agrRespValid rfRespValid.writer frmRespValid.writer := by
  rw [wireRespValid_writer]; exact writerOf0

theorem frameOfRespValid : FrameOf rfRespValid frmRespValid :=
  ⟨rfl, rfl, rfl, rfl, respBytes_len, rfl, rfl, rfl⟩

theorem rangeSafeRespValid : RangeSafe agrRespValid frmRespValid := by
  refine ⟨?_, ?_⟩ <;> simp [agrRespValid, agrTopicValid, agr0, frmRespValid, u64_max_eq]

private theorem wireRespValid_profile : wireRespValid.route_profile = .Response := by
  have hp := wireOfRespValid.1
  cases h : wireRespValid.route_profile <;> simp [h, ProfileOf, respModeValid] at hp ⊢

private theorem wireRespValid_enc : wireRespValid.encoding_raw = 61440#u16 :=
  (native_wire_setup_protected_private_range setupRespValid wireRespValid (by decide) wireRespValid_setup).2.2.2.1

def respReplyExpVal : up_wire_e2e.response.ReplyExpectation :=
  { respReplyExp0 with outer_commstatus := { raw := 0#i32 } }

def pendingCallVal : arrival.PendingCall :=
  { pendingCall0 with reply := respReplyExpVal }

def respScreenVal : arrival.ResponseScreen :=
  { call := pendingCallVal, observed := pendingCallVal.tenure, response_created := none, response_ttl := none }

def waitRespVal : lease.WaitPolicy :=
  .Bounded { limit := 100#u64, observed := some 50#u64 } (some { limit := 100#u64, observed := some 50#u64 })

def screenCheckRespValid : arrival.ScreenCheck :=
  { wait := waitRespVal, sender := some respDataIdRust, response := some respScreenVal }

theorem screenCheckOfRespValid :
    ScreenCheckOf wireRespValid screenCheckRespValid respModeValid frmRespValid (absWait waitRespVal) none none := by
  refine ⟨rfl, ?_, ⟨rfl, rfl, rfl, ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩, rfl, rfl, rfl, by decide⟩, rfl, rfl, rfl⟩
  simp only [respClientVal, respPlanVal, respRelVal, respSenderValid,
    frmRespValid, screenCheckRespValid, senderInWire, wireRespValid_senders, List.map_cons,
    List.map_nil, List.mem_singleton, decide_true]
  decide

private theorem screen_respValid_ok :
    layout.NativeWire.impl.screen wireRespValid rfRespValid screenCheckRespValid =
      ok (.Ok ⟨wireRespValid, rfRespValid, some respDataIdRust, some respReplyExpVal⟩) := by
  unfold layout.NativeWire.impl.screen
  rw [wireRespValid_profile]
  simp only [screenCheckRespValid, respScreenVal, pendingCallVal, pendingCall0,
    arrival.PendingCall.impl.correlates, wire_is_declared_sender_eq, wireRespValid_senders,
    List.map_cons, List.map_nil, List.mem_singleton, decide_true, ↓reduceIte, bind_ok,
    lease.WaitPolicy.impl.wall_reading, waitRespVal,
    profile.NativeProfile.impl.event_ok,
    lease.DeadlineBound.impl.is_timely, rfRespValid, rf0, uncurry_apply_pair, wireRespValid_enc]
  simp

private theorem preflight_respValid :
    Native.preflight respModeValid agrRespValid frmRespValid = .ok .value := by
  have hpre : Native.precopy respModeValid agrRespValid frmRespValid = .ok .value := by
    have hhdr : header respModeValid = 48 := rfl
    have hst : storageOK agrRespValid frmRespValid = true := by
      simp [storageOK, frmRespValid, respBytes_len]
    have hpm : permitted agrRespValid.path agrRespValid frmRespValid = true := by
      simp [permitted, agrRespValid, agrTopicValid, agr0, ident0, frmRespValid, respBytes_len]
    have hadm : admittedExtent respModeValid agrRespValid frmRespValid.packet.bytes.length = some .value := by
      rw [show frmRespValid.packet.bytes.length = 56 from respBytes_len]; decide
    have hvi : valueIdentity respModeValid agrRespValid frmRespValid = .ok () := by
      simp [valueIdentity, matchesWriter, judgedAddress, offset, header, respModeValid,
        agrRespValid, agrTopicValid, agr0, ident0, frmRespValid, writer0, Pure.pure, Except.pure]
    unfold Native.precopy
    rw [hhdr, setup_agrRespValid]
    simp [hst, hpm, hadm, hvi, Bind.bind, Except.bind, Pure.pure, Except.pure]
  unfold Native.preflight
  rw [hpre]
  rfl

private theorem screenedSpec_respValid :
    ScreenedSpec respModeValid agrRespValid frmRespValid (absWait waitRespVal) none none := by
  have hcor : (Rpc.correlate respClientVal respTenure0).isSome = true := by decide
  have hm : member respClientVal.plan frmRespValid.packet.sender = true := by decide
  have htv : Rpc.timeVerdict respClientVal.deadline
      ⟨wallReading (absWait waitRespVal), none, none, eventOK respModeValid (absWait waitRespVal)⟩ = .onTime := by
    decide
  have hq : Rpc.screen respClientVal.plan frmRespValid.packet.sender
      (fun _ => eventOK respModeValid (absWait waitRespVal))
      (fun _ => frmRespValid.packet.present && frmRespValid.packet.encoding == agrRespValid.encoding)
      (fun _ => ()) = .checked () := by
    unfold Rpc.screen
    rw [hm]
    rfl
  exact ⟨.inr ⟨respClientVal.plan, _, hq⟩, hcor, hm, htv, rfl, rfl⟩

/-- Concrete non-vacuity witness directly applying `native_lease_issue_protected_response_refines`
to a screened 56-byte protected Response Value arrival and yielding a live `ProtectedLease`. -/
noncomputable def arrivalRespScreened : arrival.AdmittedArrival :=
  { wire := wireRespValid, image := respSliceValid, branch := .Value, lease_key := key0,
    screened := true, expected_sender := some respDataIdRust, reply := some respReplyExpVal }

theorem native_lease_issue_protected_response_w :
    ∃ (pl : lease.ProtectedLease) (v : View respModeValid agrRespValid frmRespValid) (l : Lease),
      lease.NativeLease.impl.issue_protected arrivalRespScreened = ok (.Ok pl) ∧
      pl.verified.frame_octets = respSliceValid ∧
      pl.verified.covered_spans.val = coveredSpansOf wireRespValid ∧
      pl.lease.holder = .Held ∧
      (Native.verifyReplyWire respClientVal agrRespValid frmRespValid.packet).outcome = .ok .responseValue ∧
      (Native.borrow respModeValid agrRespValid frmRespValid (absWait waitRespVal)).loan = some (v, l) ∧
      LeaseOf pl.lease l ∧ l.bytes = respBytes ∧ l.path = agrRespValid.path := by
  have harr : ArrivalOf arrivalRespScreened respModeValid agrRespValid frmRespValid :=
    ⟨by decide, wireOfRespValid.2.1, wireOfRespValid.1, by
      dsimp only [arrivalRespScreened]; rw [oct_respSliceValid]; exact respBytes_len.symm⟩
  have hcarry : ScreenedCarry wireRespValid (some respDataIdRust) (some respReplyExpVal)
      respModeValid frmRespValid :=
    ⟨respDataIdRust, respReplyExpVal, rfl, by simp [wireRespValid_senders], rfl, rfl, rfl, by decide⟩
  have hnum : ∀ d, arrivalRespScreened.expected_sender = some d →
      WireNumbersOf wireRespValid d respClientVal.plan frmRespValid.packet.sender := by
    intro d hd
    simp only [arrivalRespScreened, Option.some.injEq] at hd
    subst hd
    exact ⟨⟨respDataID, [respDataID]⟩, bindSource_respValid, respDataIdRust_val.symm,
      by simp [wireRespValid_senders, respDataIdRust_val]⟩
  obtain ⟨r, hr, hres⟩ :=
    native_lease_issue_protected_response_refines arrivalRespScreened respClientVal respTenure0
      agrRespValid frmRespValid (absWait waitRespVal) none none
      wireProtectedOfRespValid harr oct_respSliceValid preflight_respValid rfl
      screenedSpec_respValid hcarry hnum
  cases r with
  | Ok pl =>
    obtain ⟨hfo, hcs, hheld, hvrw, v, l, hloan, hlof, hlb, hlp⟩ := hres
    exact ⟨pl, v, l, hr, hfo, hcs, hheld, hvrw, hloan, hlof, by rw [← oct_respSliceValid]; exact hlb, hlp⟩
  | Err e =>
    cases e with
    | NonValueResponse outcome =>
      obtain ⟨_, hne, hvrw, _⟩ := hres
      rw [verifyReplyWire_respValid] at hvrw
      cases outcome <;> simp [outcomeShape] at hvrw
      exact absurd rfl hne
    | _ =>
      obtain ⟨_, _, hvrw, _⟩ := hres
      rw [verifyReplyWire_respValid] at hvrw
      cases hvrw

/-- End-to-end protected Response borrowing witness: `screen` -> `preflight` -> `plain_image = none` ->
`issue_protected = Ok pl`, refining live `Native.verifyReplyWire` and `Native.borrow`. -/
theorem protected_borrow_response_ok_w :
    ∃ (sa : arrival.ScreenedArrival) (adm : arrival.AdmittedArrival) (pl : lease.ProtectedLease)
      (v : View respModeValid agrRespValid frmRespValid) (l : Lease),
      layout.NativeWire.impl.screen wireRespValid rfRespValid screenCheckRespValid = ok (.Ok sa) ∧
      arrival.ScreenedArrival.impl.preflight sa respSliceValid = ok (.Ok adm) ∧
      adm.image = respSliceValid ∧ adm.screened = true ∧
      arrival.AdmittedArrival.impl.plain_image adm = ok none ∧
      lease.NativeLease.impl.issue_plain adm = ok (.Err .ProtectedProfile) ∧
      lease.NativeLease.impl.issue_protected adm = ok (.Ok pl) ∧
      pl.verified.frame_octets = respSliceValid ∧
      pl.lease.holder = .Held ∧
      (Native.verifyReplyWire respClientVal agrRespValid frmRespValid.packet).outcome = .ok .responseValue ∧
      (Native.borrow respModeValid agrRespValid frmRespValid (absWait waitRespVal)).loan = some (v, l) ∧
      LeaseOf pl.lease l ∧ l.owner = .held := by
  obtain ⟨_, hout, hadm⟩ := assessWithAge_of_screened screenedSpec_respValid preflight_respValid
  change (assessWithAge respModeValid agrRespValid frmRespValid _ _ none none).outcome =
      (Native.verifyReplyWire respClientVal agrRespValid frmRespValid.packet).outcome at hout
  rw [verifyReplyWire_respValid] at hout
  have hlo := borrow_loan_of_ok hout hadm
  simp only [Shape.value, ↓reduceIte] at hlo
  obtain ⟨v, l, hloan, _, howner, _⟩ := hlo
  have hnum : ∀ d, screenCheckRespValid.sender = some d →
      d.raw.val ∈ (declaredSendersOf wireRespValid).map (·.raw.val) →
      WireNumbersOf wireRespValid d respClientVal.plan frmRespValid.packet.sender := by
    intro d hd _
    simp only [screenCheckRespValid, Option.some.injEq] at hd
    subst hd
    exact ⟨⟨respDataID, [respDataID]⟩, bindSource_respValid, respDataIdRust_val.symm,
      by simp [wireRespValid_senders, respDataIdRust_val]⟩
  obtain ⟨r_scr, hr_scr, hscr⟩ :=
    protected_borrow_pipeline_refines wireRespValid rfRespValid screenCheckRespValid respSliceValid
      respModeValid agrRespValid frmRespValid (absWait waitRespVal) none none
      wireProtectedOfRespValid setup_agrRespValid frameOfRespValid writerOfRespValid
      rangeSafeRespValid oct_respSliceValid.symm screenCheckOfRespValid hnum
  rw [screen_respValid_ok] at hr_scr
  simp only [ok.injEq] at hr_scr
  subst hr_scr
  obtain ⟨r_pre, hr_pre, hpre⟩ := hscr
  cases r_pre with
  | Err e =>
    obtain ⟨why, _, herr, _⟩ := hpre
    exact absurd (hout.symm.trans herr) (by intro h; cases h)
  | Ok adm =>
    obtain ⟨hbytes, hscreened, hplain_none, r_prot, hr_prot, hprot⟩ := hpre
    have hplain_ref : lease.NativeLease.impl.issue_plain adm = ok (.Err .ProtectedProfile) := by
      have hp : adm.wire.route_profile ≠ .Plain := by
        intro hp0
        rw [admitted_arrival_plain_image_refines, hp0] at hplain_none
        simp at hplain_none
      simpa [hscreened] using native_lease_issue_protected adm hp
    cases r_prot with
    | Ok pl =>
      obtain ⟨hfo, hheld, hvrw, v', l', hloan', hlof', _, _⟩ := hprot
      have hl_eq : l' = l := by
        change (Native.borrow respModeValid agrRespValid frmRespValid (absWait waitRespVal)).loan = _ at hloan'
        rw [hloan] at hloan'; cases hloan'; rfl
      subst l'
      exact ⟨_, adm, pl, v, l, screen_respValid_ok, hr_pre, hbytes, hscreened, hplain_none,
        hplain_ref, hr_prot, hfo, hheld, hvrw, hloan, hlof', howner⟩
    | Err e =>
      cases e with
      | NonValueResponse outcome =>
        obtain ⟨_, hne, hvrw, _⟩ := hprot
        rw [verifyReplyWire_respValid] at hvrw
        cases outcome <;> simp [outcomeShape] at hvrw
        exact absurd rfl hne
      | _ =>
        obtain ⟨_, _, hvrw, _⟩ := hprot
        rw [verifyReplyWire_respValid] at hvrw
        cases hvrw

/-! ## Derived `Clone` witnesses (`44/44`) -/

theorem data_id_clone_w : type_of% (data_id_clone { raw := 1#u32 }) :=
  data_id_clone { raw := 1#u32 }
theorem covered_span_clone_w : type_of% (covered_span_clone { offset := 0#usize, len := 8#usize }) :=
  covered_span_clone { offset := 0#usize, len := 8#usize }
theorem call_state_clone_w : type_of% (call_state_clone .Open) :=
  call_state_clone .Open
theorem call_tenure_clone_w : type_of% (call_tenure_clone pendingCall0.tenure) :=
  call_tenure_clone pendingCall0.tenure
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
