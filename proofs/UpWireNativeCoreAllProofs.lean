-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Clone
import UpWireNativeCore.Headline
import UpWireNativeCore.Witness

/-!
# Release Leaf Umbrella — `UpWireNativeCoreAllProofs`

Combines `UpWireNativeCore.Clone` (all `44/44` derived `Clone` identity proofs),
`UpWireNativeCore.Headline` (direct semantic refinement theorems against live `up-spec-lean4`
`v0.12.1` `UPProtocol.Spec.Wires.{Native,Lease,Profile,Rpc}` and
`UPProtocol.Spec.Profile.Wires.Native`), and `UpWireNativeCore.Witness` (concrete non-vacuity
witnesses for every headline theorem, derived `Clone` theorem, safety boundary,
protected setup, and protected borrowing path).
-/

/-! ## `lake comparator` solution bindings (`proofs/comparator.json`)

Each theorem below discharges the identically named frozen statement in
`proofs/contract/UpWireNativeContract.lean` directly from the proved headline modules, without
importing `UpWireNativeContract` or introducing any `sorry` into `UpWireNativeCoreAllProofs`. -/
namespace UpWireNativeContract

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native
open UpWireNativeCore

section Layout

theorem native_layout_new_refines (size alignment : U32) :
    ∃ r, layout.NativeLayout.impl.new size alignment = ok r ∧
      match r with
      | .Ok l => 0 < alignment.val ∧ (alignment.val &&& (alignment.val - 1)) = 0 ∧
          l.size_bytes = size ∧ l.alignment_bytes = alignment
      | .Err e => ¬(0 < alignment.val ∧ (alignment.val &&& (alignment.val - 1)) = 0) ∧
          absCause e = some .layout :=
  UpWireNativeCore.Headline.native_layout_new_refines size alignment

theorem native_layout_value_offset_refines (l : layout.NativeLayout) (h : U32) (a : Agreement)
    (hl : LayoutOf l a) :
    ∃ r, layout.NativeLayout.impl.value_offset l h = ok r ∧ r.val = offset a h.val :=
  UpWireNativeCore.Headline.native_layout_value_offset_refines l h a hl

theorem native_layout_extent_refines (l : layout.NativeLayout) (h : U32) (a : Agreement)
    (hl : LayoutOf l a) :
    ∃ e, layout.NativeLayout.impl.extent l h = ok e ∧
      e.offset_bytes.val = offset a h.val ∧ e.outer_bytes.val = extent a h.val :=
  UpWireNativeCore.Headline.native_layout_extent_refines l h a hl

theorem native_layout_spans_ordered_refines (l : layout.NativeLayout) (spans : Slice layout.FieldSpan)
    (a : Agreement) (hl : LayoutOf l a) :
    ∃ b, layout.NativeLayout.impl.spans_ordered l spans = ok b ∧
      b = ordered a.expected.size 0 (spans.val.map absSpan) :=
  UpWireNativeCore.Headline.native_layout_spans_ordered_refines l spans a hl

theorem extent_ceiling_try_from_u64_refines (n : U64) :
    ∃ r, layout.ExtentCeiling.impl.try_from_u64 n = ok r ∧
      match r with
      | .Ok c => c.max_octets.val = n.val ∧ ∀ s, (Native.NativeProfile.mk s n.val).ceiling = n.val
      | .Err e => 2 ^ 32 ≤ n.val ∧ absCause e = some SetupCause.extent :=
  UpWireNativeCore.Headline.extent_ceiling_try_from_u64_refines n

theorem layout_extent_exceeds_ceiling_refines (l : layout.NativeLayout) (h : U32) (a : Agreement)
    (hl : LayoutOf l a) (e : layout.LayoutExtent) (he : layout.NativeLayout.impl.extent l h = ok e)
    (c : layout.ExtentCeiling) :
    ∃ b, layout.LayoutExtent.impl.exceeds_ceiling e c = ok b ∧
      b = decide (extent a h.val > c.max_octets.val) ∧
      (c = layout.ExtentCeiling.impl.V1 → b = decide (extent a h.val > 8192)) :=
  UpWireNativeCore.Headline.layout_extent_exceeds_ceiling_refines l h a hl e he c

theorem native_wire_value_identity_refines (w : layout.NativeWire) (rf : view.ArrivalFrame) (m : Mode)
    (a : Agreement) (f : Frame) (hw : WireOf w m a) (hf : FrameOf rf f)
    (hwr : WriterOf w.writer.fingerprint a rf.writer f.writer) :
    ∃ r, layout.NativeWire.impl.value_identity w rf = ok r ∧
      (judgedAddress a f + offset a (header m) ≤ U64.max →
        ExRel (fun (u v : Unit) => u = v) r (valueIdentity m a f)) ∧
      (U64.max < judgedAddress a f + offset a (header m) →
        r = .Err .Writer ∨ r = .Err .Storage) :=
  UpWireNativeCore.Headline.native_wire_value_identity_refines w rf m a f hw hf hwr

end Layout

section SetupAndScreening

theorem native_wire_setup_refines (p : Native.NativeProfile) (q : layout.WireSetup) (m : Mode)
    (a : Agreement) (hs : SetupOf p q m a) :
    ∃ r, layout.NativeWire.impl.setup q = ok r ∧
      (match r with
        | .Ok w => setupFor p a (header m) = none ∧ WireOf w m a ∧ w.writer = q.writer ∧
            w.extent_ceiling = q.ceiling ∧
            (header m ≠ 0 →
              (∃ rel, a.release = some rel ∧
                SpansShifted (coveredSpansOf w) (offset a (header m) - header m) rel.spans) ∧
              declaredSendersOf w = q.declared_senders.val)
        | .Err e => ∃ issue, setupFor p a (header m) = some issue ∧ absCause e = some issue.cause) ∧
      (p = .v1 → match r with
        | .Ok _ => setup a (header m) = none
        | .Err e => ∃ issue, setup a (header m) = some issue ∧ absCause e = some issue.cause) :=
  UpWireNativeCore.Headline.native_wire_setup_refines p q m a hs

theorem native_wire_covered_spans_refines (w : layout.NativeWire) :
    ∃ s, layout.NativeWire.impl.covered_spans w = ok s ∧ s.val = coveredSpansOf w :=
  UpWireNativeCore.Headline.native_wire_covered_spans_refines w

theorem native_wire_declared_senders_refines (w : layout.NativeWire) :
    ∃ s, layout.NativeWire.impl.declared_senders w = ok s ∧ s.val = declaredSendersOf w :=
  UpWireNativeCore.Headline.native_wire_declared_senders_refines w

theorem pending_call_correlates_refines (pc : arrival.PendingCall) (obs : arrival.CallTenure)
    (c : Rpc.Client) (tie : Rpc.Tenure) (pkt : Rpc.Packet)
    (hpc : PendingCallOf pc c pkt) (htie : absTenure obs = tie) :
    ∃ b, arrival.PendingCall.impl.correlates pc obs = ok b ∧ b = (Rpc.correlate c tie).isSome :=
  UpWireNativeCore.Headline.pending_call_correlates_refines pc obs c tie pkt hpc htie

theorem native_wire_setup_protected_private_range (q : layout.WireSetup) (w : layout.NativeWire)
    (hprot : headerOf q.route ≠ 0)
    (hok : layout.NativeWire.impl.setup q = ok (.Ok w)) :
    0xf000 ≤ w.encoding_raw.val ∧ w.encoding_raw.val ≤ 0xfffe ∧
      Rpc.isPrivateId w.encoding_raw.val = true ∧
      w.encoding_raw = q.encoding.encoding_id ∧
      q.encoding.registry = .Registered w.encoding_raw :=
  UpWireNativeCore.Headline.native_wire_setup_protected_private_range q w hprot hok

theorem native_wire_setup_protected_out_of_range_identifier (q : layout.WireSetup) (n : U16)
    (hprot : headerOf q.route ≠ 0)
    (hagr : q.value_layout.agreement = .Matching)
    (hal : q.value_layout.value.alignment_bytes.val ≠ 0)
    (hreg : q.encoding.registry = .Registered n)
    (hout : ¬(0xf000 ≤ n.val ∧ n.val ≤ 0xfffe)) :
    layout.NativeWire.impl.setup q = ok (.Err .Identifier) :=
  UpWireNativeCore.Headline.native_wire_setup_protected_out_of_range_identifier q n hprot hagr hal hreg hout

theorem native_wire_screen_refines (w : layout.NativeWire) (rf : view.ArrivalFrame)
    (g : arrival.ScreenCheck) (m : Mode) (a : Agreement) (f : Frame) (wait : Wait)
    (created ttl : Option Nat)
    (hw : WireOf w m a) (hf : FrameOf rf f) (hg : ScreenCheckOf w g m f wait created ttl) :
    ∃ r, layout.NativeWire.impl.screen w rf g = ok r ∧
      match r with
      | .Ok sa => sa.wire = w ∧ sa.frame = rf ∧ ScreenedOf sa m a f wait created ttl
      | .Err e =>
          ∃ why, absBorrowError e = some why ∧
            (assessWithAge m a f (wallReading wait) (fun _ => eventOK m wait) created ttl).outcome =
              .error why ∧
            (Native.borrow m a f wait created ttl).loan = none :=
  UpWireNativeCore.Headline.native_wire_screen_refines w rf g m a f wait created ttl hw hf hg

theorem native_wire_screen_protected_refuses_nonmember (w : layout.NativeWire)
    (rf : view.ArrivalFrame) (g : arrival.ScreenCheck)
    (hprot : headerOf w.route_profile ≠ 0)
    (hsender : senderInWire w g.sender = false)
    (htie : w.route_profile = .Response →
      ∃ resp, g.response = some resp ∧ arrival.PendingCall.impl.correlates resp.call resp.observed = ok true) :
    layout.NativeWire.impl.screen w rf g = ok (.Err .Membership) :=
  UpWireNativeCore.Headline.native_wire_screen_protected_refuses_nonmember w rf g hprot hsender htie

theorem native_wire_screen_protected_refuses_mismatch (w : layout.NativeWire)
    (rf : view.ArrivalFrame) (g : arrival.ScreenCheck) (sa : arrival.ScreenedArrival)
    (hprot : headerOf w.route_profile ≠ 0)
    (hbad : rf.presence = .Absent ∨ rf.encoding_id ≠ w.encoding_raw) :
    layout.NativeWire.impl.screen w rf g ≠ ok (.Ok sa) :=
  UpWireNativeCore.Headline.native_wire_screen_protected_refuses_mismatch w rf g sa hprot hbad

end SetupAndScreening

section AccessAndBounds

theorem profile_read_field_bounds (frame : Slice U8) (offset width : Usize) (hw : width.val ≤ 16) :
    ∃ r, profile.read_field frame offset width = ok r ∧
      match r with
      | none => frame.length < offset.val + width.val
      | some v => offset.val + width.val ≤ frame.length ∧
          v.val = E2E.field (oct frame) offset.val width.val :=
  UpWireNativeCore.read_field_spec frame offset width hw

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
               ev.payload_base.val + ev.extent.val ≤ Usize.max)) :=
  UpWireNativeCore.Headline.arrival_frame_from_lease_evidence_refines ev payload_len presence encoding_id writer

theorem arrival_frame_storage_ok_refines (rf : view.ArrivalFrame) (a : Agreement) (f : Frame)
    (hf : FrameOf rf f) :
    ∃ b, view.ArrivalFrame.impl.storage_ok rf = ok b ∧
      b = (storageOK a f && decide (f.base + f.capacity ≤ U64.max)) :=
  UpWireNativeCore.Headline.arrival_frame_storage_ok_refines rf a f hf

theorem access_path_is_eligible_refines (p : view.AccessPath) (l : layout.NativeLayout) (h : U32)
    (s : Option copy_plan.CopyService) (a : Agreement) (hl : LayoutOf l a) (hp : a.path = absPath p)
    (hs : a.copyService = absService s) :
    ∃ b, view.AccessPath.impl.is_eligible p l h s = ok b ∧
      b = (eligiblePath a h.val &&
        match p with
        | .Direct _ => true
        | .PrivateCopy c => decide (c.destination.val + c.capacity.val ≤ U64.max)) :=
  UpWireNativeCore.Headline.access_path_is_eligible_refines p l h s a hl hp hs

theorem access_path_permits_refines (p : view.AccessPath) (l : layout.NativeLayout) (rf : view.ArrivalFrame)
    (s : Option copy_plan.CopyService) (a : Agreement) (f : Frame) (hl : LayoutOf l a)
    (hs : a.copyService = absService s) (hf : FrameOf rf f) :
    ∃ b, view.AccessPath.impl.permits p l rf s = ok b ∧
      b = (permitted (absPath p) a f &&
        match p with
        | .Direct _ => true
        | .PrivateCopy c =>
            decide (c.destination.val + c.capacity.val ≤ U64.max ∧ f.base + f.capacity ≤ U64.max)) :=
  UpWireNativeCore.Headline.access_path_permits_refines p l rf s a f hl hs hf

theorem copy_preparation_is_eligible_refines (c : copy_plan.CopyPreparation) (l : layout.NativeLayout)
    (h : U32) (s : Option copy_plan.CopyService) (a : Agreement) (hl : LayoutOf l a)
    (hp : a.path = absPath (.PrivateCopy c)) (hs : a.copyService = absService s) :
    ∃ b, copy_plan.CopyPreparation.impl.is_eligible c l h s = ok b ∧
      b = (eligiblePath a h.val && decide (c.destination.val + c.capacity.val ≤ U64.max)) :=
  UpWireNativeCore.Headline.copy_preparation_is_eligible_refines c l h s a hl hp hs

theorem copy_preparation_permits_refines (c : copy_plan.CopyPreparation) (l : layout.NativeLayout)
    (rf : view.ArrivalFrame) (s : Option copy_plan.CopyService) (a : Agreement) (f : Frame)
    (hl : LayoutOf l a) (hs : a.copyService = absService s) (hf : FrameOf rf f) :
    ∃ b, copy_plan.CopyPreparation.impl.permits c l rf s = ok b ∧
      b = (permitted (absPath (.PrivateCopy c)) a f &&
        decide (c.destination.val + c.capacity.val ≤ U64.max ∧ f.base + f.capacity ≤ U64.max)) :=
  UpWireNativeCore.Headline.copy_preparation_permits_refines c l rf s a f hl hs hf

theorem profile_legal_access_ok_refines
    (ctx : UPProtocol.Profile.Wires.Native.ProfileContext) (p : view.AccessPath)
    (l : layout.NativeLayout) (rf : view.ArrivalFrame) (s : Option copy_plan.CopyService)
    (a : Agreement) (f : Frame)
    (hlim : ctx.addressLimit = 2 ^ 64) (hrec : f.records = .owned)
    (hl : LayoutOf l a) (hp : a.path = absPath p) (hs : a.copyService = absService s)
    (hf : FrameOf rf f)
    (hst : view.ArrivalFrame.impl.storage_ok rf = ok true)
    (hpm : view.AccessPath.impl.permits p l rf s = ok true) :
    UPProtocol.Profile.Wires.Native.legalAccessOK ctx a f = true :=
  UpWireNativeCore.Headline.profile_legal_access_ok_refines ctx p l rf s a f hlim hrec hl hp hs hf hst hpm

theorem copy_wrap_refused_profile_path_checks
    (ctx : UPProtocol.Profile.Wires.Native.ProfileContext) (c : copy_plan.CopyPreparation)
    (l : layout.NativeLayout) (h : U32) (s : Option copy_plan.CopyService) (a : Agreement)
    (hlim : ctx.addressLimit = U64.max) (hl : LayoutOf l a)
    (hp : a.path = absPath (.PrivateCopy c)) (hs : a.copyService = absService s)
    (hres : c.reservation = .Reserved) (hsafe : c.mechanism = .RaceFree)
    (hdest0 : c.destination.val ≠ 0) (hwrap : U64.max < c.destination.val + c.capacity.val) :
    copy_plan.CopyPreparation.impl.is_eligible c l h s = ok false ∧
      UPProtocol.Profile.Wires.Native.pathChecks ctx a h.val = some (.addressRange U64.max) :=
  UpWireNativeCore.Headline.copy_wrap_refused_profile_path_checks ctx c l h s a hlim hl hp hs hres hsafe hdest0 hwrap

end AccessAndBounds

section TruncationAndAdmission

theorem native_profile_write_branch_refines (p : profile.NativeProfile) (frame : Slice U8) (m : Mode)
    (hp : ProfileOf p m) :
    ∃ r, profile.NativeProfile.impl.write_branch p frame = ok r ∧
      match r with
      | .Err e => (oct frame).length < header m ∧ e = .Length
      | .Ok br => header m ≤ (oct frame).length ∧ absBranch br = writeBranch (header m) (oct frame) :=
  UpWireNativeCore.Headline.native_profile_write_branch_refines p frame m hp

theorem admitted_extent_branch_refines (x : profile.AdmittedExtent) (image : Slice U8) :
    ∃ r, profile.AdmittedExtent.impl.branch x image = ok r ∧
      match x, r with
      | .Value, .Ok br => absBranch br = Native.AdmittedExtent.branch .value (oct image)
      | .HeaderOnly, .Err e => (oct image).length < 48 ∧ e = .Length
      | .HeaderOnly, .Ok br => 48 ≤ (oct image).length ∧ absBranch br = Native.AdmittedExtent.branch .header (oct image)
      | .EqualExtent, .Err e => (oct image).length < 48 ∧ e = .Length
      | .EqualExtent, .Ok br => 48 ≤ (oct image).length ∧ absBranch br = Native.AdmittedExtent.branch .tie (oct image)
      | _, _ => False :=
  UpWireNativeCore.Headline.admitted_extent_branch_refines x image

theorem native_profile_select_refines (p : profile.NativeProfile) (l : layout.NativeLayout) (frame : Slice U8)
    (m : Mode) (a : Agreement) (hp : ProfileOf p m) (hl : LayoutOf l a) :
    ∃ x, profile.NativeProfile.impl.select p l frame = ok x ∧ x.map absBranch = Native.select m a (oct frame) :=
  UpWireNativeCore.Headline.native_profile_select_refines p l frame m a hp hl

theorem native_wire_precopy_refines (w : layout.NativeWire) (rf : view.ArrivalFrame) (m : Mode)
    (a : Agreement) (f : Frame) (hw : WireOf w m a) (hf : FrameOf rf f)
    (hwr : WriterOf w.writer.fingerprint a rf.writer f.writer) (hrng : RangeSafe a f) :
    ∃ r, layout.NativeWire.impl.precopy w rf = ok r ∧
      ExRel (fun x y => x.wire = w ∧ x.frame = rf ∧ absAdmitted x.extent = y ∧ x.screened = false)
        r (admission m a f) ∧
      (setup a (header m) = none →
        ExRel (fun x y => x.wire = w ∧ x.frame = rf ∧ absAdmitted x.extent = y ∧ x.screened = false) r
          (Native.precopy m a f)) :=
  UpWireNativeCore.Headline.native_wire_precopy_refines w rf m a f hw hf hwr hrng

theorem pending_arrival_postcopy_refines (pa : arrival.PendingArrival) (image : Slice U8) (m : Mode)
    (a : Agreement) (f : Frame) (hw : WireOf pa.wire m a) (hf : FrameOf pa.frame f)
    (hwr : WriterOf pa.wire.writer.fingerprint a pa.frame.writer f.writer)
    (hinner : judgedAddress a f + offset a (header m) ≤ U64.max) :
    ∃ r, arrival.PendingArrival.impl.postcopy pa image = ok (withRetry pa r) ∧
      ((oct image).length ≠ f.packet.bytes.length → r = .Err .Length) ∧
      ((oct image).length = f.packet.bytes.length → ¬ judgedStorageSafe a f → r = .Err .Storage) ∧
      ((oct image).length = f.packet.bytes.length → judgedStorageSafe a f →
        (pa.extent = .HeaderOnly ∨ pa.extent = .EqualExtent) → (oct image).length < 48 → r = .Err .Length) ∧
      ((oct image).length = f.packet.bytes.length → judgedStorageSafe a f →
        ((pa.extent = .HeaderOnly ∨ pa.extent = .EqualExtent) → 48 ≤ (oct image).length) →
        ExRel (fun x br => ImageRel image m a f x br ∧ x.wire = pa.wire ∧ x.screened = pa.screened ∧
          x.expected_sender = pa.expected_sender ∧ x.reply = pa.reply) r
          (Native.postcopy m a f (absAdmitted pa.extent) (oct image))) :=
  UpWireNativeCore.Headline.pending_arrival_postcopy_refines pa image m a f hw hf hwr hinner

theorem native_wire_preflight_refines (w : layout.NativeWire) (rf : view.ArrivalFrame)
    (payload : Slice U8) (m : Mode) (a : Agreement) (f : Frame) (hw : WireOf w m a)
    (hf : FrameOf rf f) (hwr : WriterOf w.writer.fingerprint a rf.writer f.writer)
    (hrng : RangeSafe a f) :
    ∃ r, layout.NativeWire.impl.preflight w rf payload = ok r ∧
      ((oct payload).length ≠ f.packet.bytes.length → ∃ e, r = .Err e) ∧
      (f.packet.bytes = oct payload → ExRel (fun x br => ImageRel payload m a f x br ∧ x.wire = w ∧ x.screened = false) r
        (admission m a f >>= fun x => Native.postcopy m a f x f.packet.bytes)) ∧
      (f.packet.bytes = oct payload → setup a (header m) = none →
        ExRel (fun x br => ImageRel payload m a f x br ∧ x.wire = w ∧ x.screened = false) r (Native.preflight m a f)) :=
  UpWireNativeCore.Headline.native_wire_preflight_refines w rf payload m a f hw hf hwr hrng

theorem screened_arrival_preflight_refines (sa : arrival.ScreenedArrival) (payload : Slice U8)
    (m : Mode) (a : Agreement) (f : Frame) (hw : WireOf sa.wire m a) (hf : FrameOf sa.frame f)
    (hwr : WriterOf sa.wire.writer.fingerprint a sa.frame.writer f.writer) (hrng : RangeSafe a f) :
    ∃ r, arrival.ScreenedArrival.impl.preflight sa payload = ok r ∧
      ((oct payload).length ≠ f.packet.bytes.length → ∃ e, r = .Err e) ∧
      (f.packet.bytes = oct payload →
        ExRel (fun x br => ImageRel payload m a f x br ∧ x.wire = sa.wire ∧ x.screened = true ∧
          x.expected_sender = sa.expected_sender ∧ x.reply = sa.reply) r
          (admission m a f >>= fun x => Native.postcopy m a f x f.packet.bytes)) ∧
      (f.packet.bytes = oct payload → setup a (header m) = none →
        ExRel (fun x br => ImageRel payload m a f x br ∧ x.wire = sa.wire ∧ x.screened = true ∧
          x.expected_sender = sa.expected_sender ∧ x.reply = sa.reply) r (Native.preflight m a f)) :=
  UpWireNativeCore.Headline.screened_arrival_preflight_refines sa payload m a f hw hf hwr hrng

theorem admitted_arrival_plain_image_refines (x : arrival.AdmittedArrival) :
    arrival.AdmittedArrival.impl.plain_image x =
      ok (match x.wire.route_profile with
        | .Plain => some x.image
        | .Topic | .Request | .Response => none) :=
  UpWireNativeCore.Headline.admitted_arrival_plain_image_refines x

end TruncationAndAdmission

section LeaseAndTransmit

theorem native_lease_issue_unscreened (x : arrival.AdmittedArrival) (hu : x.screened = false) :
    lease.NativeLease.impl.issue_plain x = ok (.Err .Unscreened) :=
  UpWireNativeCore.Headline.native_lease_issue_unscreened x hu

theorem native_lease_issue_protected (x : arrival.AdmittedArrival) (hp : x.wire.route_profile ≠ .Plain) :
    lease.NativeLease.impl.issue_plain x =
      ok (.Err (if x.screened then .ProtectedProfile else .Unscreened)) :=
  UpWireNativeCore.Headline.native_lease_issue_protected x hp

theorem native_lease_issue_plain_refines (x : arrival.AdmittedArrival)
    (a : Agreement) (f : Frame) (w : Wait) (created ttl : Option Nat)
    (hx : ArrivalOf x .plain a f) (hb : oct x.image = f.packet.bytes)
    (hpre : Native.preflight .plain a f = .ok (absBranch x.branch))
    (hs : x.screened = true) (hscr : ScreenedSpec .plain a f w created ttl) :
    ∃ n v l, lease.NativeLease.impl.issue_plain x = ok (.Ok n) ∧
      (Native.borrow .plain a f w created ttl).loan = some (v, l) ∧
      n.holder = .Held ∧ LeaseOf n l ∧ l.bytes = oct x.image ∧ l.path = a.path :=
  UpWireNativeCore.Headline.native_lease_issue_plain_refines x a f w created ttl hx hb hpre hs hscr

theorem native_lease_issue_protected_unscreened (x : arrival.AdmittedArrival) (hu : x.screened = false) :
    lease.NativeLease.impl.issue_protected x = ok (.Err .Unscreened) :=
  UpWireNativeCore.Headline.native_lease_issue_protected_unscreened x hu

theorem native_lease_issue_protected_plain (x : arrival.AdmittedArrival)
    (hp : x.wire.route_profile = .Plain) :
    lease.NativeLease.impl.issue_protected x =
      ok (.Err (if x.screened then .PlainProfile else .Unscreened)) :=
  UpWireNativeCore.Headline.native_lease_issue_protected_plain x hp

theorem native_lease_issue_protected_ingress_refines (x : arrival.AdmittedArrival)
    (t : Replay.Table) (a : Agreement) (f : Frame) (wait : Wait) (created ttl : Option Nat)
    (hw : WireProtectedOf x.wire (.ingress t) a)
    (hx : ArrivalOf x (.ingress t) a f)
    (hb : oct x.image = f.packet.bytes)
    (hpre : Native.preflight (.ingress t) a f = .ok (absBranch x.branch))
    (hs : x.screened = true)
    (hscr : ScreenedSpec (.ingress t) a f wait created ttl)
    (hcarry : ScreenedCarry x.wire x.expected_sender x.reply (.ingress t) f)
    (hnum : ∀ d, x.expected_sender = some d → WireNumbersOf x.wire d t.plan f.packet.sender) :
    ∃ r, lease.NativeLease.impl.issue_protected x = ok r ∧
      match r with
      | .Err e =>
          ∃ fault, absBorrowError e = some (.wire fault) ∧
            (Native.wireCheck (.ingress t) a f.packet).outcome = .error (.wire fault) ∧
            (Native.borrow (.ingress t) a f wait created ttl).loan = none
      | .Ok pl =>
          pl.verified.frame_octets = x.image ∧
          pl.verified.covered_spans.val = coveredSpansOf x.wire ∧
          pl.lease.holder = .Held ∧
          E2E.integrity (Replay.incoming t.plan.key) (oct x.image)
            (Native.meaningful a (header (.ingress t)) (oct x.image)) true = true ∧
          (∀ n, E2E.bindSource t.plan f.packet.sender = .bound n →
            E2E.classifyID n (E2E.field (oct x.image) 0 4) = none) ∧
          (∀ n j, E2E.bindSource t.plan f.packet.sender = .bound n →
            Replay.eligible (t.policy n.expected) = true →
            Replay.onRoute t.plan.key (t.policy n.expected).route = true →
            (Replay.transact t n.expected (E2E.stamp (oct x.image))).stage = .committed j →
            j.refusal = none →
            ∃ v l, (Native.borrow (.ingress t) a f wait created ttl).loan = some (v, l) ∧
              LeaseOf pl.lease l ∧ l.bytes = oct x.image ∧ l.path = a.path) :=
  UpWireNativeCore.Headline.native_lease_issue_protected_ingress_refines x t a f wait created ttl hw hx hb hpre hs hscr hcarry hnum

theorem native_lease_issue_protected_response_refines (x : arrival.AdmittedArrival)
    (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement) (f : Frame) (wait : Wait)
    (created ttl : Option Nat)
    (hw : WireProtectedOf x.wire (.reply c tie) a)
    (hx : ArrivalOf x (.reply c tie) a f)
    (hb : oct x.image = f.packet.bytes)
    (hpre : Native.preflight (.reply c tie) a f = .ok (absBranch x.branch))
    (hs : x.screened = true)
    (hscr : ScreenedSpec (.reply c tie) a f wait created ttl)
    (hcarry : ScreenedCarry x.wire x.expected_sender x.reply (.reply c tie) f)
    (hnum : ∀ d, x.expected_sender = some d → WireNumbersOf x.wire d c.plan f.packet.sender) :
    ∃ r, lease.NativeLease.impl.issue_protected x = ok r ∧
      match r with
      | .Ok pl =>
          pl.verified.frame_octets = x.image ∧
          pl.verified.covered_spans.val = coveredSpansOf x.wire ∧
          pl.lease.holder = .Held ∧
          (Native.verifyReplyWire c a f.packet).outcome = .ok .responseValue ∧
          ∃ v l, (Native.borrow (.reply c tie) a f wait created ttl).loan = some (v, l) ∧
            LeaseOf pl.lease l ∧ l.bytes = oct x.image ∧ l.path = a.path
      | .Err (.NonValueResponse outcome) =>
          OutcomeWF outcome ∧ outcome ≠ .Value ∧
          (Native.verifyReplyWire c a f.packet).outcome = .ok (outcomeShape outcome) ∧
          (Native.borrow (.reply c tie) a f wait created ttl).loan = none
      | .Err e =>
          ∃ why, absBorrowError e = some why ∧
            (Native.verifyReplyWire c a f.packet).outcome = .error why ∧
            (Native.borrow (.reply c tie) a f wait created ttl).loan = none :=
  UpWireNativeCore.Headline.native_lease_issue_protected_response_refines x c tie a f wait created ttl hw hx hb hpre hs hscr hcarry hnum

theorem verify_spans_padding_invariant (k : up_wire_e2e.profile1.FrameKind)
    (expected : up_wire_e2e.data_id.DataId)
    (declared : Slice up_wire_e2e.data_id.DataId)
    (f1 f2 : Slice U8) (spans : Slice up_wire_e2e.profile1.CoveredSpan)
    (hlen : (oct f1).length = (oct f2).length)
    (hhdr : (oct f1).take (E2E.headerSize (absFrameKind k)) =
      (oct f2).take (E2E.headerSize (absFrameKind k)))
    (hspans : ∀ s ∈ spans.val,
      (((oct f1).drop (E2E.headerSize (absFrameKind k))).drop s.offset.val).take s.len.val =
      (((oct f2).drop (E2E.headerSize (absFrameKind k))).drop s.offset.val).take s.len.val) :
    ∃ r1 r2,
      up_wire_e2e.profile1.E2eProfile1.impl.verify_spans k expected declared f1 spans = ok r1 ∧
      up_wire_e2e.profile1.E2eProfile1.impl.verify_spans k expected declared f2 spans = ok r2 ∧
      match r1, r2 with
      | .Ok v1, .Ok v2 =>
          (∀ idx, ∃ s1 s2,
            up_wire_e2e.profile1.VerifiedSpans.impl.span v1 idx = ok s1 ∧
            up_wire_e2e.profile1.VerifiedSpans.impl.span v2 idx = ok s2 ∧
            s1.map oct = s2.map oct)
      | .Err e1, .Err e2 => absFault? e1 = absFault? e2
      | _, _ => False :=
  UpWireNativeCore.Headline.verify_spans_padding_invariant k expected declared f1 f2 spans hlen hhdr hspans

theorem native_borrow_pipeline_refines (w : layout.NativeWire) (rf : view.ArrivalFrame)
    (g : arrival.ScreenCheck) (payload : Slice U8)
    (m : Mode) (a : Agreement) (f : Frame) (wait : Wait) (created ttl : Option Nat)
    (hw : WireOf w m a) (hs : setup a (header m) = none) (hf : FrameOf rf f)
    (hwr : WriterOf w.writer.fingerprint a rf.writer f.writer)
    (hrng : RangeSafe a f)
    (hb : f.packet.bytes = oct payload)
    (hg : ScreenCheckOf w g m f wait created ttl) :
    ∃ r_scr, layout.NativeWire.impl.screen w rf g = ok r_scr ∧
      match r_scr with
      | .Err e =>
          ∃ why, absBorrowError e = some why ∧
            (Native.borrow m a f wait created ttl).report.outcome = .error why ∧
            (Native.borrow m a f wait created ttl).loan = none
      | .Ok sa =>
          ∃ r_pre, arrival.ScreenedArrival.impl.preflight sa payload = ok r_pre ∧
            match r_pre with
            | .Err e =>
                ∃ why, absRefusal e = some why ∧
                  (Native.borrow m a f wait created ttl).report.outcome = .error why ∧
                  (Native.borrow m a f wait created ttl).loan = none
            | .Ok adm =>
                adm.image = payload ∧ adm.screened = true ∧
                match m with
                | .plain =>
                  ∃ n v l, lease.NativeLease.impl.issue_plain adm = ok (.Ok n) ∧
                    (Native.borrow .plain a f wait created ttl).loan = some (v, l) ∧
                    n.holder = .Held ∧ LeaseOf n l ∧ l.bytes = oct payload ∧ l.path = a.path
                | .ingress _ | .reply _ _ =>
                  lease.NativeLease.impl.issue_plain adm = ok (.Err .ProtectedProfile) :=
  UpWireNativeCore.Headline.native_borrow_pipeline_refines w rf g payload m a f wait created ttl hw hs hf hwr hrng hb hg

theorem protected_borrow_pipeline_refines (w : layout.NativeWire) (rf : view.ArrivalFrame)
    (g : arrival.ScreenCheck) (payload : Slice U8)
    (m : Mode) (a : Agreement) (f : Frame) (wait : Wait) (created ttl : Option Nat)
    (hw : WireProtectedOf w m a) (hs : setup a (header m) = none) (hf : FrameOf rf f)
    (hwr : WriterOf w.writer.fingerprint a rf.writer f.writer)
    (hrng : RangeSafe a f)
    (hb : f.packet.bytes = oct payload)
    (hg : ScreenCheckOf w g m f wait created ttl)
    (hnum : match m with
      | .plain => False
      | .ingress t => ∀ d, g.sender = some d → d.raw.val ∈ (declaredSendersOf w).map (·.raw.val) →
          WireNumbersOf w d t.plan f.packet.sender
      | .reply c _ => ∀ d, g.sender = some d → d.raw.val ∈ (declaredSendersOf w).map (·.raw.val) →
          WireNumbersOf w d c.plan f.packet.sender) :
    ∃ r_scr, layout.NativeWire.impl.screen w rf g = ok r_scr ∧
      match r_scr with
      | .Err e =>
          ∃ why, absBorrowError e = some why ∧
            (Native.borrow m a f wait created ttl).report.outcome = .error why ∧
            (Native.borrow m a f wait created ttl).loan = none
      | .Ok sa =>
          ∃ r_pre, arrival.ScreenedArrival.impl.preflight sa payload = ok r_pre ∧
            match r_pre with
            | .Err e =>
                ∃ why, absRefusal e = some why ∧
                  (Native.borrow m a f wait created ttl).report.outcome = .error why ∧
                  (Native.borrow m a f wait created ttl).loan = none
            | .Ok adm =>
                adm.image = payload ∧ adm.screened = true ∧
                arrival.AdmittedArrival.impl.plain_image adm = ok none ∧
                ∃ r_prot, lease.NativeLease.impl.issue_protected adm = ok r_prot ∧
                  match m, r_prot with
                  | .ingress t, .Err e =>
                      ∃ fault, absBorrowError e = some (.wire fault) ∧
                        (Native.wireCheck (.ingress t) a f.packet).outcome = .error (.wire fault) ∧
                        (Native.borrow (.ingress t) a f wait created ttl).loan = none
                  | .ingress t, .Ok pl =>
                      pl.verified.frame_octets = payload ∧ pl.lease.holder = .Held ∧
                      E2E.integrity (Replay.incoming t.plan.key) (oct payload)
                        (Native.meaningful a (header (.ingress t)) (oct payload)) true = true ∧
                      (∀ n j, E2E.bindSource t.plan f.packet.sender = .bound n →
                        Replay.eligible (t.policy n.expected) = true →
                        Replay.onRoute t.plan.key (t.policy n.expected).route = true →
                        (Replay.transact t n.expected (E2E.stamp (oct payload))).stage = .committed j →
                        j.refusal = none →
                        ∃ v l, (Native.borrow (.ingress t) a f wait created ttl).loan = some (v, l) ∧
                          LeaseOf pl.lease l ∧ l.bytes = oct payload ∧ l.path = a.path)
                  | .reply c tie, .Ok pl =>
                      pl.verified.frame_octets = payload ∧ pl.lease.holder = .Held ∧
                      (Native.verifyReplyWire c a f.packet).outcome = .ok .responseValue ∧
                      ∃ v l, (Native.borrow (.reply c tie) a f wait created ttl).loan = some (v, l) ∧
                        LeaseOf pl.lease l ∧ l.bytes = oct payload ∧ l.path = a.path
                  | .reply c tie, .Err (.NonValueResponse outcome) =>
                      OutcomeWF outcome ∧ outcome ≠ .Value ∧
                      (Native.verifyReplyWire c a f.packet).outcome = .ok (outcomeShape outcome) ∧
                      (Native.borrow (.reply c tie) a f wait created ttl).loan = none
                  | .reply c tie, .Err e =>
                      ∃ why, absBorrowError e = some why ∧
                        (Native.verifyReplyWire c a f.packet).outcome = .error why ∧
                        (Native.borrow (.reply c tie) a f wait created ttl).loan = none
                  | .plain, _ => False :=
  UpWireNativeCore.Headline.protected_borrow_pipeline_refines w rf g payload m a f wait created ttl hw hs hf
    hwr hrng hb hg hnum

theorem native_lease_release_refines (n : lease.NativeLease) (t : lease.ReturnTiming) (l : Lease)
    (hl : LeaseOf n l) :
    ∃ r, lease.NativeLease.impl.release n t = ok r ∧ LeaseOf r (Native.release l (immediateB t)) :=
  UpWireNativeCore.Headline.native_lease_release_refines n t l hl

theorem lease_owner_release_refines (o : lease.ReturnStatus) (t : lease.ReturnTiming) :
    ∃ r, lease.ReturnStatus.impl.release o t = ok r ∧ absOwner r = Rpc.returnOwner (absOwner o) (immediateB t) :=
  UpWireNativeCore.Headline.lease_owner_release_refines o t

theorem lease_progress_settle_refines (p : lease.WaitProgress) (w : lease.WaitPolicy) (s : lease.WaitSignal) :
    ∃ q, lease.WaitProgress.impl.settle p w s = ok q ∧
      absProgress q = Native.settle (absProgress p) (absWait w) (absSignal s) :=
  UpWireNativeCore.Headline.lease_progress_settle_refines p w s

theorem transmit_state_grant_refines (s : lease.TransmitState) (w : layout.NativeWire) (path : lease.TransmitPath)
    (t : Tx) (m : Mode) (a : Agreement) (hs : TxRel s t) (hw : WireOf w m a) :
    ∃ r, lease.TransmitState.impl.grant s w path = ok r ∧
      match s with
      | .Pending => ∃ g, r = .Ok g ∧ TxRel g (.granted (absTransport path) (extent a (header m))) ∧
          TxStep t (.granted (absTransport path) (extent a (header m))) ∧
          ∀ pr : PreparedRoute, pr.agreement = a → pr.headerLen = header m →
            pr.transport = absTransport path →
            PreparedTxStep pr t (.granted (absTransport path) (extent a (header m)))
      | _ => r = .Err .WrongPhase :=
  UpWireNativeCore.Headline.transmit_state_grant_refines s w path t m a hs hw

theorem transmit_state_write_once_refines (s : lease.TransmitState) (w : layout.NativeWire) (frame : Slice U8)
    (t : Tx) (m : Mode) (a : Agreement) (hs : TxRel s t) (hw : WireOf w m a)
    (hal : 0 < a.expected.alignment)
    (hpart : (layoutPartition a (header m)).isSome) :
    ∃ r, lease.TransmitState.impl.write_once s w frame = ok r ∧
      TxResult r (writeAdmitted t a (header m) (oct frame)) ∧
      (setup a (header m) = none → TxResult r (writeOnce t a (header m) (oct frame))) ∧
      (r = .Err .WrongPhase ↔ ∀ p n, s ≠ .Granted p n) :=
  UpWireNativeCore.Headline.transmit_state_write_once_refines s w frame t m a hs hw hal hpart

theorem transmit_state_transmit_refines (s : lease.TransmitState) (t : Tx) (hs : TxRel s t) :
    ∃ r, lease.TransmitState.impl.transmit s = ok r ∧ TxResult r (Native.transmit t) ∧
      (r = .Err .WrongPhase ↔ ∀ p w br, s ≠ .Initialized p w br) :=
  UpWireNativeCore.Headline.transmit_state_transmit_refines s t hs

theorem transmit_state_abandon_refines (s : lease.TransmitState) (t : Tx) (hs : TxRel s t) :
    ∃ r, lease.TransmitState.impl.abandon s = ok r ∧ TxResult r (abandon t) :=
  UpWireNativeCore.Headline.transmit_state_abandon_refines s t hs

theorem staging_buffer_stage_refines (src : Slice U8) :
    ∃ r, lease.StagingBuffer.impl.stage src = ok r ∧
      match r with
      | none => (oct src).length ≠ 48
      | some b => octA b.header_image = oct src :=
  UpWireNativeCore.Headline.staging_buffer_stage_refines src

end LeaseAndTransmit

end UpWireNativeContract
