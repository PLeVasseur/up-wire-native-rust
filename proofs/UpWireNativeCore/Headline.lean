-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Wire

/-!
# Headline Refinement Theorems — `UpWireNativeCore.Headline`

Every semantic operation and derived `PartialEq::eq` implementation of crate `up-wire-native`
present in the Charon/Aeneas extraction returns `ok r` without panicking and refines live
`up-spec-lean4` `v0.12.1` (`ef16835a8a83b422f54e35fefe436079d826e693`,
`UPProtocol.Spec.Wires.{Native,Lease,Profile,Rpc}` and `UPProtocol.Spec.Profile.Wires.Native`),
with zero shadow specs, zero `Anchors.lean` wrappers, and zero `set_option` overrides.

Key hardened P0/P1 invariants proved directly in the theorem conclusions:
* `native_layout_new_refines`: nonzero power-of-two alignment matching `Identity.structured`.
* `arrival_frame_storage_ok_refines`, `copy_preparation_{is_eligible,permits}_refines`,
  `access_path_{is_eligible,permits}_refines`, `native_wire_value_identity_refines`,
  `profile_legal_access_ok_refines`, `copy_wrap_refused_profile_path_checks`: checked 64-bit
  address range overflow refusal (`base + capacity ≤ U64.max`, `destination + capacity ≤ U64.max`,
  `judgedAddress + offset ≤ U64.max`) bridging `UPProtocol.Spec.Profile.Wires.Native`.
* `admitted_extent_branch_refines`, `native_profile_write_branch_refines`,
  `pending_arrival_postcopy_refines`: fail-closed `NativeWireError.Length` rejection on truncated
  frames (`frame.len() < H`, zero OOB zero-fill).
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native
open UpWireNativeCore

namespace UpWireNativeCore.Headline

/-! ## `layout` -/

theorem scalar_kind_width_refines (k : layout.ScalarKind) :
    ∃ w, layout.ScalarKind.impl.width k = ok w ∧ w.val = width (absAtom k) :=
  width_spec k

theorem native_layout_new_refines (size alignment : U32) :
    ∃ r, layout.NativeLayout.impl.new size alignment = ok r ∧
      match r with
      | .Ok l => 0 < alignment.val ∧ (alignment.val &&& (alignment.val - 1)) = 0 ∧
          l.size_bytes = size ∧ l.alignment_bytes = alignment
      | .Err e => ¬(0 < alignment.val ∧ (alignment.val &&& (alignment.val - 1)) = 0) ∧
          absCause e = some .layout :=
  new_spec size alignment

theorem native_layout_size_refines (l : layout.NativeLayout) (a : Agreement) (hl : LayoutOf l a) :
    ∃ s, layout.NativeLayout.impl.size l = ok s ∧ s.val = a.expected.size := ⟨_, rfl, hl.1.symm⟩

theorem native_layout_alignment_refines (l : layout.NativeLayout) (a : Agreement) (hl : LayoutOf l a) :
    ∃ s, layout.NativeLayout.impl.alignment l = ok s ∧ s.val = a.expected.alignment := ⟨_, rfl, hl.2.symm⟩

theorem native_layout_value_offset_refines (l : layout.NativeLayout) (h : U32) (a : Agreement)
    (hl : LayoutOf l a) :
    ∃ r, layout.NativeLayout.impl.value_offset l h = ok r ∧ r.val = offset a h.val :=
  value_offset_refines l h a hl

theorem native_layout_extent_refines (l : layout.NativeLayout) (h : U32) (a : Agreement) (hl : LayoutOf l a) :
    ∃ e, layout.NativeLayout.impl.extent l h = ok e ∧
      e.offset_bytes.val = offset a h.val ∧ e.outer_bytes.val = extent a h.val :=
  extent_refines l h a hl

theorem native_layout_spans_ordered_refines (l : layout.NativeLayout) (spans : Slice layout.FieldSpan)
    (a : Agreement) (hl : LayoutOf l a) :
    ∃ b, layout.NativeLayout.impl.spans_ordered l spans = ok b ∧
      b = ordered a.expected.size 0 (spans.val.map absSpan) :=
  spans_ordered_refines l spans a hl

theorem layout_extent_value_offset_refines (l : layout.NativeLayout) (h : U32) (a : Agreement)
    (hl : LayoutOf l a) (e : layout.LayoutExtent) (he : layout.NativeLayout.impl.extent l h = ok e) :
    ∃ r, layout.LayoutExtent.impl.value_offset e = ok r ∧ r.val = offset a h.val := by
  obtain ⟨e', he', h1, _⟩ := extent_refines l h a hl
  rw [he] at he'; simp only [ok.injEq] at he'; subst he'
  exact ⟨_, rfl, h1⟩

theorem layout_extent_outer_len_refines (l : layout.NativeLayout) (h : U32) (a : Agreement)
    (hl : LayoutOf l a) (e : layout.LayoutExtent) (he : layout.NativeLayout.impl.extent l h = ok e) :
    ∃ r, layout.LayoutExtent.impl.outer_len e = ok r ∧ r.val = extent a h.val := by
  obtain ⟨e', he', _, h2⟩ := extent_refines l h a hl
  rw [he] at he'; simp only [ok.injEq] at he'; subst he'
  exact ⟨_, rfl, h2⟩

theorem extent_ceiling_new_refines (n : U32) :
    ∃ c, layout.ExtentCeiling.impl.new n = ok c ∧ c.max_octets = n ∧
      ∀ (l : layout.NativeLayout) (h : U32) (a : Agreement), LayoutOf l a →
        ∀ e, layout.NativeLayout.impl.extent l h = ok e →
          layout.LayoutExtent.impl.exceeds_ceiling e c = ok (decide (extent a h.val > n.val)) := by
  refine ⟨⟨n⟩, rfl, rfl, fun l h a hl e he => ?_⟩
  obtain ⟨e', he', _, h2⟩ := extent_refines l h a hl
  rw [he] at he'; simp only [ok.injEq] at he'; subst he'
  rw [exceeds_ceiling_eq, h2]

theorem extent_ceiling_try_from_u64_refines (n : U64) :
    ∃ r, layout.ExtentCeiling.impl.try_from_u64 n = ok r ∧
      match r with
      | .Ok c => c.max_octets.val = n.val ∧ ∀ s, (Native.NativeProfile.mk s n.val).ceiling = n.val
      | .Err e => 2 ^ 32 ≤ n.val ∧ absCause e = some SetupCause.extent :=
  ceiling_try_from_spec n

theorem extent_ceiling_octets_refines (c : layout.ExtentCeiling) :
    ∃ n, layout.ExtentCeiling.impl.octets c = ok n ∧ n = c.max_octets ∧
      (c = layout.ExtentCeiling.impl.V1 → ∀ (a : Agreement) (h : Nat), setup a h = none → h ≠ 0 →
        extent a h ≤ n.val) := by
  refine ⟨_, rfl, rfl, fun hc a h hs h0 => ?_⟩
  rw [hc, ceiling_v1]
  exact extent_le_of_setupFor .v1 a h h0 hs

theorem layout_extent_exceeds_ceiling_refines (l : layout.NativeLayout) (h : U32) (a : Agreement)
    (hl : LayoutOf l a) (e : layout.LayoutExtent) (he : layout.NativeLayout.impl.extent l h = ok e)
    (c : layout.ExtentCeiling) :
    ∃ b, layout.LayoutExtent.impl.exceeds_ceiling e c = ok b ∧
      b = decide (extent a h.val > c.max_octets.val) ∧
      (c = layout.ExtentCeiling.impl.V1 → b = decide (extent a h.val > 8192)) := by
  obtain ⟨e', he', _, h2⟩ := extent_refines l h a hl
  rw [he] at he'; simp only [ok.injEq] at he'; subst he'
  refine ⟨_, exceeds_ceiling_eq e c, by rw [h2], fun hc => ?_⟩
  rw [hc, ceiling_v1, v1_ceiling, h2]

/-- Setup under any live `Native.NativeProfile` `p`, and against `Native.setup` when `p = .v1`.
Every `Err e` names an actual `SetupIssue` returned by `setupFor` / `Native.setup`. -/
theorem native_wire_setup_refines (p : Native.NativeProfile) (q : layout.WireSetup) (m : Mode)
    (a : Agreement) (hs : SetupOf p q m a) :
    ∃ r, layout.NativeWire.impl.setup q = ok r ∧
      (match r with
        | .Ok w => setupFor p a (header m) = none ∧ WireOf w m a ∧ w.writer = q.writer ∧
            w.extent_ceiling = q.ceiling
        | .Err e => ∃ issue, setupFor p a (header m) = some issue ∧ absCause e = some issue.cause) ∧
      (p = .v1 → match r with
        | .Ok _ => setup a (header m) = none
        | .Err e => ∃ issue, setup a (header m) = some issue ∧ absCause e = some issue.cause) := by
  obtain ⟨r, hr, h⟩ := setup_refines p q m a hs
  refine ⟨r, hr, h, fun hp => ?_⟩
  subst hp
  cases r with
  | Ok w => exact h.1
  | Err e => exact h

/-- Unconditionally (without `SetupOf` or `RegistryOf`), any protected `NativeWire::setup` that
succeeds guarantees `0xf000 ≤ w.encoding_raw.val ≤ 0xfffe` (`Rpc.isPrivateId`),
`w.encoding_raw = q.encoding.encoding_id`, and `q.encoding.registry = .Registered w.encoding_raw`. -/
theorem native_wire_setup_protected_private_range (q : layout.WireSetup) (w : layout.NativeWire)
    (hprot : headerOf q.route ≠ 0)
    (hok : layout.NativeWire.impl.setup q = ok (.Ok w)) :
    0xf000 ≤ w.encoding_raw.val ∧ w.encoding_raw.val ≤ 0xfffe ∧
      Rpc.isPrivateId w.encoding_raw.val = true ∧
      w.encoding_raw = q.encoding.encoding_id ∧
      q.encoding.registry = .Registered w.encoding_raw := by
  obtain ⟨hlo, hhi, heq, hreg⟩ := protected_setup_ok_private_range q w hprot hok
  exact ⟨hlo, hhi, decide_eq_true ⟨hlo, hhi⟩, heq, hreg⟩

/-- Unconditionally (without `SetupOf` or `RegistryOf`), any protected `NativeWire::setup` with
matching layout agreement, nonzero alignment and `Registered n` outside `0xf000..=0xfffe` fails
closed with `NativeWireError.Identifier`, preceding `Extent`, `Path`, declaration and `Spans`. -/
theorem native_wire_setup_protected_out_of_range_identifier (q : layout.WireSetup) (n : U16)
    (hprot : headerOf q.route ≠ 0)
    (hagr : q.value_layout.agreement = .Matching)
    (hal : q.value_layout.value.alignment_bytes.val ≠ 0)
    (hreg : q.encoding.registry = .Registered n)
    (hout : ¬(0xf000 ≤ n.val ∧ n.val ≤ 0xfffe)) :
    layout.NativeWire.impl.setup q = ok (.Err .Identifier) :=
  protected_setup_out_of_range_identifier q n hprot hagr hal hreg hout

theorem native_wire_ceiling_refines (w : layout.NativeWire) (p : Native.NativeProfile)
    (q : layout.WireSetup) (m : Mode) (a : Agreement) (hs : SetupOf p q m a)
    (hw : layout.NativeWire.impl.setup q = ok (.Ok w)) :
    ∃ c, layout.NativeWire.impl.ceiling w = ok c ∧ c = q.ceiling ∧
      (header m ≠ 0 → extent a (header m) ≤ c.max_octets.val) :=
  wire_ceiling_refines w p q m a hs hw

theorem native_wire_layout_refines (w : layout.NativeWire) (m : Mode) (a : Agreement) (hw : WireOf w m a) :
    ∃ l, layout.NativeWire.impl.layout w = ok l ∧ LayoutOf l a :=
  wire_layout_refines w m a hw

theorem native_wire_profile_refines (w : layout.NativeWire) (m : Mode) (a : Agreement) (hw : WireOf w m a) :
    ∃ p, layout.NativeWire.impl.profile w = ok p ∧ ProfileOf p m :=
  wire_profile_refines w m a hw

theorem native_wire_encoding_id_refines (w : layout.NativeWire) (m : Mode) (a : Agreement) (hw : WireOf w m a) :
    ∃ n, layout.NativeWire.impl.encoding_id w = ok n ∧ n.val = a.encoding :=
  wire_encoding_refines w m a hw

theorem native_wire_access_refines (w : layout.NativeWire) (m : Mode) (a : Agreement) (hw : WireOf w m a) :
    ∃ p, layout.NativeWire.impl.access w = ok p ∧ absPath p = a.path :=
  wire_access_refines w m a hw

theorem native_wire_matches_writer_refines (w : layout.NativeWire) (ev : view.WriterEvidence) (m : Mode)
    (a : Agreement) (wr : Writer) (hw : WireOf w m a)
    (hwr : WriterOf w.writer.fingerprint a (some ev) (some wr)) :
    ∃ b, layout.NativeWire.impl.matches_writer w ev = ok b ∧ b = matchesWriter a wr :=
  ⟨_, matches_writer_refines w ev m a wr hw hwr, rfl⟩

theorem native_wire_value_identity_refines (w : layout.NativeWire) (rf : view.ArrivalFrame) (m : Mode)
    (a : Agreement) (f : Frame) (hw : WireOf w m a) (hf : FrameOf rf f)
    (hwr : WriterOf w.writer.fingerprint a rf.writer f.writer) :
    ∃ r, layout.NativeWire.impl.value_identity w rf = ok r ∧
      (judgedAddress a f + offset a (header m) ≤ U64.max →
        ExRel (fun (u v : Unit) => u = v) r (valueIdentity m a f)) ∧
      (U64.max < judgedAddress a f + offset a (header m) →
        r = .Err .Writer ∨ r = .Err .Storage) :=
  value_identity_refines w rf m a f hw hf hwr

/-- Common pre-admission screening refines `Native.assessWithAge` / `Rpc.screen` / `Native.borrow`
across all four route profiles (`Plain`, `Topic`, `Request`, `Response`). -/
theorem native_wire_screen_refines (w : layout.NativeWire) (rf : view.ArrivalFrame)
    (g : arrival.ScreenCheck) (m : Mode) (a : Agreement) (f : Frame) (wait : Wait)
    (created ttl : Option Nat)
    (hw : WireOf w m a) (hf : FrameOf rf f) (hg : ScreenCheckOf g m f wait created ttl) :
    ∃ r, layout.NativeWire.impl.screen w rf g = ok r ∧
      match r with
      | .Ok sa => sa.wire = w ∧ sa.frame = rf ∧ ScreenedOf sa m a f wait created ttl
      | .Err e =>
          ∃ why, absBorrowError e = some why ∧
            (assessWithAge m a f (wallReading wait) (fun _ => eventOK m wait) created ttl).outcome =
              .error why ∧
            (Native.borrow m a f wait created ttl).loan = none :=
  wire_screen_refines w rf g m a f wait created ttl hw hf hg

/-- Unconditionally, protected `NativeWire::screen` refuses undeclared sender membership. -/
theorem native_wire_screen_protected_refuses_nonmember (w : layout.NativeWire)
    (rf : view.ArrivalFrame) (g : arrival.ScreenCheck)
    (hprot : headerOf w.route_profile ≠ 0) (hsender : g.sender = .Undeclared)
    (htie : w.route_profile = .Response → g.call_tie = .Matched) :
    layout.NativeWire.impl.screen w rf g = ok (.Err .Membership) :=
  wire_screen_protected_refuses_nonmember w rf g hprot hsender htie

/-- Unconditionally, protected `NativeWire::screen` never accepts an absent payload or
mismatched packet encoding identifier. -/
theorem native_wire_screen_protected_refuses_mismatch (w : layout.NativeWire)
    (rf : view.ArrivalFrame) (g : arrival.ScreenCheck) (sa : arrival.ScreenedArrival)
    (hprot : headerOf w.route_profile ≠ 0)
    (hbad : rf.presence = .Absent ∨ rf.encoding_id ≠ w.encoding_raw) :
    layout.NativeWire.impl.screen w rf g ≠ ok (.Ok sa) :=
  wire_screen_protected_refuses_mismatch w rf g sa hprot hbad

theorem native_wire_precopy_refines (w : layout.NativeWire) (rf : view.ArrivalFrame) (m : Mode)
    (a : Agreement) (f : Frame) (hw : WireOf w m a) (hf : FrameOf rf f)
    (hwr : WriterOf w.writer.fingerprint a rf.writer f.writer) (hrng : RangeSafe a f) :
    ∃ r, layout.NativeWire.impl.precopy w rf = ok r ∧
      ExRel (fun x y => x.wire = w ∧ x.frame = rf ∧ absAdmitted x.extent = y ∧ x.screened = false)
        r (admission m a f) ∧
      (setup a (header m) = none →
        ExRel (fun x y => x.wire = w ∧ x.frame = rf ∧ absAdmitted x.extent = y ∧ x.screened = false) r
          (Native.precopy m a f)) := by
  obtain ⟨r, hr, h⟩ := precopy_admission w rf m a f hw hf hwr hrng
  exact ⟨r, hr, h, fun hs => by rw [precopy_eq_admission m a f hs]; exact h⟩

theorem screened_arrival_precopy_refines (sa : arrival.ScreenedArrival) (m : Mode)
    (a : Agreement) (f : Frame) (hw : WireOf sa.wire m a) (hf : FrameOf sa.frame f)
    (hwr : WriterOf sa.wire.writer.fingerprint a sa.frame.writer f.writer) (hrng : RangeSafe a f) :
    ∃ r, arrival.ScreenedArrival.impl.precopy sa = ok r ∧
      ExRel (fun x y => x.wire = sa.wire ∧ x.frame = sa.frame ∧ absAdmitted x.extent = y ∧
        x.screened = true) r (admission m a f) ∧
      (setup a (header m) = none →
        ExRel (fun x y => x.wire = sa.wire ∧ x.frame = sa.frame ∧ absAdmitted x.extent = y ∧
          x.screened = true) r (Native.precopy m a f)) := by
  obtain ⟨r, hr, h⟩ := screened_precopy_admission sa m a f hw hf hwr hrng
  exact ⟨r, hr, h, fun hs => by rw [precopy_eq_admission m a f hs]; exact h⟩

/-- An image of any length other than the frame's payload (or `< 48` octets on response
`HeaderOnly`/`EqualExtent` branches) is refused with `Length`. Otherwise the result refines live
`Native.postcopy`. Only failure restores the original pending descriptor. -/
theorem pending_arrival_postcopy_refines (pa : arrival.PendingArrival) (image : Slice U8) (m : Mode)
    (a : Agreement) (f : Frame) (hw : WireOf pa.wire m a) (hf : FrameOf pa.frame f)
    (hwr : WriterOf pa.wire.writer.fingerprint a pa.frame.writer f.writer)
    (hinner : judgedAddress a f + offset a (header m) ≤ U64.max) :
    ∃ r, arrival.PendingArrival.impl.postcopy pa image = ok (withRetry pa r) ∧
      ((oct image).length ≠ f.packet.bytes.length → r = .Err .Length) ∧
      ((pa.extent = .HeaderOnly ∨ pa.extent = .EqualExtent) → (oct image).length < 48 → r = .Err .Length) ∧
      ((oct image).length = f.packet.bytes.length →
        ((pa.extent = .HeaderOnly ∨ pa.extent = .EqualExtent) → 48 ≤ (oct image).length) →
        ExRel (fun x br => ImageRel image m a f x br ∧ x.screened = pa.screened) r
          (Native.postcopy m a f (absAdmitted pa.extent) (oct image))) :=
  postcopy_refines pa image m a f hw hf hwr hinner

theorem native_wire_preflight_refines (w : layout.NativeWire) (rf : view.ArrivalFrame)
    (payload : Slice U8) (m : Mode) (a : Agreement) (f : Frame) (hw : WireOf w m a)
    (hf : FrameOf rf f) (hwr : WriterOf w.writer.fingerprint a rf.writer f.writer)
    (hrng : RangeSafe a f) :
    ∃ r, layout.NativeWire.impl.preflight w rf payload = ok r ∧
      ((oct payload).length ≠ f.packet.bytes.length → ∃ e, r = .Err e) ∧
      (f.packet.bytes = oct payload → ExRel (fun x br => ImageRel payload m a f x br ∧ x.screened = false) r
        (admission m a f >>= fun x => Native.postcopy m a f x f.packet.bytes)) ∧
      (f.packet.bytes = oct payload → setup a (header m) = none →
        ExRel (fun x br => ImageRel payload m a f x br ∧ x.screened = false) r (Native.preflight m a f)) := by
  obtain ⟨r, hr, hbad, hgood⟩ := preflight_refines w rf payload m a f hw hf hwr hrng
  exact ⟨r, hr, hbad, hgood, fun hb hs => by rw [preflight_eq_admission m a f hs]; exact hgood hb⟩

theorem screened_arrival_preflight_refines (sa : arrival.ScreenedArrival) (payload : Slice U8)
    (m : Mode) (a : Agreement) (f : Frame) (hw : WireOf sa.wire m a) (hf : FrameOf sa.frame f)
    (hwr : WriterOf sa.wire.writer.fingerprint a sa.frame.writer f.writer) (hrng : RangeSafe a f) :
    ∃ r, arrival.ScreenedArrival.impl.preflight sa payload = ok r ∧
      ((oct payload).length ≠ f.packet.bytes.length → ∃ e, r = .Err e) ∧
      (f.packet.bytes = oct payload → ExRel (fun x br => ImageRel payload m a f x br ∧ x.screened = true) r
        (admission m a f >>= fun x => Native.postcopy m a f x f.packet.bytes)) ∧
      (f.packet.bytes = oct payload → setup a (header m) = none →
        ExRel (fun x br => ImageRel payload m a f x br ∧ x.screened = true) r (Native.preflight m a f)) := by
  obtain ⟨r, hr, hbad, hgood⟩ := screened_preflight_refines sa payload m a f hw hf hwr hrng
  exact ⟨r, hr, hbad, hgood, fun hb hs => by rw [preflight_eq_admission m a f hs]; exact hgood hb⟩

/-! ## `arrival` -/

theorem pending_arrival_extent_refines (w : layout.NativeWire) (rf : view.ArrivalFrame) (m : Mode)
    (a : Agreement) (f : Frame) (hw : WireOf w m a) (hf : FrameOf rf f)
    (hwr : WriterOf w.writer.fingerprint a rf.writer f.writer) (hrng : RangeSafe a f)
    (hs : setup a (header m) = none)
    (pa : arrival.PendingArrival) (hpa : layout.NativeWire.impl.precopy w rf = ok (.Ok pa)) :
    ∃ x, arrival.PendingArrival.impl.extent pa = ok x ∧ Native.precopy m a f = .ok (absAdmitted x) := by
  obtain ⟨r, hr, _, h⟩ := native_wire_precopy_refines w rf m a f hw hf hwr hrng
  rw [hpa] at hr; simp only [ok.injEq] at hr; subst hr
  refine ⟨_, rfl, ?_⟩
  have h := h hs
  cases hP : Native.precopy m a f <;> simp only [hP, ExRel] at h
  rw [h.2.2.1]

theorem pending_arrival_is_screened_refines (pa : arrival.PendingArrival) (m : Mode) (a : Agreement)
    (f : Frame) (hscr : pa.screened = true → Native.Screened m a f) :
    ∃ b, arrival.PendingArrival.impl.is_screened pa = ok b ∧ b = pa.screened ∧
      (b = true → Native.Screened m a f) :=
  ⟨pa.screened, rfl, rfl, hscr⟩

theorem admitted_arrival_image_refines (x : arrival.AdmittedArrival) (m : Mode) (a : Agreement)
    (f : Frame) (hx : ArrivalOf x m a f) :
    ∃ s, arrival.AdmittedArrival.impl.image x = ok s ∧ s = x.image ∧
      (oct s).length = f.packet.bytes.length := ⟨_, rfl, rfl, hx.2.2.2⟩

theorem admitted_arrival_branch_refines (x : arrival.AdmittedArrival) (image : Slice U8) (m : Mode)
    (a : Agreement) (f : Frame) (br : Branch) (hx : ImageRel image m a f x br) :
    ∃ b, arrival.AdmittedArrival.impl.branch x = ok b ∧ absBranch b = br := ⟨_, rfl, hx.1⟩

theorem admitted_arrival_key_refines (x : arrival.AdmittedArrival) (m : Mode) (a : Agreement)
    (f : Frame) (hx : ArrivalOf x m a f) :
    ∃ k, arrival.AdmittedArrival.impl.key x = ok k ∧ absKey k = key f a.path := ⟨_, rfl, hx.1⟩

theorem admitted_arrival_layout_refines (x : arrival.AdmittedArrival) (m : Mode) (a : Agreement)
    (f : Frame) (hx : ArrivalOf x m a f) :
    ∃ l, arrival.AdmittedArrival.impl.layout x = ok l ∧ l.size_bytes.val = a.expected.size ∧
      l.alignment_bytes.val = a.expected.alignment := ⟨_, rfl, hx.2.1.1.symm, hx.2.1.2.symm⟩

theorem admitted_arrival_header_len_refines (x : arrival.AdmittedArrival) (m : Mode) (a : Agreement)
    (f : Frame) (hx : ArrivalOf x m a f) :
    ∃ h, arrival.AdmittedArrival.impl.header_len x = ok h ∧ h.val = header m :=
  header_len_refines x.route_profile m hx.2.2.1

theorem admitted_arrival_profile_refines (x : arrival.AdmittedArrival) (m : Mode) (a : Agreement)
    (f : Frame) (hx : ArrivalOf x m a f) :
    ∃ p, arrival.AdmittedArrival.impl.profile x = ok p ∧ ProfileOf p m :=
  ⟨_, rfl, hx.2.2.1⟩

theorem admitted_arrival_is_screened_refines (x : arrival.AdmittedArrival) (m : Mode) (a : Agreement)
    (f : Frame) (hscr : x.screened = true → Native.Screened m a f) :
    ∃ b, arrival.AdmittedArrival.impl.is_screened x = ok b ∧ b = x.screened ∧
      (b = true → Native.Screened m a f) :=
  ⟨x.screened, rfl, rfl, hscr⟩

/-! ## `layout` derived `PartialEq` -/

theorem native_layout_eq_refines (x y : layout.NativeLayout) :
    ∃ b, core.cmp.PartialEq.eq layout.NativeLayout.Insts.CoreCmpPartialEqNativeLayout x y = ok b ∧
      (b = true ↔ x = y) :=
  native_layout_eq_spec x y

theorem layout_extent_eq_refines (x y : layout.LayoutExtent) :
    ∃ b, core.cmp.PartialEq.eq layout.LayoutExtent.Insts.CoreCmpPartialEqLayoutExtent x y = ok b ∧
      (b = true ↔ x = y) :=
  layout_extent_eq_spec x y

theorem native_wire_error_eq_refines (x y : layout.NativeWireError) :
    ∃ b, core.cmp.PartialEq.eq layout.NativeWireError.Insts.CoreCmpPartialEqNativeWireError x y = ok b ∧
      (b = true ↔ x = y) :=
  native_wire_error_eq_spec x y

/-! ## `lease` -/

theorem lease_owner_release_refines (o : lease.ReturnStatus) (t : lease.ReturnTiming) :
    ∃ r, lease.ReturnStatus.impl.release o t = ok r ∧ absOwner r = Rpc.returnOwner (absOwner o) (immediateB t) :=
  owner_release_refines o t

theorem deadline_bound_is_timely_refines {c : Clock} (b : lease.DeadlineBound) :
    ∃ r, lease.DeadlineBound.impl.is_timely b = ok r ∧ r = timely (absBound (c := c) b) :=
  ⟨_, is_timely_eq b, rfl⟩

theorem lease_wait_is_live_refines (w : lease.WaitPolicy) :
    ∃ r, lease.WaitPolicy.impl.is_live w = ok r ∧ r = (absWait w).live :=
  ⟨_, is_live_eq w, rfl⟩

theorem lease_wait_advance_refines (w : lease.WaitPolicy) (s : lease.WaitSignal) :
    ∃ p, lease.WaitPolicy.impl.advance w s = ok p ∧ absProgress p = Native.advance (absWait w) (absSignal s) :=
  ⟨_, advance_eq w s, absProgress_conc _⟩

theorem lease_wait_wall_reading_refines (w : lease.WaitPolicy) :
    ∃ r, lease.WaitPolicy.impl.wall_reading w = ok r ∧ r.map (·.val) = wallReading (absWait w) :=
  wall_reading_refines w

theorem lease_progress_settle_refines (p : lease.WaitProgress) (w : lease.WaitPolicy) (s : lease.WaitSignal) :
    ∃ q, lease.WaitProgress.impl.settle p w s = ok q ∧
      absProgress q = Native.settle (absProgress p) (absWait w) (absSignal s) :=
  ⟨_, settle_eq p w s, absProgress_conc _⟩

theorem lease_progress_settle_nested_refines (p : lease.WaitProgress) (w : lease.WaitPolicy)
    (n : lease.WaitProgress) :
    ∃ q, lease.WaitProgress.impl.settle_nested p w n = ok q ∧
      absProgress q = settleNested (absProgress p) (absWait w) (absProgress n) :=
  ⟨_, settle_nested_eq p w n, absProgress_conc _⟩

theorem lease_progress_is_failed_refines (p : lease.WaitProgress) :
    ∃ b, lease.WaitProgress.impl.is_failed p = ok b ∧ b = (absProgress p).isFailed :=
  ⟨_, is_failed_eq p, rfl⟩

theorem lease_key_for_frame_refines (rf : view.ArrivalFrame) (p : view.AccessPath) (f : Frame)
    (hf : FrameOf rf f) :
    ∃ k, lease.StorageKey.impl.for_frame rf p = ok k ∧ absKey k = key f (absPath p) :=
  key_for_frame_refines rf p f hf

theorem lease_key_base_refines (k : lease.StorageKey) :
    ∃ r, lease.StorageKey.impl.base k = ok r ∧ r.val = (absKey k).base := key_base_refines k

theorem lease_key_generation_refines (k : lease.StorageKey) :
    ∃ r, lease.StorageKey.impl.generation k = ok r ∧ r.val = (absKey k).generation := key_generation_refines k

theorem lease_key_backing_refines (k : lease.StorageKey) :
    ∃ r, lease.StorageKey.impl.backing k = ok r ∧ r.val = (absKey k).backing := key_backing_refines k

/-- No screen, no lease. No setup, identity or spec assumptions are needed here. -/
theorem native_lease_issue_unscreened (x : arrival.AdmittedArrival) (hu : x.screened = false) :
    lease.NativeLease.impl.issue_plain x = ok (.Err .Unscreened) :=
  issue_unscreened x hu

/-- All three protected routes refuse for every image, branch, key and layout. -/
theorem native_lease_issue_protected (x : arrival.AdmittedArrival) (hp : x.route_profile ≠ .Plain) :
    lease.NativeLease.impl.issue_plain x =
      ok (.Err (if x.screened then .ProtectedProfile else .Unscreened)) :=
  issue_protected x hp

/-- Plain has exactly one wire outcome. Relate the initial loan to the admitted
octets, backing identity, owner, agreement and header size of the same transaction. -/
theorem native_lease_issue_plain_refines (x : arrival.AdmittedArrival)
    (a : Agreement) (f : Frame) (w : Wait) (created ttl : Option Nat)
    (hx : ArrivalOf x .plain a f) (hb : oct x.image = f.packet.bytes)
    (hpre : Native.preflight .plain a f = .ok (absBranch x.branch))
    (hs : x.screened = true) (hscr : ScreenedSpec .plain a f w created ttl) :
    ∃ n v l, lease.NativeLease.impl.issue_plain x = ok (.Ok n) ∧
      (Native.borrow .plain a f w created ttl).loan = some (v, l) ∧
      n.holder = .Held ∧ LeaseOf n l ∧ l.bytes = oct x.image ∧ l.path = a.path :=
  issue_plain_refines x a f w created ttl hx hb hpre hs hscr

/-- Common screening and native admission agree across all profiles against live `Native.borrow`.
Plain issuance refines the live loan; protected issuance refuses at the Profile 1 boundary. -/
theorem native_borrow_pipeline_refines (w : layout.NativeWire) (rf : view.ArrivalFrame)
    (g : arrival.ScreenCheck) (payload : Slice U8)
    (m : Mode) (a : Agreement) (f : Frame) (wait : Wait) (created ttl : Option Nat)
    (hw : WireOf w m a) (hs : setup a (header m) = none) (hf : FrameOf rf f)
    (hwr : WriterOf w.writer.fingerprint a rf.writer f.writer)
    (hrng : RangeSafe a f)
    (hb : f.packet.bytes = oct payload)
    (hg : ScreenCheckOf g m f wait created ttl) :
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
  borrow_pipeline_refines w rf g payload m a f wait created ttl hw hs hf hwr hrng hb hg

theorem native_lease_release_refines (n : lease.NativeLease) (t : lease.ReturnTiming) (l : Lease)
    (hl : LeaseOf n l) :
    ∃ r, lease.NativeLease.impl.release n t = ok r ∧ LeaseOf r (Native.release l (immediateB t)) :=
  lease_release_refines n t l hl

theorem native_lease_key_refines (n : lease.NativeLease) (l : Lease) (hl : LeaseOf n l) :
    ∃ k, lease.NativeLease.impl.key n = ok k ∧ absKey k = l.identity := lease_key_refines n l hl

theorem native_lease_owner_refines (n : lease.NativeLease) (l : Lease) (hl : LeaseOf n l) :
    ∃ o, lease.NativeLease.impl.owner n = ok o ∧ absOwner o = l.owner := lease_owner_refines n l hl

theorem native_lease_layout_refines (n : lease.NativeLease) (l : Lease) (hl : LeaseOf n l) :
    ∃ x, lease.NativeLease.impl.layout n = ok x ∧ x.size_bytes.val = l.layout.size ∧
      x.alignment_bytes.val = l.layout.alignment := lease_layout_refines n l hl

theorem native_lease_header_len_refines (n : lease.NativeLease) (l : Lease) (hl : LeaseOf n l) :
    ∃ h, lease.NativeLease.impl.header_len n = ok h ∧ h.val = l.headerLen := lease_header_len_refines n l hl

theorem transmit_path_forwarding_ok_refines (t : lease.TransmitPath) (l : layout.NativeLayout) (h : U32)
    (a : Agreement) (hl : LayoutOf l a) :
    ∃ b, lease.TransmitPath.impl.forwarding_ok t l h = ok b ∧ b = forwardingOK a h.val (absTransport t) :=
  ⟨_, forwarding_ok_refines t l h a hl, rfl⟩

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
  grant_refines s w path t m a hs hw

theorem transmit_state_write_once_refines (s : lease.TransmitState) (w : layout.NativeWire) (frame : Slice U8)
    (t : Tx) (m : Mode) (a : Agreement) (hs : TxRel s t) (hw : WireOf w m a)
    (hal : 0 < a.expected.alignment)
    (hpart : (layoutPartition a (header m)).isSome) :
    ∃ r, lease.TransmitState.impl.write_once s w frame = ok r ∧
      TxResult r (writeAdmitted t a (header m) (oct frame)) ∧
      (setup a (header m) = none → TxResult r (writeOnce t a (header m) (oct frame))) ∧
      (r = .Err .WrongPhase ↔ ∀ p n, s ≠ .Granted p n) := by
  obtain ⟨r, hr, h, hw'⟩ := write_once_refines s w frame t m a hs hw hal hpart
  exact ⟨r, hr, h, fun hn => by rw [writeOnce_eq_writeAdmitted t a _ _ hn]; exact h, hw'⟩

theorem transmit_state_transmit_refines (s : lease.TransmitState) (t : Tx) (hs : TxRel s t) :
    ∃ r, lease.TransmitState.impl.transmit s = ok r ∧ TxResult r (Native.transmit t) ∧
      (r = .Err .WrongPhase ↔ ∀ p w br, s ≠ .Initialized p w br) :=
  transmit_refines s t hs

theorem transmit_state_abandon_refines (s : lease.TransmitState) (t : Tx) (hs : TxRel s t) :
    ∃ r, lease.TransmitState.impl.abandon s = ok r ∧ TxResult r (abandon t) :=
  abandon_refines s t hs

theorem staging_buffer_stage_refines (src : Slice U8) :
    ∃ r, lease.StagingBuffer.impl.stage src = ok r ∧
      match r with
      | none => (oct src).length ≠ 48
      | some b => octA b.header_image = oct src :=
  stage_refines src

theorem staging_buffer_image_refines (b : lease.StagingBuffer) :
    ∃ s, lease.StagingBuffer.impl.image b = ok s ∧ oct s = octA b.header_image :=
  image_refines b

theorem staging_buffer_select_branch_refines (b : lease.StagingBuffer) :
    ∃ br, lease.StagingBuffer.impl.select_branch b = ok br ∧
      absBranch br = Native.AdmittedExtent.branch .tie (octA b.header_image) :=
  select_branch_refines b

theorem lease_owner_eq_refines (x y : lease.ReturnStatus) :
    ∃ b, core.cmp.PartialEq.eq lease.ReturnStatus.Insts.CoreCmpPartialEqReturnStatus x y = ok b ∧
      (b = true ↔ x = y) :=
  lease_owner_eq_spec x y

theorem lease_progress_eq_refines (x y : lease.WaitProgress) :
    ∃ b, core.cmp.PartialEq.eq lease.WaitProgress.Insts.CoreCmpPartialEqWaitProgress x y = ok b ∧
      (b = true ↔ x = y) :=
  lease_progress_eq_spec x y

theorem lease_key_eq_refines (x y : lease.StorageKey) :
    ∃ b, core.cmp.PartialEq.eq lease.StorageKey.Insts.CoreCmpPartialEqStorageKey x y = ok b ∧
      (b = true ↔ x = y) :=
  lease_key_eq_spec x y

/-! ## `view` and `UPProtocol.Spec.Profile.Wires.Native` bridges -/

theorem peer_compatibility_is_eligible_refines (p : view.PeerCompatibility) :
    ∃ b, view.PeerCompatibility.impl.is_eligible p = ok b ∧ b = Trust.eligible (absTrust p) :=
  ⟨_, peer_eligible_eq p, rfl⟩

theorem arrival_frame_storage_ok_refines (rf : view.ArrivalFrame) (a : Agreement) (f : Frame)
    (hf : FrameOf rf f) :
    ∃ b, view.ArrivalFrame.impl.storage_ok rf = ok b ∧
      b = (storageOK a f && decide (f.base + f.capacity ≤ U64.max)) :=
  ⟨_, storage_ok_refines rf a f hf, rfl⟩

theorem direct_view_check_permits_refines (d : view.DirectAccessCheck) (a : Agreement) (f : Frame)
    (hx : f.exclusive = exclusiveB d.exclusion) :
    ∃ b, view.DirectAccessCheck.impl.permits d = ok b ∧ b = permitted (.direct (absTrust d.peer)) a f :=
  direct_view_permits_refines d a f hx

theorem access_path_is_eligible_refines (p : view.AccessPath) (l : layout.NativeLayout) (h : U32)
    (s : Option copy_plan.CopyService) (a : Agreement) (hl : LayoutOf l a) (hp : a.path = absPath p)
    (hs : a.copyService = absService s) :
    ∃ b, view.AccessPath.impl.is_eligible p l h s = ok b ∧
      b = (eligiblePath a h.val &&
        match p with
        | .Direct _ => true
        | .PrivateCopy c => decide (c.destination.val + c.capacity.val ≤ U64.max)) :=
  ⟨_, access_is_eligible_refines p l h s a hl hp hs, rfl⟩

theorem access_path_permits_refines (p : view.AccessPath) (l : layout.NativeLayout) (rf : view.ArrivalFrame)
    (s : Option copy_plan.CopyService) (a : Agreement) (f : Frame) (hl : LayoutOf l a)
    (hs : a.copyService = absService s) (hf : FrameOf rf f) :
    ∃ b, view.AccessPath.impl.permits p l rf s = ok b ∧
      b = (permitted (absPath p) a f &&
        match p with
        | .Direct _ => true
        | .PrivateCopy c =>
            decide (c.destination.val + c.capacity.val ≤ U64.max ∧ f.base + f.capacity ≤ U64.max)) :=
  ⟨_, access_permits_refines p l rf s a f hl hs hf, rfl⟩

/-- Direct bridge to live `UPProtocol.Spec.Profile.Wires.Native.legalAccessOK`. -/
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
  storage_and_permits_imply_profile_legalAccessOK ctx p l rf s a f hlim hrec hl hp hs hf hst hpm

/-- Direct bridge to live `UPProtocol.Spec.Profile.Wires.Native.pathChecks` address-range refusal. -/
theorem copy_wrap_refused_profile_path_checks
    (ctx : UPProtocol.Profile.Wires.Native.ProfileContext) (c : copy_plan.CopyPreparation)
    (l : layout.NativeLayout) (h : U32) (s : Option copy_plan.CopyService) (a : Agreement)
    (hlim : ctx.addressLimit = U64.max) (hl : LayoutOf l a)
    (hp : a.path = absPath (.PrivateCopy c)) (hs : a.copyService = absService s)
    (hres : c.reservation = .Reserved) (hsafe : c.mechanism = .RaceFree)
    (hdest0 : c.destination.val ≠ 0) (hwrap : U64.max < c.destination.val + c.capacity.val) :
    copy_plan.CopyPreparation.impl.is_eligible c l h s = ok false ∧
      UPProtocol.Profile.Wires.Native.pathChecks ctx a h.val = some (.addressRange U64.max) :=
  copy_wrap_refused_matches_profile_pathChecks ctx c l h s a hlim hl hp hs hres hsafe hdest0 hwrap

theorem access_path_judged_address_refines (p : view.AccessPath) (rf : view.ArrivalFrame) (a : Agreement)
    (f : Frame) (hp : a.path = absPath p) (hf : FrameOf rf f) :
    ∃ r, view.AccessPath.impl.judged_address p rf = ok r ∧ r.val = judgedAddress a f :=
  judged_address_refines p rf a f hp hf

/-! ## `copy_plan` -/

theorem copy_preparation_is_eligible_refines (c : copy_plan.CopyPreparation) (l : layout.NativeLayout)
    (h : U32) (s : Option copy_plan.CopyService) (a : Agreement) (hl : LayoutOf l a)
    (hp : a.path = absPath (.PrivateCopy c)) (hs : a.copyService = absService s) :
    ∃ b, copy_plan.CopyPreparation.impl.is_eligible c l h s = ok b ∧
      b = (eligiblePath a h.val && decide (c.destination.val + c.capacity.val ≤ U64.max)) :=
  ⟨_, copy_is_eligible_refines c l h s a hl hp hs, rfl⟩

theorem copy_preparation_permits_refines (c : copy_plan.CopyPreparation) (l : layout.NativeLayout)
    (rf : view.ArrivalFrame) (s : Option copy_plan.CopyService) (a : Agreement) (f : Frame)
    (hl : LayoutOf l a) (hs : a.copyService = absService s) (hf : FrameOf rf f) :
    ∃ b, copy_plan.CopyPreparation.impl.permits c l rf s = ok b ∧
      b = (permitted (absPath (.PrivateCopy c)) a f &&
        decide (c.destination.val + c.capacity.val ≤ U64.max ∧ f.base + f.capacity ≤ U64.max)) :=
  ⟨_, copy_permits_refines c l rf s a f hl hs hf, rfl⟩

theorem copy_plan_record_refines (staged : Option profile.AdmittedExtent) (len : Option U64) :
    ∃ p, copy_plan.CopyPlan.impl.record staged len = ok p ∧ p.staged = staged ∧ p.witnessed_len = len :=
  record_refines staged len

theorem copy_plan_staged_header_bytes_refines (plan : copy_plan.CopyPlan) {m : Mode} {a : Agreement} {f : Frame}
    (r : Report) (img : Option (CopyWitness m a f)) (hs : r.staged = plan.staged.map absAdmitted)
    (hi : img.map (fun w => w.image.length) = plan.witnessed_len.map (·.val)) :
    ∃ o, copy_plan.CopyPlan.impl.staged_header_bytes plan = ok o ∧ (o.map (·.val)).toList = (copyTrace r img).1 :=
  staged_header_bytes_refines plan r img hs hi

theorem copy_plan_copied_payload_bytes_refines (plan : copy_plan.CopyPlan) {m : Mode} {a : Agreement} {f : Frame}
    (r : Report) (img : Option (CopyWitness m a f)) (hs : r.staged = plan.staged.map absAdmitted)
    (hi : img.map (fun w => w.image.length) = plan.witnessed_len.map (·.val)) :
    ∃ o, copy_plan.CopyPlan.impl.copied_payload_bytes plan = ok o ∧ (o.map (·.val)).toList = (copyTrace r img).2 :=
  copied_payload_bytes_refines plan r img hs hi

/-! ## `profile` -/

theorem native_profile_header_len_refines (p : profile.NativeProfile) (m : Mode) (hp : ProfileOf p m) :
    ∃ h, profile.NativeProfile.impl.header_len p = ok h ∧ h.val = header m :=
  header_len_refines p m hp

theorem native_profile_is_supported_header_refines (len : U64) :
    ∃ b, profile.NativeProfile.impl.is_supported_header len = ok b ∧ b = supportedHeader len.val :=
  ⟨_, is_supported_header_eq len, rfl⟩

theorem native_profile_admitted_extent_refines (p : profile.NativeProfile) (l : layout.NativeLayout) (n : U64)
    (m : Mode) (a : Agreement) (hp : ProfileOf p m) (hl : LayoutOf l a) :
    ∃ x, profile.NativeProfile.impl.admitted_extent p l n = ok x ∧
      x.map absAdmitted = admittedExtent m a n.val :=
  ⟨_, admitted_extent_refines p l n m a hp hl, by cases admittedExtent m a n.val <;> simp⟩

theorem native_profile_select_response_refines (e : U64) (frame : Slice U8) :
    ∃ x, profile.NativeProfile.impl.select_response e frame = ok x ∧
      x.map absBranch = selectResponse e.val (oct frame) :=
  ⟨_, select_response_eq e frame, by cases selectResponse e.val (oct frame) <;> simp⟩

theorem native_profile_select_refines (p : profile.NativeProfile) (l : layout.NativeLayout) (frame : Slice U8)
    (m : Mode) (a : Agreement) (hp : ProfileOf p m) (hl : LayoutOf l a) :
    ∃ x, profile.NativeProfile.impl.select p l frame = ok x ∧ x.map absBranch = Native.select m a (oct frame) :=
  ⟨_, select_refines p l frame m a hp hl, by cases Native.select m a (oct frame) <;> simp⟩

theorem native_profile_write_branch_refines (p : profile.NativeProfile) (frame : Slice U8) (m : Mode)
    (hp : ProfileOf p m) :
    ∃ r, profile.NativeProfile.impl.write_branch p frame = ok r ∧
      match r with
      | .Err e => (oct frame).length < header m ∧ e = .Length
      | .Ok br => header m ≤ (oct frame).length ∧ absBranch br = writeBranch (header m) (oct frame) := by
  rw [write_branch_eq p frame, ← header_of_profile hp]
  by_cases h : frame.length < header m
  · simp only [h, ↓reduceIte]
    exact ⟨.Err .Length, rfl, by rw [oct_length]; exact h, rfl⟩
  · simp only [h, ↓reduceIte]
    exact ⟨.Ok (concBranch (writeBranch (header m) (oct frame))), rfl,
      by rw [oct_length]; omega, absBranch_conc _⟩

theorem native_profile_write_extent_refines (p : profile.NativeProfile) (l : layout.NativeLayout)
    (br : profile.AccessBranch) (m : Mode) (a : Agreement) (hp : ProfileOf p m) (hl : LayoutOf l a) :
    ∃ r, profile.NativeProfile.impl.write_extent p l br = ok r ∧ r.val = writeExtent a (header m) (absBranch br) :=
  write_extent_refines p l br m a hp hl

theorem native_profile_event_ok_refines (p : profile.NativeProfile) (w : lease.WaitPolicy) (m : Mode)
    (hp : ProfileOf p m) :
    ∃ b, profile.NativeProfile.impl.event_ok p w = ok b ∧ b = eventOK m (absWait w) :=
  ⟨_, event_ok_refines p w m hp, rfl⟩

theorem admitted_extent_branch_refines (x : profile.AdmittedExtent) (image : Slice U8) :
    ∃ r, profile.AdmittedExtent.impl.branch x image = ok r ∧
      match x, r with
      | .Value, .Ok br => absBranch br = Native.AdmittedExtent.branch .value (oct image)
      | .HeaderOnly, .Err e => (oct image).length < 48 ∧ e = .Length
      | .HeaderOnly, .Ok br => 48 ≤ (oct image).length ∧ absBranch br = Native.AdmittedExtent.branch .header (oct image)
      | .EqualExtent, .Err e => (oct image).length < 48 ∧ e = .Length
      | .EqualExtent, .Ok br => 48 ≤ (oct image).length ∧ absBranch br = Native.AdmittedExtent.branch .tie (oct image)
      | _, _ => False := by
  rw [branch_eq x image]
  cases x with
  | Value => exact ⟨.Ok .Value, rfl, rfl⟩
  | HeaderOnly =>
    by_cases h : image.length < 48
    · simp only [h, ↓reduceIte]; exact ⟨.Err .Length, rfl, by rw [oct_length]; exact h, rfl⟩
    · simp only [h, ↓reduceIte]; exact ⟨.Ok .HeaderOnly, rfl, by rw [oct_length]; omega, rfl⟩
  | EqualExtent =>
    by_cases h : image.length < 48
    · simp only [h, ↓reduceIte]; exact ⟨.Err .Length, rfl, by rw [oct_length]; exact h, rfl⟩
    · simp only [h, ↓reduceIte]
      exact ⟨.Ok (concBranch (Native.AdmittedExtent.branch .tie (oct image))), rfl,
        by rw [oct_length]; omega, absBranch_conc _⟩

theorem verified_shape_exposes_value_refines (s : profile.VerifiedShape) :
    ∃ b, profile.VerifiedShape.impl.exposes_value s = ok b ∧ b = (absShape s).value :=
  ⟨_, exposes_value_eq s, rfl⟩

theorem access_branch_eq_refines (x y : profile.AccessBranch) :
    ∃ b, core.cmp.PartialEq.eq profile.AccessBranch.Insts.CoreCmpPartialEqAccessBranch x y = ok b ∧
      (b = true ↔ x = y) :=
  access_branch_eq_spec x y

theorem admitted_extent_eq_refines (x y : profile.AdmittedExtent) :
    ∃ b, core.cmp.PartialEq.eq profile.AdmittedExtent.Insts.CoreCmpPartialEqAdmittedExtent x y = ok b ∧
      (b = true ↔ x = y) :=
  admitted_extent_eq_spec x y

end UpWireNativeCore.Headline
