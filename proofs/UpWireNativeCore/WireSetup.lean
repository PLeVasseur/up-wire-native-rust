-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Lease

/-!
# `layout::NativeWire::setup`: released-agreement setup, pre-shifted spans, and sender tables

Covers `NativeWire::setup`, `NativeWire::{covered_spans,declared_senders,is_declared_sender}`,
`spans_shift_in_bounds`, `write_shifted_spans`, `fill_shifted_spans`, `write_declared_senders`,
and `check_preshift_gap` directly against live `UPProtocol.Spec.Wires.Native.setupFor` (and
`Native.setup` at `Native.NativeProfile.v1`), proving exact span-origin pre-shifting
(`offset := (offset a h - h) + s.offset, len := s.size`) and declared-sender capture.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native

namespace UpWireNativeCore

/-- A list of `up-wire-e2e` `CoveredSpan`s equals a list of `Native.Span`s shifted forward by
`gap = offset a h - h`. -/
def SpansShifted (cs : List up_wire_e2e.profile1.CoveredSpan) (gap : Nat) (rs : List Span) : Prop :=
  cs.map (fun c => (c.offset.val, c.len.val)) = rs.map (fun s => (gap + s.offset, s.size))

/-- The deployment registry evidence agrees with the spec deployment.
When `Registered n` carries an out-of-range identifier outside `0xf000..=0xfffe`, no valid
deployment can select `n`, so `RegistryOf` pairs it with an invalid deployment (`d.valid = false`,
e.g. the singleton `⟨some n.val, []⟩`). -/
def RegistryOf : layout.RegistryState → Rpc.Deployment → Prop
  | .Registered n, d =>
      d.native = some n.val ∧ (d.valid = true ↔ 0xf000 ≤ n.val ∧ n.val ≤ 0xfffe)
  | .Unselected, d => d.valid = true ∧ d.native = none
  | .Invalid, d => d.valid = false

/-- Every `Registered n` (both inside and outside `0xf000..=0xfffe`) realizes the singleton
deployment `⟨some n.val, []⟩`, which is valid iff `0xf000 ≤ n.val ∧ n.val ≤ 0xfffe`. -/
theorem registryOf_singleton (n : U16) : RegistryOf (.Registered n) ⟨some n.val, []⟩ := by
  refine ⟨rfl, ?_⟩
  simp [Rpc.Deployment.valid, Rpc.privateGrammarsConsistent, Rpc.deploymentGrammars]

/-- The route's span table agrees with the spec release and checked leaves under live
`Native.completeFor`. Runtime span ordering and non-emptiness for positive-size layouts are
enforced directly by `check_preshift_gap`; release metadata agreement (`identity`, `encoding`,
`profile`, leaf-position equivalence) enters as an explicit Assumption of Use (AoU). -/
def SpansOf (p : Native.NativeProfile) : Option (Slice layout.FieldSpan) → Agreement → Prop
  | none, a => a.release = none
  | some spans, a =>
      spans.val.length ≤ 32 ∧
      ∃ r, a.release = some r ∧
        r.spans = spans.val.map absSpan ∧
        (∀ fs, flatten [] 0 a.expected.size a.expected.layout = some fs →
          completeFor p a r fs =
            (ordered a.expected.size 0 r.spans &&
              (decide (a.expected.size = 0) || !r.spans.isEmpty)))

/-- Convenience builder for `SpansOf` when `completeFor` holds and positive-size types carry at
least one span. -/
theorem spansOf_of_complete (p : Native.NativeProfile) (spans : Slice layout.FieldSpan)
    (a : Agreement) (r : Release)
    (hlen : spans.val.length ≤ 32)
    (hrel : a.release = some r)
    (hmap : r.spans = spans.val.map absSpan)
    (hcomp : ∀ fs, flatten [] 0 a.expected.size a.expected.layout = some fs →
      completeFor p a r fs = true)
    (hnonempty : a.expected.size = 0 ∨ spans.val.length ≠ 0) :
    SpansOf p (some spans) a := by
  refine ⟨hlen, r, hrel, hmap, fun fs hfl => ?_⟩
  have hc := hcomp fs hfl
  have hord : ordered a.expected.size 0 r.spans = true := by
    unfold completeFor at hc
    simp only [Bool.and_eq_true] at hc
    exact hc.1.2
  have hne : (decide (a.expected.size = 0) || !r.spans.isEmpty) = true := by
    rcases hnonempty with h0 | h1
    · simp [h0]
    · have hnil : spans.val ≠ [] := fun e => h1 (by simp [e])
      simp [hmap, hnil]
  rw [hc, hord, hne]; rfl

/-- A Rust setup request stands for a spec agreement on mode `m` under live `Native.NativeProfile` `p`
with non-wrapping copy-destination bounds and bounded declared-sender capacity (`≤ 16`). -/
def SetupOf (p : Native.NativeProfile) (q : layout.WireSetup) (m : Mode) (a : Agreement) : Prop :=
  p.ceiling = q.ceiling.max_octets.val ∧
    ProfileOf q.route m ∧ LayoutOf q.value_layout.value a ∧
    ((match q.value_layout.agreement with | .Matching => true | .Divergent => false) = true ↔
      a.expected = a.built) ∧
    a.encoding = q.encoding.encoding_id.val ∧ RegistryOf q.encoding.registry a.deployment ∧
    a.path = absPath q.access.path ∧ a.copyService = absService q.access.copy_service ∧
    (match q.access.path with | .Direct _ => True | .PrivateCopy c => c.destination.val + c.capacity.val ≤ U64.max) ∧
    ((match q.value_layout.declaration with | .Flattened => true | .Rejected => false) =
      (a.expected.structured && (flatten [] 0 a.expected.size a.expected.layout).isSome)) ∧
    SpansOf p q.value_layout.spans a ∧
    (headerOf q.route ≠ 0 → q.declared_senders.val.length ≤ 16) ∧
    a.peerGeneration = q.writer.generation.val ∧
    a.requiredHash = q.writer.selector.map (·.val)

/-- Rust admission results agree with spec admission results; errors name the same refusal. -/
def ExRel {α β : Type} (R : α → β → Prop) :
    core.result.Result α layout.NativeWireError → Except Refusal β → Prop
  | .Ok x, .ok y => R x y
  | .Err e, .error why => absRefusal e = some why
  | _, _ => False

@[simp] theorem exrel_ok_pure {α β : Type} (R : α → β → Prop) (x : α) (y : β) :
    ExRel R (.Ok x) (pure y : Except Refusal β) = R x y := rfl
@[simp] theorem exrel_err_throw {α β : Type} (R : α → β → Prop) (e : layout.NativeWireError) (why : Refusal) :
    ExRel R (.Err e : core.result.Result α _) (throw why : Except Refusal β) = (absRefusal e = some why) := rfl
@[simp] theorem exrel_ok_ok {α β : Type} (R : α → β → Prop) (x : α) (y : β) :
    ExRel R (.Ok x) (Except.ok y : Except Refusal β) = R x y := rfl
@[simp] theorem exrel_err_error {α β : Type} (R : α → β → Prop) (e : layout.NativeWireError) (why : Refusal) :
    ExRel R (.Err e : core.result.Result α _) (Except.error why : Except Refusal β) =
      (absRefusal e = some why) := rfl
@[simp] theorem exrel_ok_throw {α β : Type} (R : α → β → Prop) (x : α) (why : Refusal) :
    ExRel R (.Ok x) (throw why : Except Refusal β) = False := rfl
@[simp] theorem exrel_err_pure {α β : Type} (R : α → β → Prop) (e : layout.NativeWireError) (y : β) :
    ExRel R (.Err e : core.result.Result α _) (pure y : Except Refusal β) = False := rfl

@[simp] theorem except_ok_bind {ε α β : Type} (y : α) (f : α → Except ε β) :
    (Except.ok y >>= f : Except ε β) = f y := rfl
@[simp] theorem except_error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f : Except ε β) = Except.error e := rfl
@[simp] theorem except_throw_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (throw e >>= f : Except ε β) = throw e := rfl

/-! ## Pre-shift bounds, span writing, and sender table helpers -/

private theorem usize_checked_add_cases (x y : Usize) :
    (Usize.checked_add x y = none ∧ Usize.max < x.val + y.val) ∨
      (∃ z, Usize.checked_add x y = some z ∧ z.val = x.val + y.val ∧ x.val + y.val ≤ Usize.max) := by
  have h := core.num.checked_add_UScalar_bv_spec x y
  simp only [Usize.checked_add]
  split at h
  · rename_i z hz
    have hzb : z.val ≤ Usize.max := by
      have := z.hBounds
      simp only [Usize.max, Usize.numBits, UScalar.val] at this ⊢; omega
    exact Or.inr ⟨z, hz, h.2.1, by omega⟩
  · rename_i hz
    exact Or.inl ⟨hz, by rw [← UScalar.max_USize_eq]; exact h⟩

theorem spans_shift_in_bounds_loop_spec (gap : Usize) (spans : Slice layout.FieldSpan) :
    ∀ (k : Nat) (idx : Usize), spans.val.length - idx.val = k →
      layout.spans_shift_in_bounds_loop idx gap spans =
        ok (decide (∀ s ∈ spans.val.drop idx.val, gap.val + s.offset.val + s.size.val ≤ Usize.max))
  | 0, idx, hk => by
    have hi : spans.val.length ≤ idx.val := by omega
    rw [layout.spans_shift_in_bounds_loop, loop.eq_1]
    simp [layout.spans_shift_in_bounds_loop.body, core.slice.Slice.get,
      List.getElem?_eq_none hi, List.drop_eq_nil_of_le hi]
  | k + 1, idx, hk => by
    have hi : idx.val < spans.val.length := by omega
    have hdrop : spans.val.drop idx.val = spans.val[idx.val] :: spans.val.drop (idx.val + 1) :=
      List.drop_eq_getElem_cons hi
    rw [layout.spans_shift_in_bounds_loop, loop.eq_1]
    simp only [layout.spans_shift_in_bounds_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi,
      u32_to_usize_eq, bind_ok, lift]
    set sp := spans.val[idx.val]
    rcases usize_checked_add_cases gap (UScalar.cast .Usize sp.offset) with ⟨h1, hgt1⟩ | ⟨off, h1, hoff, hle1⟩
    · simp only [cast_usize_u32] at hgt1
      simp only [h1, bind_ok]
      have hbad : ¬ (∀ s ∈ spans.val.drop idx.val, gap.val + s.offset.val + s.size.val ≤ Usize.max) := by
        intro hall
        have := hall sp (by rw [hdrop]; exact List.mem_cons_self)
        omega
      rw [decide_eq_false hbad]
    · simp only [cast_usize_u32] at hoff hle1
      simp only [h1]
      rcases usize_checked_add_cases off (UScalar.cast .Usize sp.size) with ⟨h2, hgt2⟩ | ⟨endv, h2, hend, hle2⟩
      · simp only [cast_usize_u32, hoff] at hgt2
        have hnone : core.option.Option.is_none (none : Option Usize) = true := rfl
        simp only [h2, hnone, ↓reduceIte, bind_ok]
        have hbad : ¬ (∀ s ∈ spans.val.drop idx.val, gap.val + s.offset.val + s.size.val ≤ Usize.max) := by
          intro hall
          have := hall sp (by rw [hdrop]; exact List.mem_cons_self)
          omega
        rw [decide_eq_false hbad]
      · simp only [cast_usize_u32, hoff] at hend hle2
        have hsome : core.option.Option.is_none (some endv) = false := rfl
        simp only [h2, hsome, Bool.false_eq_true, ↓reduceIte, bind_ok]
        have hsucc := usize_succ idx spans.val.length hi (slice_len_le_max spans)
        have ih := spans_shift_in_bounds_loop_spec gap spans k
          (core.num.Usize.saturating_add idx 1#usize) (by omega)
        rw [hsucc] at ih
        simp only [layout.spans_shift_in_bounds_loop, layout.spans_shift_in_bounds_loop.body,
          core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
          u32_to_usize_eq, bind_ok, lift] at ih
        rw [ih]
        congr 1
        apply decide_eq_decide.mpr
        rw [hdrop]
        constructor
        · intro hall s hs
          rcases List.mem_cons.mp hs with rfl | hmem
          · exact hle2
          · exact hall s hmem
        · intro hall s hmem
          exact hall s (List.mem_cons_of_mem _ hmem)

theorem spans_shift_in_bounds_eq (gap : Usize) (spans : Slice layout.FieldSpan) :
    layout.spans_shift_in_bounds gap spans =
      ok (decide (∀ s ∈ spans.val, gap.val + s.offset.val + s.size.val ≤ Usize.max)) := by
  simpa [layout.spans_shift_in_bounds] using
    spans_shift_in_bounds_loop_spec gap spans spans.val.length 0#usize (by simp)

/-- All spans in an ordered list lie inside `size`. -/
theorem ordered_mem_bounds (size : Nat) :
    ∀ (next : Nat) (ss : List Span), ordered size next ss = true →
      ∀ s ∈ ss, s.offset + s.size ≤ size
  | _, [], _, _, hmem => by cases hmem
  | next, s :: rest, hord, x, hmem => by
    unfold ordered at hord
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hord
    rcases List.mem_cons.mp hmem with rfl | hr
    · exact hord.1.2.2
    · exact ordered_mem_bounds size _ rest hord.2 x hr

private theorem write_shifted_spans_loop_spec (gap : Usize) (spans : Slice layout.FieldSpan) :
    ∀ (k : Nat) (idx : Usize) (dest : Slice up_wire_e2e.profile1.CoveredSpan),
      spans.val.length - idx.val = k →
      spans.val.length ≤ dest.val.length →
      (∀ s ∈ spans.val, gap.val + s.offset.val + s.size.val ≤ Usize.max) →
      (∀ j, j < idx.val → ∀ (hjs : j < spans.val.length) (hjd : j < dest.val.length),
        (dest.val[j]'hjd).offset.val = gap.val + (spans.val[j]'hjs).offset.val ∧
        (dest.val[j]'hjd).len.val = (spans.val[j]'hjs).size.val) →
      ∃ dest', layout.write_shifted_spans_loop idx dest gap spans = ok dest' ∧
        dest'.val.length = dest.val.length ∧
        SpansShifted (dest'.val.take spans.val.length) gap.val (spans.val.map absSpan)
  | 0, idx, dest, hk, hlen, hbd, hprev => by
    have hi : spans.val.length ≤ idx.val := by omega
    rw [layout.write_shifted_spans_loop, loop.eq_1]
    simp only [layout.write_shifted_spans_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_none hi, bind_ok]
    refine ⟨dest, rfl, rfl, ?_⟩
    unfold SpansShifted
    apply List.ext_getElem
    · simp [hlen]
    · intro j _ h2
      have hjs : j < spans.val.length := by simp at h2; exact h2
      have hjd : j < dest.val.length := by omega
      have hp := hprev j (by omega) hjs hjd
      simp only [List.getElem_map, List.getElem_take, absSpan, Prod.mk.injEq]
      exact hp
  | k + 1, idx, dest, hk, hlen, hbd, hprev => by
    have hi : idx.val < spans.val.length := by omega
    have hid : idx.val < dest.val.length := by omega
    rw [layout.write_shifted_spans_loop, loop.eq_1]
    simp only [layout.write_shifted_spans_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi,
      core.slice.Slice.get_mut, core.slice.index.Usize.get_mut,
      List.getElem?_eq_getElem hid, u32_to_usize_eq, bind_ok, lift]
    set sp := spans.val[idx.val]
    set newSpan : up_wire_e2e.profile1.CoveredSpan :=
      { offset := core.num.Usize.saturating_add gap (UScalar.cast .Usize sp.offset),
        len := UScalar.cast .Usize sp.size }
    set dest1 := dest.set_opt idx (some newSpan)
    have hdest1_val : dest1.val = dest.val.set idx.val newSpan := by
      simp [dest1, Slice.set_opt, list_set_opt_some]
    have hdest1_len : dest1.val.length = dest.val.length := by rw [hdest1_val, List.length_set]
    have hsp_bd := hbd sp (List.getElem_mem hi)
    have hnew_off : newSpan.offset.val = gap.val + sp.offset.val := by
      change (UScalar.saturating_add gap (UScalar.cast .Usize sp.offset)).val = _
      rw [sat_add_val_of_le, cast_usize_u32]
      rw [UScalar.max_USize_eq, cast_usize_u32]; omega
    have hnew_len : newSpan.len.val = sp.size.val := cast_usize_u32 sp.size
    have hsucc := usize_succ idx spans.val.length hi (slice_len_le_max spans)
    have hprev1 : ∀ j (hj : j < (core.num.Usize.saturating_add idx 1#usize).val)
        (hjs : j < spans.val.length) (hjd : j < dest1.val.length),
        (dest1.val[j]'hjd).offset.val = gap.val + (spans.val[j]'hjs).offset.val ∧
        (dest1.val[j]'hjd).len.val = (spans.val[j]'hjs).size.val := by
      intro j hj hjs hjd
      rw [hsucc] at hj
      have hget : dest1.val[j]'hjd = (dest.val.set idx.val newSpan)[j]'(by rw [← hdest1_val]; exact hjd) := by
        simp [hdest1_val]
      rw [hget, List.getElem_set]
      split
      · rename_i heq; subst heq; exact ⟨hnew_off, hnew_len⟩
      · rename_i hne; exact hprev j (by omega) hjs (by omega)
    obtain ⟨dest', hloop, hlen', hshift⟩ :=
      write_shifted_spans_loop_spec gap spans k (core.num.Usize.saturating_add idx 1#usize) dest1
        (by omega) (by omega) hbd hprev1
    refine ⟨dest', ?_, by omega, hshift⟩
    simpa [layout.write_shifted_spans_loop, layout.write_shifted_spans_loop.body,
      core.slice.Slice.get, core.slice.index.Usize.get, core.slice.Slice.get_mut,
      core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq, u32_to_usize_eq,
      bind_ok, lift, dest1, newSpan, sp] using hloop

theorem write_shifted_spans_spec (dest : Slice up_wire_e2e.profile1.CoveredSpan)
    (gap : Usize) (spans : Slice layout.FieldSpan)
    (hlen : spans.val.length ≤ dest.val.length)
    (hbd : ∀ s ∈ spans.val, gap.val + s.offset.val + s.size.val ≤ Usize.max) :
    ∃ dest', layout.write_shifted_spans dest gap spans = ok dest' ∧
      dest'.val.length = dest.val.length ∧
      SpansShifted (dest'.val.take spans.val.length) gap.val (spans.val.map absSpan) :=
  write_shifted_spans_loop_spec gap spans spans.val.length 0#usize dest (by simp) hlen hbd
    (fun j hj => by simp at hj)

theorem fill_shifted_spans_spec (dest : Slice up_wire_e2e.profile1.CoveredSpan)
    (gap : Usize) (spans : Slice layout.FieldSpan)
    (hlen : spans.val.length ≤ dest.val.length)
    (hbd : ∀ s ∈ spans.val, gap.val + s.offset.val + s.size.val ≤ Usize.max) :
    ∃ dest', layout.fill_shifted_spans dest gap (some spans) = ok (Slice.len spans, dest') ∧
      dest'.val.length = dest.val.length ∧
      SpansShifted (dest'.val.take spans.val.length) gap.val (spans.val.map absSpan) := by
  obtain ⟨dest', hd, hl, hs⟩ := write_shifted_spans_spec dest gap spans hlen hbd
  exact ⟨dest', by simp [layout.fill_shifted_spans, hd], hl, hs⟩

private theorem write_declared_senders_loop_spec (senders : Slice up_wire_e2e.data_id.DataId) :
    ∀ (k : Nat) (idx : Usize) (dest : Slice up_wire_e2e.data_id.DataId),
      senders.val.length - idx.val = k →
      senders.val.length ≤ dest.val.length →
      (∀ j, j < idx.val → ∀ (hjs : j < senders.val.length) (hjd : j < dest.val.length),
        dest.val[j]'hjd = senders.val[j]'hjs) →
      ∃ dest', layout.write_declared_senders_loop idx dest senders = ok dest' ∧
        dest'.val.length = dest.val.length ∧
        dest'.val.take senders.val.length = senders.val
  | 0, idx, dest, hk, hlen, hprev => by
    have hi : senders.val.length ≤ idx.val := by omega
    rw [layout.write_declared_senders_loop, loop.eq_1]
    simp only [layout.write_declared_senders_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_none hi, bind_ok]
    refine ⟨dest, rfl, rfl, ?_⟩
    apply List.ext_getElem
    · simp [hlen]
    · intro j _ h2
      simp only [List.getElem_take]
      exact hprev j (by omega) h2 (by omega)
  | k + 1, idx, dest, hk, hlen, hprev => by
    have hi : idx.val < senders.val.length := by omega
    have hid : idx.val < dest.val.length := by omega
    rw [layout.write_declared_senders_loop, loop.eq_1]
    simp only [layout.write_declared_senders_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi,
      core.slice.Slice.get_mut, core.slice.index.Usize.get_mut,
      List.getElem?_eq_getElem hid, bind_ok, lift]
    set dest1 := dest.set_opt idx (some (senders.val[idx.val]'hi))
    have hdest1_val : dest1.val = dest.val.set idx.val (senders.val[idx.val]'hi) := by
      simp [dest1, Slice.set_opt, list_set_opt_some]
    have hdest1_len : dest1.val.length = dest.val.length := by rw [hdest1_val, List.length_set]
    have hsucc := usize_succ idx senders.val.length hi (slice_len_le_max senders)
    have hprev1 : ∀ j (hj : j < (core.num.Usize.saturating_add idx 1#usize).val)
        (hjs : j < senders.val.length) (hjd : j < dest1.val.length),
        dest1.val[j]'hjd = senders.val[j]'hjs := by
      intro j hj hjs hjd
      rw [hsucc] at hj
      have hget : dest1.val[j]'hjd =
          (dest.val.set idx.val (senders.val[idx.val]'hi))[j]'(by rw [← hdest1_val]; exact hjd) := by
        simp [hdest1_val]
      rw [hget, List.getElem_set]
      split
      · rename_i heq; subst heq; rfl
      · rename_i hne; exact hprev j (by omega) hjs (by omega)
    obtain ⟨dest', hloop, hlen', htake⟩ :=
      write_declared_senders_loop_spec senders k (core.num.Usize.saturating_add idx 1#usize) dest1
        (by omega) (by omega) hprev1
    refine ⟨dest', ?_, by omega, htake⟩
    simpa [layout.write_declared_senders_loop, layout.write_declared_senders_loop.body,
      core.slice.Slice.get, core.slice.index.Usize.get, core.slice.Slice.get_mut,
      core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq, bind_ok, lift, dest1] using hloop

theorem write_declared_senders_spec (dest : Slice up_wire_e2e.data_id.DataId)
    (senders : Slice up_wire_e2e.data_id.DataId) (hlen : senders.val.length ≤ dest.val.length) :
    ∃ dest', layout.write_declared_senders dest senders = ok dest' ∧
      dest'.val.length = dest.val.length ∧
      dest'.val.take senders.val.length = senders.val :=
  write_declared_senders_loop_spec senders senders.val.length 0#usize dest (by simp) hlen
    (fun j hj => by simp at hj)

/-- When a layout's outer extent fits `2 ^ 32 - 1` (as guaranteed by the setup ceiling check),
`check_preshift_gap` succeeds iff `spans_opt = some spans`, `spans.len ≤ 32`, `spans_ordered`,
and `size > 0 → !spans.isEmpty`, returning exact `gap = offset - header`. -/
theorem check_preshift_gap_spec (value : layout.NativeLayout) (header : U32)
    (spans_opt : Option (Slice layout.FieldSpan)) (a : Agreement) (hl : LayoutOf value a)
    (hal : 0 < a.expected.alignment)
    (hext : extent a header.val < 2 ^ 32) :
    ∃ r, layout.check_preshift_gap value header spans_opt = ok r ∧
      match r with
      | .Ok gap =>
          ∃ spans, spans_opt = some spans ∧
            spans.val.length ≤ 32 ∧
            ordered a.expected.size 0 (spans.val.map absSpan) = true ∧
            (a.expected.size = 0 ∨ spans.val.length ≠ 0) ∧
            gap.val = offset a header.val - header.val ∧
            (∀ s ∈ spans.val, gap.val + s.offset.val + s.size.val ≤ Usize.max)
      | .Err e =>
          e = .Spans ∧
          match spans_opt with
          | none => True
          | some spans =>
              32 < spans.val.length ∨
              ordered a.expected.size 0 (spans.val.map absSpan) = false ∨
              (0 < a.expected.size ∧ spans.val.length = 0) := by
  unfold layout.check_preshift_gap
  cases spans_opt with
  | none => exact ⟨.Err .Spans, rfl, rfl, trivial⟩
  | some spans =>
    have hmax : layout.MAX_RELEASED_SPANS.val = 32 := by simp [layout.MAX_RELEASED_SPANS]
    by_cases hlen : Slice.len spans > layout.MAX_RELEASED_SPANS
    · have hlen' : 32 < spans.val.length := by
        have : spans.val.length > layout.MAX_RELEASED_SPANS.val := by simpa using hlen
        omega
      simp only [hlen, ↓reduceIte]
      exact ⟨.Err .Spans, rfl, rfl, Or.inl hlen'⟩
    · have hlen' : spans.val.length ≤ 32 := by
        have : ¬ spans.val.length > layout.MAX_RELEASED_SPANS.val := by simpa using hlen
        omega
      obtain ⟨bord, hbord, hbord_eq⟩ := spans_ordered_refines value spans a hl
      simp only [hlen, ↓reduceIte, hbord, bind_ok]
      cases hord : ordered a.expected.size 0 (spans.val.map absSpan) with
      | false =>
        rw [hord] at hbord_eq; subst hbord_eq
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨.Err .Spans, rfl, rfl, Or.inr (Or.inl trivial)⟩
      | true =>
        rw [hord] at hbord_eq; subst hbord_eq
        simp only [↓reduceIte, layout.NativeLayout.impl.size, bind_ok]
        have hgap_tail :
            ∃ gap : Usize,
              (do
                let i2 ← layout.NativeLayout.impl.value_offset value header
                let i3 ← layout.u32_to_u64 header
                let gap_u64 ← lift (core.num.U64.saturating_sub i2 i3)
                let o ← layout.u64_to_u32_checked gap_u64
                match o with
                | none => ok (core.result.Result.Err layout.NativeWireError.Spans)
                | some gap =>
                  let gap_usize ← layout.u32_to_usize gap
                  let b2 ← layout.spans_shift_in_bounds gap_usize spans
                  if b2 then ok (core.result.Result.Ok gap_usize)
                  else ok (core.result.Result.Err layout.NativeWireError.Spans)) = ok (.Ok gap) ∧
              gap.val = offset a header.val - header.val ∧
              (∀ s ∈ spans.val, gap.val + s.offset.val + s.size.val ≤ Usize.max) := by
          obtain ⟨voff, hvoff, hvoff_eq⟩ := value_offset_refines value header a hl
          have hgap_val : (core.num.U64.saturating_sub voff (core.convert.num.FromU64U32.from header)).val =
              offset a header.val - header.val := by
            change (UScalar.saturating_sub _ _).val = _
            rw [sat_sub_val, hvoff_eq, from_u64_u32_val]
          have hoff_le : offset a header.val ≤ extent a header.val := by unfold extent; omega
          have hoff_ge : header.val ≤ offset a header.val := by
            rw [offset_of_layout hl]
            exact roundUp_ge value.alignment_bytes.val header.val (by rw [← hl.2]; exact hal)
          obtain ⟨o, ho, hospec⟩ := u64_to_u32_checked_spec
            (core.num.U64.saturating_sub voff (core.convert.num.FromU64U32.from header))
          cases o with
          | none => rw [hgap_val] at hospec; omega
          | some g32 =>
            obtain ⟨hg32, _⟩ := hospec
            rw [hgap_val] at hg32
            have hall_bd : ∀ s ∈ spans.val,
                (UScalar.cast .Usize g32).val + s.offset.val + s.size.val ≤ Usize.max := by
              intro s hs
              have hsm : absSpan s ∈ spans.val.map absSpan := List.mem_map_of_mem hs
              have hsb := ordered_mem_bounds a.expected.size 0 (spans.val.map absSpan) hord (absSpan s) hsm
              simp only [absSpan] at hsb
              rw [cast_usize_u32, hg32]
              have hu := usize_max_ge
              unfold extent at hext
              omega
            refine ⟨UScalar.cast .Usize g32, ?_, by rw [cast_usize_u32, hg32], hall_bd⟩
            simp only [hvoff, u32_to_u64_eq, lift, bind_ok, ho, u32_to_usize_eq,
              spans_shift_in_bounds_eq, decide_eq_true hall_bd, ↓reduceIte]
        by_cases hsz : value.size_bytes > 0#u32
        · have hsz' : 0 < a.expected.size := by rw [hl.1]; simpa using hsz
          simp only [hsz, ↓reduceIte]
          have hemp : core.slice.Slice.is_empty spans = ok (decide (spans.val.length = 0)) := by
            unfold core.slice.Slice.is_empty
            simp
          rw [hemp, bind_ok]
          by_cases h0 : spans.val.length = 0
          · have hd0 : decide (spans.val.length = 0) = true := decide_eq_true h0
            rw [hd0]
            simp only [↓reduceIte]
            exact ⟨.Err .Spans, rfl, rfl, Or.inr (Or.inr ⟨hsz', h0⟩)⟩
          · have hd0 : decide (spans.val.length = 0) = false := decide_eq_false h0
            rw [hd0]
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨gap, hrun, hgv, hbd⟩ := hgap_tail
            exact ⟨.Ok gap, hrun, spans, rfl, hlen', hord, Or.inr h0, hgv, hbd⟩
        · have hsz' : a.expected.size = 0 := by
            rw [hl.1]
            have hnot : ¬ 0 < value.size_bytes.val := by simpa using hsz
            omega
          simp only [hsz, ↓reduceIte]
          obtain ⟨gap, hrun, hgv, hbd⟩ := hgap_tail
          exact ⟨.Ok gap, hrun, spans, rfl, hlen', hord, Or.inl hsz', hgv, hbd⟩

/-! ## `NativeWire` span and sender table accessors -/

theorem wire_covered_spans_spec (w : layout.NativeWire) :
    ∃ s, layout.NativeWire.impl.covered_spans w = ok s ∧ s.val = coveredSpansOf w := by
  unfold layout.NativeWire.impl.covered_spans coveredSpansOf
  simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get]
  have h32 : (Array.to_slice w.covered_spans).length = 32 := by simp [Array.to_slice]
  split
  · rename_i hle
    have hle' : w.covered_span_count.val ≤ 32 := by simpa [h32] using hle
    simp only [bind_ok, hle', ↓reduceIte]
    exact ⟨_, rfl, by simp [Array.to_slice, List.slice]⟩
  · rename_i hgt
    have hgt' : ¬ w.covered_span_count.val ≤ 32 := by simpa [h32] using hgt
    simp only [bind_ok, hgt', ↓reduceIte]
    exact ⟨_, rfl, by simp [Array.to_slice, Std.Array.empty]⟩

theorem wire_declared_senders_spec (w : layout.NativeWire) :
    ∃ s, layout.NativeWire.impl.declared_senders w = ok s ∧ s.val = declaredSendersOf w := by
  unfold layout.NativeWire.impl.declared_senders declaredSendersOf
  simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get]
  have h16 : (Array.to_slice w.declared_senders).length = 16 := by simp [Array.to_slice]
  split
  · rename_i hle
    have hle' : w.declared_sender_count.val ≤ 16 := by simpa [h16] using hle
    simp only [bind_ok, hle', ↓reduceIte]
    exact ⟨_, rfl, by simp [Array.to_slice, List.slice]⟩
  · rename_i hgt
    have hgt' : ¬ w.declared_sender_count.val ≤ 16 := by simpa [h16] using hgt
    simp only [bind_ok, hgt', ↓reduceIte]
    exact ⟨_, rfl, by simp [Array.to_slice, Std.Array.empty]⟩

private theorem is_declared_sender_loop_spec (sender : up_wire_e2e.data_id.DataId)
    (declared : Slice up_wire_e2e.data_id.DataId) :
    ∀ (k : Nat) (idx : Usize), declared.val.length - idx.val = k →
      layout.NativeWire.impl.is_declared_sender_loop idx sender declared =
        ok (decide (sender.raw.val ∈ (declared.val.drop idx.val).map (·.raw.val)))
  | 0, idx, hk => by
    have hi : declared.val.length ≤ idx.val := by omega
    rw [layout.NativeWire.impl.is_declared_sender_loop, loop.eq_1]
    simp [layout.NativeWire.impl.is_declared_sender_loop.body, core.slice.Slice.get,
      List.getElem?_eq_none hi, List.drop_eq_nil_of_le hi]
  | k + 1, idx, hk => by
    have hi : idx.val < declared.val.length := by omega
    rw [layout.NativeWire.impl.is_declared_sender_loop, loop.eq_1]
    simp only [layout.NativeWire.impl.is_declared_sender_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi, bind_ok]
    have hdrop : declared.val.drop idx.val = declared.val[idx.val] :: declared.val.drop (idx.val + 1) :=
      List.drop_eq_getElem_cons hi
    split
    · rename_i h
      have hval : (declared.val[idx.val]'hi).raw.val = sender.raw.val := congrArg UScalar.val h
      rw [hdrop]
      simp only [bind_ok, List.map_cons, List.mem_cons, hval, true_or, decide_true]
    · rename_i h
      have hne : (declared.val[idx.val]'hi).raw.val ≠ sender.raw.val :=
        fun e => h ((UScalar.eq_equiv _ _).mpr e)
      have hsucc := usize_succ idx declared.val.length hi (slice_len_le_max declared)
      have ih := is_declared_sender_loop_spec sender declared k
        (core.num.Usize.saturating_add idx 1#usize) (by omega)
      rw [hsucc] at ih
      simp only [layout.NativeWire.impl.is_declared_sender_loop,
        layout.NativeWire.impl.is_declared_sender_loop.body, core.slice.Slice.get,
        core.slice.index.Usize.get, Slice.getElem?_Usize_eq, lift, bind_ok] at ih
      simp only [lift, bind_ok]
      rw [ih, hdrop]
      simp only [List.map_cons, List.mem_cons, Ne.symm hne, false_or]

theorem wire_is_declared_sender_eq (w : layout.NativeWire) (sender : up_wire_e2e.data_id.DataId) :
    layout.NativeWire.impl.is_declared_sender w sender =
      ok (decide (sender.raw.val ∈ (declaredSendersOf w).map (·.raw.val))) := by
  unfold layout.NativeWire.impl.is_declared_sender
  obtain ⟨s, hs, hval⟩ := wire_declared_senders_spec w
  rw [hs, bind_ok, is_declared_sender_loop_spec sender s s.val.length 0#usize (by simp)]
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero, hval]

/-! ## `identifier_refused` and `NativeWire::setup` -/

/-- Unconditional Bool predicate for `identifier_refused`: on a plain route (`h = 0`) the encoding
must be `0` or in `0xf000..=0xfffe`; on a protected route (`h ≠ 0`) the registry must select the
same identifier within `0xf000..=0xfffe`. -/
def identifierRefusedProp (h enc : Nat) (reg : layout.RegistryState) : Bool :=
  if h = 0 then
    !(decide (0xf000 ≤ enc ∧ enc ≤ 0xfffe) || decide (enc = 0))
  else
    match reg with
    | .Registered native =>
        decide (native.val ≠ enc) || !decide (0xf000 ≤ native.val ∧ native.val ≤ 0xfffe)
    | .Unselected | .Invalid => true

/-- Unconditional semantics of `layout.identifier_refused` without any `RegistryOf` premise. -/
theorem identifier_refused_uncond (h : U32) (enc : U16) (reg : layout.RegistryState) :
    layout.identifier_refused h enc reg = ok (identifierRefusedProp h.val enc.val reg) := by
  unfold layout.identifier_refused identifierRefusedProp
  by_cases h0 : h.val = 0
  · have h0' : h = 0#u32 := UScalar.eq_of_val_eq (by rw [h0]; rfl)
    simp only [h0', ↓reduceIte, ite_ok, ite_true_else, ite_then_false, ok.injEq]
    apply Bool.eq_iff_iff.mpr
    simp [u16_bne_eq]
    omega
  · have h0' : ¬ h = 0#u32 := fun e => h0 (by rw [e]; rfl)
    simp only [h0', h0, ↓reduceIte]
    cases reg with
    | Registered native =>
      simp only [ite_ok, ite_true_else, ok.injEq]
      apply Bool.eq_iff_iff.mpr
      simp [u16_bne_eq]
    | Unselected => rfl
    | Invalid => rfl

theorem identifier_refused_eq (h : U32) (enc : U16) (reg : layout.RegistryState) (d : Rpc.Deployment)
    (hr : RegistryOf reg d) :
    layout.identifier_refused h enc reg =
      ok (decide ((h.val = 0 ∧ ¬(0xf000 ≤ enc.val ∧ enc.val ≤ 0xfffe ∨ enc.val = 0)) ∨
        (h.val ≠ 0 ∧ (¬d.valid = true ∨ d.native ≠ some enc.val)))) := by
  rw [identifier_refused_uncond]
  congr 1
  unfold identifierRefusedProp
  apply Bool.eq_iff_iff.mpr
  by_cases h0 : h.val = 0
  · simp [h0]
  · cases reg <;> simp only [RegistryOf] at hr
    · obtain ⟨hn, hv⟩ := hr
      simp [h0, hn, hv]
      tauto
    · obtain ⟨hv, hn⟩ := hr; simp [h0, hv, hn]
    · simp [h0, hr]

private theorem structured_implies_pow2 {i : Identity} (hs : i.structured = true) :
    0 < i.alignment ∧ (i.alignment &&& (i.alignment - 1)) = 0 := by
  unfold Identity.structured at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  exact ⟨hs.1.1.1, hs.1.1.2⟩

/-- Post-path setup refinement on protected routes (`headerOf q.route ≠ 0`), proving exact
pre-shifted `covered_spans` and `declared_senders` capture. -/
private theorem setup_tail_protected (p : Native.NativeProfile) (q : layout.WireSetup) (m : Mode)
    (a : Agreement)
    (hp : ProfileOf q.route m) (hl : LayoutOf q.value_layout.value a)
    (henc : a.encoding = q.encoding.encoding_id.val)
    (hpath : a.path = absPath q.access.path) (hsvc : a.copyService = absService q.access.copy_service)
    (hgen : a.peerGeneration = q.writer.generation.val)
    (hsel : a.requiredHash = q.writer.selector.map (·.val))
    (hdecl : (match q.value_layout.declaration with | .Flattened => true | .Rejected => false) =
      (a.expected.structured && (flatten [] 0 a.expected.size a.expected.layout).isSome))
    (hspans : SpansOf p q.value_layout.spans a)
    (hsnd : q.declared_senders.val.length ≤ 16)
    (_hprot : headerOf q.route ≠ 0)
    (hext_le : extent a (headerOf q.route) ≤ q.ceiling.max_octets.val) :
    ∃ r,
      (match q.value_layout.declaration with
      | .Flattened => do
        let b4 ← layout.is_power_of_two_u32 q.value_layout.value.alignment_bytes
        if b4 = true then
          let r ← layout.check_preshift_gap q.value_layout.value (hdrU q.route) q.value_layout.spans
          match r with
          | .Ok gap => do
            let di ← up_wire_e2e.data_id.DataId.impl.new 0#u32
            let (s, to_slice_mut_back) :=
              Array.to_slice_mut (Array.repeat 32#usize { offset := 0#usize, len := 0#usize })
            let (i3, s1) ← layout.fill_shifted_spans s gap q.value_layout.spans
            let (s2, to_slice_mut_back1) := Array.to_slice_mut (Array.repeat 16#usize di)
            let s3 ← layout.write_declared_senders s2 q.declared_senders
            ok (core.result.Result.Ok
              ({ agreed_layout := q.value_layout.value, route_profile := q.route,
                 extent_ceiling := q.ceiling, encoding_raw := q.encoding.encoding_id,
                 access_path := q.access.path, service := q.access.copy_service,
                 writer := q.writer, covered_spans := to_slice_mut_back s1,
                 covered_span_count := i3, declared_senders := to_slice_mut_back1 s3,
                 declared_sender_count := Slice.len q.declared_senders } : layout.NativeWire))
          | .Err why => ok (core.result.Result.Err why)
        else ok (core.result.Result.Err layout.NativeWireError.Layout)
      | .Rejected => ok (core.result.Result.Err layout.NativeWireError.Layout)) = ok r ∧
      match r with
      | .Ok w =>
          (if (!a.expected.structured) = true then
              some (SetupIssue.mk a.route a.expected.typeID .layout)
            else match flatten [] 0 a.expected.size a.expected.layout with
              | none => some (SetupIssue.mk a.route a.expected.typeID .layout)
              | some fs =>
                match a.release with
                  | none => some (SetupIssue.mk a.route a.expected.typeID .spans)
                  | some rel =>
                    if completeFor p a rel fs = true then none
                    else some (SetupIssue.mk a.route a.expected.typeID .spans)) = none ∧
          WireOf w m a ∧ w.writer = q.writer ∧ w.extent_ceiling = q.ceiling ∧
          (∃ rel, a.release = some rel ∧
            SpansShifted (coveredSpansOf w) (offset a (headerOf q.route) - headerOf q.route) rel.spans) ∧
          declaredSendersOf w = q.declared_senders.val
      | .Err e => ∃ issue,
          (if (!a.expected.structured) = true then
              some (SetupIssue.mk a.route a.expected.typeID .layout)
            else match flatten [] 0 a.expected.size a.expected.layout with
              | none => some (SetupIssue.mk a.route a.expected.typeID .layout)
              | some fs =>
                match a.release with
                  | none => some (SetupIssue.mk a.route a.expected.typeID .spans)
                  | some rel =>
                    if completeFor p a rel fs = true then none
                    else some (SetupIssue.mk a.route a.expected.typeID .spans)) = some issue ∧
          absCause e = some issue.cause := by
  cases hd : q.value_layout.declaration
  · rw [hd] at hdecl
    have hboth : a.expected.structured = true ∧ (flatten [] 0 a.expected.size a.expected.layout).isSome = true := by
      have := hdecl.symm; simp only [Bool.and_eq_true] at this; exact this
    obtain ⟨hstr, hfl_some⟩ := hboth
    obtain ⟨fs, hfl⟩ := Option.isSome_iff_exists.mp hfl_some
    obtain ⟨hpos, hpow⟩ := structured_implies_pow2 hstr
    have hpow_u : layout.is_power_of_two_u32 q.value_layout.value.alignment_bytes = ok true := by
      rw [is_power_of_two_u32_eq, ← hl.2]
      simp [hpos, hpow]
    have hext_lt : extent a (hdrU q.route).val < 2 ^ 32 := by
      rw [hdrU_val]
      have hcb : q.ceiling.max_octets.val < 2 ^ 32 := by
        have := q.ceiling.max_octets.hBounds; simpa using this
      omega
    obtain ⟨rgap, hrgap, hgap_spec⟩ :=
      check_preshift_gap_spec q.value_layout.value (hdrU q.route) q.value_layout.spans a hl hpos hext_lt
    simp only [hpow_u, bind_ok, ↓reduceIte, hrgap, hstr, hfl]
    cases rgap with
    | Err e =>
      obtain ⟨rfl, hbad⟩ := hgap_spec
      cases hsp : q.value_layout.spans with
      | none =>
        rw [hsp] at hspans
        simp only [SpansOf] at hspans
        exact ⟨.Err .Spans, rfl, ⟨a.route, a.expected.typeID, .spans⟩, by simp [hspans], rfl⟩
      | some spans =>
        rw [hsp] at hspans hbad
        obtain ⟨hlen32, rel, hrel, hmap, hcomp⟩ := hspans
        have hbad' : ordered a.expected.size 0 rel.spans = false ∨
            (0 < a.expected.size ∧ rel.spans.isEmpty = true) := by
          rcases hbad with h32 | hord | ⟨hsz, hem⟩
          · omega
          · exact Or.inl (by rw [hmap]; exact hord)
          · have hnil : spans.val = [] := List.eq_nil_of_length_eq_zero hem
            exact Or.inr ⟨hsz, by simp [hmap, hnil]⟩
        have hcf : completeFor p a rel fs = false := by
          rw [hcomp fs hfl]
          rcases hbad' with hord | ⟨hsz, hem⟩
          · simp [hord]
          · simp [hem, show a.expected.size ≠ 0 by omega]
        exact ⟨.Err .Spans, rfl, ⟨a.route, a.expected.typeID, .spans⟩, by simp [hrel, hcf], rfl⟩
    | Ok gap =>
      obtain ⟨spans, hsp, hlen32, hord, hne, hgapv, hbd⟩ := hgap_spec
      rw [hdrU_val] at hgapv
      rw [hsp] at hspans
      obtain ⟨_, rel, hrel, hmap, hcomp⟩ := hspans
      have hct : completeFor p a rel fs = true := by
        rw [hcomp fs hfl, hmap, hord]
        rcases hne with h0 | h1
        · simp [h0]
        · have hnil : spans.val ≠ [] := fun e => h1 (by simp [e])
          simp [hnil]
      have ha0len :
          (Array.to_slice (Array.repeat 32#usize
            ({ offset := 0#usize, len := 0#usize } : up_wire_e2e.profile1.CoveredSpan))).val.length = 32 := by
        simp [Array.to_slice]
      have ha1len :
          (Array.to_slice (Array.repeat 16#usize
            ({ raw := 0#u32 } : up_wire_e2e.data_id.DataId))).val.length = 16 := by
        simp [Array.to_slice]
      obtain ⟨s1, hs1, hs1len, hs1shift⟩ :=
        fill_shifted_spans_spec
          (Array.to_slice (Array.repeat 32#usize
            ({ offset := 0#usize, len := 0#usize } : up_wire_e2e.profile1.CoveredSpan)))
          gap spans (by omega) hbd
      obtain ⟨s3, hs3, hs3len, hs3take⟩ :=
        write_declared_senders_spec
          (Array.to_slice (Array.repeat 16#usize
            ({ raw := 0#u32 } : up_wire_e2e.data_id.DataId)))
          q.declared_senders (by omega)
      have hrun_aux : ∀ (a0 : Array up_wire_e2e.profile1.CoveredSpan 32#usize)
          (a1 : Array up_wire_e2e.data_id.DataId 16#usize)
          (s1' : Slice up_wire_e2e.profile1.CoveredSpan)
          (s3' : Slice up_wire_e2e.data_id.DataId),
          layout.fill_shifted_spans (Array.to_slice a0) gap (some spans) = ok (Slice.len spans, s1') →
          layout.write_declared_senders (Array.to_slice a1) q.declared_senders = ok s3' →
          (do
            let (s, to_slice_mut_back) := Array.to_slice_mut a0
            let (i3, s1'') ← layout.fill_shifted_spans s gap (some spans)
            let (s2, to_slice_mut_back1) := Array.to_slice_mut a1
            let s3'' ← layout.write_declared_senders s2 q.declared_senders
            ok (core.result.Result.Ok
              ({ agreed_layout := q.value_layout.value, route_profile := q.route,
                 extent_ceiling := q.ceiling, encoding_raw := q.encoding.encoding_id,
                 access_path := q.access.path, service := q.access.copy_service,
                 writer := q.writer, covered_spans := to_slice_mut_back s1'',
                 covered_span_count := i3, declared_senders := to_slice_mut_back1 s3'',
                 declared_sender_count := Slice.len q.declared_senders } : layout.NativeWire) :
              core.result.Result layout.NativeWire layout.NativeWireError)) =
            ok (core.result.Result.Ok
              ({ agreed_layout := q.value_layout.value, route_profile := q.route,
                 extent_ceiling := q.ceiling, encoding_raw := q.encoding.encoding_id,
                 access_path := q.access.path, service := q.access.copy_service,
                 writer := q.writer, covered_spans := Array.from_slice a0 s1',
                 covered_span_count := Slice.len spans, declared_senders := Array.from_slice a1 s3',
                 declared_sender_count := Slice.len q.declared_senders } : layout.NativeWire)) := by
        intro a0 a1 s1' s3' hf1 hw1
        have step1 : ∀ (x : Result (Usize × Slice up_wire_e2e.profile1.CoveredSpan))
            (f : Usize × Slice up_wire_e2e.profile1.CoveredSpan →
              Result (core.result.Result layout.NativeWire layout.NativeWireError)),
            x = ok (Slice.len spans, s1') → (x >>= f) = f (Slice.len spans, s1') := by
          intro x f hx; subst hx; exact bind_ok _ _
        have step2 : ∀ (x : Result (Slice up_wire_e2e.data_id.DataId))
            (f : Slice up_wire_e2e.data_id.DataId →
              Result (core.result.Result layout.NativeWire layout.NativeWireError)),
            x = ok s3' → (x >>= f) = f s3' := by
          intro x f hx; subst hx; exact bind_ok _ _
        exact (step1 _ _ hf1).trans (step2 _ _ hw1)
      have hrun : (do
          let di ← up_wire_e2e.data_id.DataId.impl.new 0#u32
          let (s, to_slice_mut_back) :=
            Array.to_slice_mut (Array.repeat 32#usize { offset := 0#usize, len := 0#usize })
          let (i3, s1') ← layout.fill_shifted_spans s gap q.value_layout.spans
          let (s2, to_slice_mut_back1) := Array.to_slice_mut (Array.repeat 16#usize di)
          let s3' ← layout.write_declared_senders s2 q.declared_senders
          ok (core.result.Result.Ok
            ({ agreed_layout := q.value_layout.value, route_profile := q.route,
               extent_ceiling := q.ceiling, encoding_raw := q.encoding.encoding_id,
               access_path := q.access.path, service := q.access.copy_service,
               writer := q.writer, covered_spans := to_slice_mut_back s1',
               covered_span_count := i3, declared_senders := to_slice_mut_back1 s3',
               declared_sender_count := Slice.len q.declared_senders } : layout.NativeWire) :
            core.result.Result layout.NativeWire layout.NativeWireError)) =
          ok (core.result.Result.Ok
            ({ agreed_layout := q.value_layout.value, route_profile := q.route,
               extent_ceiling := q.ceiling, encoding_raw := q.encoding.encoding_id,
               access_path := q.access.path, service := q.access.copy_service,
               writer := q.writer,
               covered_spans := Array.from_slice
                 (Array.repeat 32#usize { offset := 0#usize, len := 0#usize }) s1,
               covered_span_count := Slice.len spans,
               declared_senders := Array.from_slice
                 (Array.repeat 16#usize { raw := 0#u32 }) s3,
               declared_sender_count := Slice.len q.declared_senders } : layout.NativeWire)) := by
        simp only [up_wire_e2e.data_id.DataId.impl.new, bind_ok, hsp]
        exact hrun_aux _ _ s1 s3 hs1 hs3
      have h32 : s1.val.length = (32#usize).val := by
        simpa [UScalar.ofNatCore_val_eq] using hs1len
      have h16 : s3.val.length = (16#usize).val := by
        simpa [UScalar.ofNatCore_val_eq] using hs3len
      refine ⟨.Ok _, hrun, ?_, ⟨hp, hl, henc, hpath, hsvc, hgen, hsel⟩, rfl, rfl, ?_, ?_⟩
      · simp [hrel, hct]
      · refine ⟨rel, hrel, ?_⟩
        unfold coveredSpansOf
        simp only [Slice.len_val, hlen32, ↓reduceIte, Array.from_slice_val _ _ h32]
        rw [← hgapv, hmap]
        exact hs1shift
      · unfold declaredSendersOf
        simp only [Slice.len_val, hsnd, ↓reduceIte, Array.from_slice_val _ _ h16]
        exact hs3take
  · rw [hd] at hdecl
    refine ⟨.Err .Layout, rfl, ?_⟩
    cases hstr : a.expected.structured
    · exact ⟨⟨a.route, a.expected.typeID, .layout⟩, by simp, rfl⟩
    · simp only [hstr, Bool.true_and] at hdecl
      have hfl : flatten [] 0 a.expected.size a.expected.layout = none := by
        cases hf : flatten [] 0 a.expected.size a.expected.layout with
        | none => rfl
        | some _ => simp [hf] at hdecl
      exact ⟨⟨a.route, a.expected.typeID, .layout⟩, by simp [hfl], rfl⟩

/-- Post-path setup refinement on plain routes (`headerOf q.route = 0`). -/
private theorem setup_tail_plain (q : layout.WireSetup) (m : Mode)
    (a : Agreement)
    (hp : ProfileOf q.route m) (hl : LayoutOf q.value_layout.value a)
    (henc : a.encoding = q.encoding.encoding_id.val)
    (hpath : a.path = absPath q.access.path) (hsvc : a.copyService = absService q.access.copy_service)
    (hgen : a.peerGeneration = q.writer.generation.val)
    (hsel : a.requiredHash = q.writer.selector.map (·.val))
    (hdecl : (match q.value_layout.declaration with | .Flattened => true | .Rejected => false) =
      (a.expected.structured && (flatten [] 0 a.expected.size a.expected.layout).isSome)) :
    ∃ r,
      (match q.value_layout.declaration with
      | .Flattened => do
        let b3 ← layout.is_power_of_two_u32 q.value_layout.value.alignment_bytes
        if b3 = true then
          let di ← up_wire_e2e.data_id.DataId.impl.new 0#u32
          ok (core.result.Result.Ok
            ({ agreed_layout := q.value_layout.value, route_profile := q.route,
               extent_ceiling := q.ceiling, encoding_raw := q.encoding.encoding_id,
               access_path := q.access.path, service := q.access.copy_service,
               writer := q.writer,
               covered_spans := Array.repeat 32#usize { offset := 0#usize, len := 0#usize },
               covered_span_count := 0#usize,
               declared_senders := Array.repeat 16#usize di,
               declared_sender_count := 0#usize } : layout.NativeWire))
        else ok (core.result.Result.Err layout.NativeWireError.Layout)
      | .Rejected => ok (core.result.Result.Err layout.NativeWireError.Layout)) = ok r ∧
      match r with
      | .Ok w =>
          (if (!a.expected.structured) = true then
              some (SetupIssue.mk a.route a.expected.typeID .layout)
            else match flatten [] 0 a.expected.size a.expected.layout with
              | none => some (SetupIssue.mk a.route a.expected.typeID .layout)
              | some _ => none) = none ∧
          WireOf w m a ∧ w.writer = q.writer ∧ w.extent_ceiling = q.ceiling
      | .Err e => ∃ issue,
          (if (!a.expected.structured) = true then
              some (SetupIssue.mk a.route a.expected.typeID .layout)
            else match flatten [] 0 a.expected.size a.expected.layout with
              | none => some (SetupIssue.mk a.route a.expected.typeID .layout)
              | some _ => none) = some issue ∧
          absCause e = some issue.cause := by
  cases hd : q.value_layout.declaration
  · rw [hd] at hdecl
    have hboth : a.expected.structured = true ∧ (flatten [] 0 a.expected.size a.expected.layout).isSome = true := by
      have := hdecl.symm; simp only [Bool.and_eq_true] at this; exact this
    obtain ⟨hstr, hfl_some⟩ := hboth
    obtain ⟨fs, hfl⟩ := Option.isSome_iff_exists.mp hfl_some
    obtain ⟨hpos, hpow⟩ := structured_implies_pow2 hstr
    have hpow_u : layout.is_power_of_two_u32 q.value_layout.value.alignment_bytes = ok true := by
      rw [is_power_of_two_u32_eq, ← hl.2]
      simp [hpos, hpow]
    simp only [hpow_u, up_wire_e2e.data_id.DataId.impl.new, bind_ok, ↓reduceIte, hstr, hfl]
    exact ⟨.Ok _, rfl, rfl, ⟨hp, hl, henc, hpath, hsvc, hgen, hsel⟩, rfl, rfl⟩
  · rw [hd] at hdecl
    refine ⟨.Err .Layout, rfl, ?_⟩
    cases hstr : a.expected.structured
    · exact ⟨⟨a.route, a.expected.typeID, .layout⟩, by simp, rfl⟩
    · simp only [hstr, Bool.true_and] at hdecl
      have hfl : flatten [] 0 a.expected.size a.expected.layout = none := by
        cases hf : flatten [] 0 a.expected.size a.expected.layout with
        | none => rfl
        | some _ => simp [hf] at hdecl
      exact ⟨⟨a.route, a.expected.typeID, .layout⟩, by simp [hfl], rfl⟩

/-- Setup under any live `Native.NativeProfile` `p`, and against `Native.setup` when `p = .v1`.
Every `Err e` names the exact `SetupIssue` returned by live `Native.setupFor` / `Native.setup`,
and every protected `Ok w` records the exact pre-shifted `covered_spans` and `declared_senders`. -/
theorem setup_refines (p : Native.NativeProfile) (q : layout.WireSetup) (m : Mode) (a : Agreement)
    (hs : SetupOf p q m a) :
    ∃ r, layout.NativeWire.impl.setup q = ok r ∧
      match r with
      | .Ok w => setupFor p a (header m) = none ∧ WireOf w m a ∧ w.writer = q.writer ∧
          w.extent_ceiling = q.ceiling ∧
          (header m ≠ 0 →
            (∃ rel, a.release = some rel ∧
              SpansShifted (coveredSpansOf w) (offset a (header m) - header m) rel.spans) ∧
            declaredSendersOf w = q.declared_senders.val)
      | .Err e => ∃ issue, setupFor p a (header m) = some issue ∧ absCause e = some issue.cause := by
  obtain ⟨hc, hp, hl, hag, henc, hreg, hpath, hsvc, hprng, hdecl, hspans, hsnd, hgen, hsel⟩ := hs
  have hh := header_of_profile hp
  obtain ⟨e, he, ho⟩ := outer_extent q.route q.value_layout.value
  have hx : extent a (headerOf q.route) = e.outer_bytes.val := by rw [extent_of_layout hl, ho]
  have hsup : profile.NativeProfile.impl.is_supported_header (core.convert.num.FromU64U32.from (hdrU q.route)) =
      ok true := by
    rw [is_supported_header_eq, from_u64_u32_val]; cases q.route <;> rfl
  have helig : view.AccessPath.impl.is_eligible q.access.path q.value_layout.value (hdrU q.route)
      q.access.copy_service = ok (eligiblePath a (headerOf q.route)) := by
    match hq : q.access.path with
    | .Direct d =>
      rw [hq] at hpath
      have h := access_is_eligible_refines (.Direct d) q.value_layout.value (hdrU q.route)
        q.access.copy_service a hl hpath hsvc
      rw [hdrU_val] at h
      simpa using h
    | .PrivateCopy c =>
      rw [hq] at hpath hprng
      have h := access_is_eligible_refines (.PrivateCopy c) q.value_layout.value (hdrU q.route)
        q.access.copy_service a hl hpath hsvc
      rw [hdrU_val] at h
      rw [h]; dsimp only; rw [decide_eq_true hprng, Bool.and_true]
  have hid := identifier_refused_eq (hdrU q.route) q.encoding.encoding_id q.encoding.registry a.deployment hreg
  rw [hdrU_val] at hid
  have hsupS : supportedHeader (headerOf q.route) = true := by cases q.route <;> rfl
  rw [hh]
  unfold layout.NativeWire.impl.setup setupFor
  simp only [header_len_eq, bind_ok, he, lift, hsup, hsupS, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, layout.NativeLayout.impl.alignment, hid, exceeds_ceiling_eq, helig, hl.2, henc, hx,
    hc, gt_iff_lt]
  cases hagr : q.value_layout.agreement
  · rw [hagr] at hag
    have heq_ab : a.built = a.expected := (hag.mp rfl).symm
    simp only [heq_ab, ne_eq, not_true_eq_false, false_or]
    by_cases hal0 : q.value_layout.value.alignment_bytes.val = 0
    · have hal0' : q.value_layout.value.alignment_bytes = 0#u32 :=
        UScalar.eq_of_val_eq (by rw [hal0]; rfl)
      simp only [hal0', ↓reduceIte]
      exact ⟨_, rfl, _, rfl, rfl⟩
    · have hal0' : ¬ q.value_layout.value.alignment_bytes = 0#u32 :=
        fun h => hal0 (by rw [h]; rfl)
      simp only [hal0', hal0, ↓reduceIte]
      by_cases hI : (headerOf q.route = 0 ∧ ¬(61440 ≤ q.encoding.encoding_id.val ∧
          q.encoding.encoding_id.val ≤ 65534 ∨ q.encoding.encoding_id.val = 0)) ∨
          (headerOf q.route ≠ 0 ∧ (¬a.deployment.valid = true ∨
            a.deployment.native ≠ some q.encoding.encoding_id.val))
      · simp only [hI, decide_true, ↓reduceIte]
        exact ⟨_, rfl, _, rfl, rfl⟩
      · simp only [hI, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h0 : headerOf q.route = 0
        · have h0' : (hdrU q.route != 0#u32) = false := by
            cases hr : q.route <;> simp_all [headerOf, hdrU]
          simp only [h0', h0, not_true_eq_false, false_and, Bool.false_eq_true, ↓reduceIte]
          cases hel : eligiblePath a 0
          · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
            exact ⟨_, rfl, _, rfl, rfl⟩
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨r, hr, hpost⟩ := setup_tail_plain q m a hp hl henc hpath hsvc hgen hsel hdecl
            refine ⟨r, hr, ?_⟩
            cases r with
            | Ok w => exact ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2, fun h => h.elim⟩
            | Err e => exact hpost
        · have h0' : (hdrU q.route != 0#u32) = true := by
            cases hr : q.route <;> simp_all [headerOf, hdrU]
          have hsnd16 := hsnd h0
          have hsnd_ok : ¬ Slice.len q.declared_senders > layout.MAX_DECLARED_SENDERS := by
            intro hgt
            have : q.declared_senders.val.length > 16 := by
              simpa [layout.MAX_DECLARED_SENDERS] using hgt
            omega
          simp only [h0', h0, hsnd_ok, not_false_eq_true, true_and, ↓reduceIte]
          by_cases hext : q.ceiling.max_octets.val < e.outer_bytes.val
          · simp only [hext, decide_true, ↓reduceIte]
            exact ⟨_, rfl, _, rfl, rfl⟩
          · simp only [hext, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases hel : eligiblePath a (headerOf q.route)
            · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
              exact ⟨_, rfl, _, rfl, rfl⟩
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hle_ext : extent a (headerOf q.route) ≤ q.ceiling.max_octets.val := by omega
              obtain ⟨r, hr, hpost⟩ := setup_tail_protected p q m a hp hl henc hpath hsvc hgen hsel
                hdecl hspans hsnd16 h0 hle_ext
              refine ⟨r, hr, ?_⟩
              cases r with
              | Ok w =>
                obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpost
                exact ⟨h1, h2, h3, h4, fun _ => ⟨h5, h6⟩⟩
              | Err e => exact hpost
  · rw [hagr] at hag
    have hne : a.expected ≠ a.built := by simpa using hag
    exact ⟨.Err .Layout, rfl, ⟨a.route, a.expected.typeID, .layout⟩, by simp [hne], rfl⟩

/-- At the live v1 profile `Native.NativeProfile.v1`, `setupFor .v1` is definitionally `Native.setup`. -/
theorem setup_refines_v1 (q : layout.WireSetup) (m : Mode) (a : Agreement)
    (hs : SetupOf .v1 q m a) :
    ∃ r, layout.NativeWire.impl.setup q = ok r ∧
      match r with
      | .Ok w => setup a (header m) = none ∧ WireOf w m a ∧ w.writer = q.writer ∧
          w.extent_ceiling = q.ceiling ∧
          (header m ≠ 0 →
            (∃ rel, a.release = some rel ∧
              SpansShifted (coveredSpansOf w) (offset a (header m) - header m) rel.spans) ∧
            declaredSendersOf w = q.declared_senders.val)
      | .Err e => ∃ issue, setup a (header m) = some issue ∧ absCause e = some issue.cause :=
  setup_refines .v1 q m a hs

/-- Every protected route that passed live `Native.setupFor` under `p` has its Value extent within
`p.ceiling`. -/
theorem extent_le_of_setupFor (p : Native.NativeProfile) (a : Agreement) (h : Nat) (h0 : h ≠ 0)
    (hs : setupFor p a h = none) : extent a h ≤ p.ceiling := by
  by_contra hc
  have hc' : p.ceiling < extent a h := by omega
  unfold setupFor at hs
  simp only [h0, hc', ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hs
  split_ifs at hs

/-- Unconditionally (without any `RegistryOf` or `SetupOf` premise), a protected setup request
whose layout agreement and alignment pass and whose `Registered n` selection lies outside
`0xf000..=0xfffe` fails closed with `NativeWireError.Identifier`, preceding `Extent`, `Path`,
declaration and `Spans` checks. -/
theorem protected_setup_out_of_range_identifier (q : layout.WireSetup) (n : U16)
    (hprot : headerOf q.route ≠ 0)
    (hagr : q.value_layout.agreement = .Matching)
    (hal : q.value_layout.value.alignment_bytes.val ≠ 0)
    (hreg : q.encoding.registry = .Registered n)
    (hout : ¬(0xf000 ≤ n.val ∧ n.val ≤ 0xfffe)) :
    layout.NativeWire.impl.setup q = ok (.Err .Identifier) := by
  obtain ⟨e, he, _⟩ := outer_extent q.route q.value_layout.value
  have hsup : profile.NativeProfile.impl.is_supported_header (core.convert.num.FromU64U32.from (hdrU q.route)) =
      ok true := by
    rw [is_supported_header_eq, from_u64_u32_val]; cases q.route <;> rfl
  have hid := identifier_refused_uncond (hdrU q.route) q.encoding.encoding_id q.encoding.registry
  rw [hdrU_val] at hid
  have hidT : layout.identifier_refused (hdrU q.route) q.encoding.encoding_id q.encoding.registry = ok true := by
    rw [hid, hreg]
    simp [identifierRefusedProp, hprot, hout]
  have hal0 : ¬ q.value_layout.value.alignment_bytes = 0#u32 := fun h => hal (by rw [h]; rfl)
  unfold layout.NativeWire.impl.setup
  simp only [header_len_eq, bind_ok, he, lift, hsup, ↓reduceIte, hagr,
    layout.NativeLayout.impl.alignment, hal0, hidT]

/-- Unconditionally (without any `RegistryOf` or `SetupOf` premise), every protected setup that
succeeds returns a wire whose encoding identifier lies in `0xf000..=0xfffe`, equals
`q.encoding.encoding_id`, and is selected by `q.encoding.registry = .Registered w.encoding_raw`. -/
theorem protected_setup_ok_private_range (q : layout.WireSetup) (w : layout.NativeWire)
    (hprot : headerOf q.route ≠ 0)
    (hok : layout.NativeWire.impl.setup q = ok (.Ok w)) :
    0xf000 ≤ w.encoding_raw.val ∧ w.encoding_raw.val ≤ 0xfffe ∧
      w.encoding_raw = q.encoding.encoding_id ∧
      q.encoding.registry = .Registered w.encoding_raw := by
  obtain ⟨e, he, _⟩ := outer_extent q.route q.value_layout.value
  have hsup : profile.NativeProfile.impl.is_supported_header (core.convert.num.FromU64U32.from (hdrU q.route)) =
      ok true := by
    rw [is_supported_header_eq, from_u64_u32_val]; cases q.route <;> rfl
  have hne0 : (hdrU q.route != 0#u32) = true := by
    cases hr : q.route <;> simp_all [headerOf, hdrU]
  have hid := identifier_refused_uncond (hdrU q.route) q.encoding.encoding_id q.encoding.registry
  rw [hdrU_val] at hid
  unfold layout.NativeWire.impl.setup at hok
  simp only [header_len_eq, bind_ok, he, lift, hsup, ↓reduceIte,
    layout.NativeLayout.impl.alignment, hid, hne0, exceeds_ceiling_eq] at hok
  cases hagr : q.value_layout.agreement with
  | Divergent => simp [hagr] at hok
  | Matching =>
    simp only [hagr] at hok
    by_cases hal : q.value_layout.value.alignment_bytes = 0#u32
    · simp [hal] at hok
    · simp only [hal, ↓reduceIte] at hok
      cases href : identifierRefusedProp (headerOf q.route) q.encoding.encoding_id.val q.encoding.registry with
      | true => simp [href] at hok
      | false =>
        simp only [href, Bool.false_eq_true, ↓reduceIte] at hok
        have hw_eq : w.encoding_raw = q.encoding.encoding_id := by
          by_cases hsnd : Slice.len q.declared_senders > layout.MAX_DECLARED_SENDERS
          · simp [hsnd] at hok
          · simp only [hsnd, ↓reduceIte] at hok
            cases hex : decide (q.ceiling.max_octets.val < e.outer_bytes.val) with
            | true => simp [hex] at hok
            | false =>
              simp only [hex, Bool.false_eq_true, ↓reduceIte] at hok
              cases hp : view.AccessPath.impl.is_eligible q.access.path q.value_layout.value
                  (hdrU q.route) q.access.copy_service with
              | ret elig =>
                simp only [hp, bind_ok] at hok
                cases elig with
                | false => simp at hok
                | true =>
                  simp only [↓reduceIte] at hok
                  cases hd : q.value_layout.declaration with
                  | Rejected => simp [hd] at hok
                  | Flattened =>
                    simp only [hd] at hok
                    rw [is_power_of_two_u32_eq] at hok
                    simp only [bind_ok] at hok
                    by_cases hpw : 0 < q.value_layout.value.alignment_bytes.val ∧
                        (q.value_layout.value.alignment_bytes.val &&&
                          (q.value_layout.value.alignment_bytes.val - 1)) = 0
                    · simp only [hpw.1, hpw.2, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hok
                      cases hgap : layout.check_preshift_gap q.value_layout.value (hdrU q.route)
                          q.value_layout.spans with
                      | ret rg =>
                        simp only [hgap, bind_ok] at hok
                        cases rg with
                        | Err _ => simp at hok
                        | Ok gap =>
                          simp only [up_wire_e2e.data_id.DataId.impl.new, bind_ok,
                            Array.to_slice_mut, Std.uncurry] at hok
                          cases hf : layout.fill_shifted_spans
                              (Array.to_slice (Array.repeat 32#usize { offset := 0#usize, len := 0#usize }))
                              gap q.value_layout.spans with
                          | ret p1 =>
                            obtain ⟨i3, s1⟩ := p1
                            rw [hf, bind_ok] at hok
                            cases hw1 : layout.write_declared_senders
                                (Array.to_slice (Array.repeat 16#usize { raw := 0#u32 }))
                                q.declared_senders with
                            | ret s3 =>
                              simp only [hw1, bind_ok] at hok
                              have hok' :
                                  ok (core.result.Result.Ok
                                    ({ agreed_layout := q.value_layout.value, route_profile := q.route,
                                       extent_ceiling := q.ceiling, encoding_raw := q.encoding.encoding_id,
                                       access_path := q.access.path, service := q.access.copy_service,
                                       writer := q.writer,
                                       covered_spans := (Array.repeat 32#usize { offset := 0#usize, len := 0#usize }).from_slice s1,
                                       covered_span_count := i3,
                                       declared_senders := (Array.repeat 16#usize { raw := 0#u32 }).from_slice s3,
                                       declared_sender_count := q.declared_senders.len } : layout.NativeWire) :
                                    core.result.Result layout.NativeWire layout.NativeWireError) =
                                  ok (core.result.Result.Ok w) := hok
                              simp only [ok.injEq, core.result.Result.Ok.injEq] at hok'
                              subst hok'; rfl
                            | vis _ _ => simp [hw1] at hok
                            | div => simp [hw1] at hok
                          | vis _ _ => rw [hf] at hok; simp at hok
                          | div => rw [hf] at hok; simp at hok
                      | _ => simp [hgap] at hok
                    · simp [hpw] at hok
              | _ => simp [hp] at hok
        unfold identifierRefusedProp at href
        simp only [hprot, ↓reduceIte] at href
        cases hreg : q.encoding.registry with
        | Unselected => simp [hreg] at href
        | Invalid => simp [hreg] at href
        | Registered native =>
          simp only [hreg, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false',
            decide_eq_true_eq, not_not] at href
          obtain ⟨hval_eq, hlo, hhi⟩ := href
          have hnat_eq : native = w.encoding_raw := by
            rw [hw_eq]; exact UScalar.eq_of_val_eq hval_eq
          refine ⟨?_, ?_, hw_eq, ?_⟩
          · rw [← hnat_eq]; exact hlo
          · rw [← hnat_eq]; exact hhi
          · rw [hnat_eq]

end UpWireNativeCore
