-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Deployment

/-!
# `layout`: widths, offsets, extents, released span order and error labels

Covers `ExtentCeiling::{new,try_from_u64,octets}`, `ScalarKind::width`, `NativeLayout::{new,size,alignment,value_offset,extent,
spans_ordered}`, `LayoutExtent::{value_offset,outer_len,exceeds_ceiling}` and the derived
`PartialEq` implementations of `NativeLayout`, `LayoutExtent` and `NativeWireError`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native

namespace UpWireNativeCore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

/-- `Native.SetupCause` named by a setup error; admission errors name no setup cause. -/
def absCause : layout.NativeWireError → Option SetupCause
  | .Header => some .header
  | .Layout => some .layout
  | .Identifier => some .identifier
  | .Extent => some .extent
  | .Spans => some .spans
  | .Path => some .path
  | _ => none

/-- `Native.Refusal` named by an admission error; setup errors name no admission refusal. -/
def absRefusal : layout.NativeWireError → Option Refusal
  | .MissingPayload => some .missingPayload
  | .Encoding => some .encoding
  | .Storage => some .storage
  | .Length => some .length
  | .Writer => some .writer
  | _ => none

theorem width_spec (k : layout.ScalarKind) :
    ∃ w, layout.ScalarKind.impl.width k = ok w ∧ w.val = width (absAtom k) := by
  cases k <;> exact ⟨_, rfl, rfl⟩

theorem new_spec (size alignment : U32) :
    ∃ r, layout.NativeLayout.impl.new size alignment = ok r ∧
      match r with
      | .Ok l => alignment.val ≠ 0 ∧ l.size_bytes = size ∧ l.alignment_bytes = alignment
      | .Err e => alignment.val = 0 ∧ absCause e = some .layout := by
  unfold layout.NativeLayout.impl.new
  by_cases h : alignment = 0#u32
  · simp only [h, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp only [absCause, and_true]; rfl
  · simp only [h, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    refine ⟨fun e => h (UScalar.eq_of_val_eq (by rw [e]; rfl)), rfl, rfl⟩

theorem value_offset_refines (l : layout.NativeLayout) (h : U32) (a : Agreement) (hl : LayoutOf l a) :
    ∃ r, layout.NativeLayout.impl.value_offset l h = ok r ∧ r.val = offset a h.val := by
  obtain ⟨r, hr, hv⟩ := value_offset_spec l h
  exact ⟨r, hr, by rw [hv, offset_of_layout hl]⟩

theorem extent_refines (l : layout.NativeLayout) (h : U32) (a : Agreement) (hl : LayoutOf l a) :
    ∃ e, layout.NativeLayout.impl.extent l h = ok e ∧
      e.offset_bytes.val = offset a h.val ∧ e.outer_bytes.val = extent a h.val := by
  obtain ⟨e, he, h1, h2⟩ := extent_spec l h
  exact ⟨e, he, by rw [h1, offset_of_layout hl], by rw [h2, extent_of_layout hl]⟩

theorem exceeds_ceiling_eq (e : layout.LayoutExtent) (c : layout.ExtentCeiling) :
    layout.LayoutExtent.impl.exceeds_ceiling e c =
      ok (decide (c.max_octets.val < e.outer_bytes.val)) := by
  simp only [layout.LayoutExtent.impl.exceeds_ceiling, lift, bind_ok]
  congr 1

/-- The v1 ceiling of the crate is the ceiling of the v1 profile. -/
theorem ceiling_v1 : layout.ExtentCeiling.impl.V1.max_octets.val = DeploymentProfile.v1.ceiling := by
  rw [v1_ceiling]; simp [layout.ExtentCeiling.impl.V1]

/-- A deployment ceiling is representable exactly when it fits the 32-bit `Length` field, and it is
then the ceiling of every profile with that cap. -/
theorem ceiling_try_from_spec (n : U64) :
    ∃ r, layout.ExtentCeiling.impl.try_from_u64 n = ok r ∧
      match r with
      | .Ok c => c.max_octets.val = n.val ∧ ∀ s, (DeploymentProfile.mk s n.val).ceiling = n.val
      | .Err e => 2 ^ 32 ≤ n.val ∧ absCause e = some .extent := by
  unfold layout.ExtentCeiling.impl.try_from_u64
  by_cases h : n > 4294967295#u64
  · simp only [h, ↓reduceIte]
    refine ⟨_, rfl, ?_, rfl⟩
    have : 4294967295 < n.val := by simpa using h
    omega
  · have h' : n.val ≤ 4294967295 := by simpa using h
    simp only [h, ↓reduceIte, lift, bind_ok]
    refine ⟨_, rfl, ?_, ?_⟩
    · exact cast_val_of_lt _ _ (by simp; omega)
    · intro s; simp only [DeploymentProfile.ceiling]; omega

/-! ## Released span order (`Native.ordered`) -/

theorem spans_ordered_loop_spec (spans : Slice layout.FieldSpan) (limit : U64) :
    ∀ (k : Nat) (idx : Usize) (next : U64), spans.length - idx.val = k → idx.val ≤ spans.length →
      layout.NativeLayout.impl.spans_ordered_loop idx spans limit next =
        ok (ordered limit.val next.val ((spans.val.drop idx.val).map absSpan))
  | 0, idx, next, hk, hj => by
    rw [layout.NativeLayout.impl.spans_ordered_loop, loop.eq_1]
    have hlen : spans.val.length ≤ idx.val := by simp [Slice.length] at *; omega
    simp only [layout.NativeLayout.impl.spans_ordered_loop.body, core.slice.Slice.get,
      core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
      List.getElem?_eq_none hlen, bind_ok, List.drop_of_length_le hlen, List.map_nil]
    rfl
  | k + 1, idx, next, hk, hj => by
    rw [layout.NativeLayout.impl.spans_ordered_loop, loop.eq_1]
    have hlt : idx.val < spans.val.length := by simp [Slice.length] at *; omega
    have hdrop : spans.val.drop idx.val = spans.val[idx.val] :: spans.val.drop (idx.val + 1) :=
      List.drop_eq_getElem_cons hlt
    simp only [layout.NativeLayout.impl.spans_ordered_loop.body, core.slice.Slice.get,
      core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
      List.getElem?_eq_getElem hlt, bind_ok, lift, hdrop, List.map_cons, ordered, absSpan]
    set span := spans.val[idx.val] with hspan
    have ho := span.offset.hBounds
    have hs := span.size.hBounds
    have hstop : (core.num.U64.saturating_add (UScalar.cast UScalarTy.U64 span.offset)
        (UScalar.cast UScalarTy.U64 span.size)).val = span.offset.val + span.size.val := by
      change (UScalar.saturating_add _ _).val = _
      rw [sat_add_val_of_le] <;> simp [UScalar.max] at * <;> omega
    by_cases c1 : next ≤ UScalar.cast UScalarTy.U64 span.offset
    · have c1' : next.val ≤ span.offset.val := by simpa using c1
      simp only [c1, ↓reduceIte]
      by_cases c2 : 0#u32 < span.size
      · have c2' : 0 < span.size.val := by simpa using c2
        simp only [c2, ↓reduceIte]
        by_cases c3 : core.num.U64.saturating_add (UScalar.cast UScalarTy.U64 span.offset)
            (UScalar.cast UScalarTy.U64 span.size) ≤ limit
        · have c3' : span.offset.val + span.size.val ≤ limit.val := by
            rw [← hstop]; simpa using c3
          simp only [c3, ↓reduceIte, bind_ok]
          have hnext : (core.num.U64.saturating_add (core.num.U64.saturating_add
              (UScalar.cast UScalarTy.U64 span.offset) (UScalar.cast UScalarTy.U64 span.size))
              1#u64).val = span.offset.val + span.size.val + 1 := by
            change (UScalar.saturating_add _ _).val = _
            rw [sat_add_val_of_le, hstop] <;> simp [UScalar.max, hstop] at * <;> omega
          have hsucc := usize_succ idx spans.val.length hlt (by have := spans.length_ineq; omega)
          have ih := spans_ordered_loop_spec spans limit k (core.num.Usize.saturating_add idx 1#usize)
            (core.num.U64.saturating_add (core.num.U64.saturating_add
              (UScalar.cast UScalarTy.U64 span.offset) (UScalar.cast UScalarTy.U64 span.size)) 1#u64)
            (by simp [Slice.length] at *; omega) (by simp [Slice.length] at *; omega)
          rw [hsucc, hnext] at ih
          have hc : decide (next.val ≤ span.offset.val ∧ 0 < span.size.val ∧
              span.offset.val + span.size.val ≤ limit.val) = true := by simp [c1', c2', c3']
          simp only [hc, Bool.true_and]
          simp only [layout.NativeLayout.impl.spans_ordered_loop, layout.NativeLayout.impl.spans_ordered_loop.body,
            core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
            Slice.getElem?_Usize_eq, bind_ok, lift] at ih
          exact ih
        · have c3' : ¬ span.offset.val + span.size.val ≤ limit.val := by
            rw [← hstop]; simpa using c3
          simp [c3, c3']
      · have c2' : ¬ 0 < span.size.val := by simpa using c2
        simp [c2, c2']
    · have c1' : ¬ next.val ≤ span.offset.val := by simpa using c1
      simp [c1, c1']

theorem spans_ordered_refines (l : layout.NativeLayout) (spans : Slice layout.FieldSpan)
    (a : Agreement) (hl : LayoutOf l a) :
    ∃ b, layout.NativeLayout.impl.spans_ordered l spans = ok b ∧
      b = ordered a.expected.size 0 (spans.val.map absSpan) := by
  unfold layout.NativeLayout.impl.spans_ordered
  simp only [lift, bind_ok]
  have := spans_ordered_loop_spec spans (UScalar.cast UScalarTy.U64 l.size_bytes) _ 0#usize 0#u64
    rfl (by simp)
  rw [this]
  refine ⟨_, rfl, ?_⟩
  simp [hl.1]

/-! ## Derived `PartialEq` -/

theorem native_layout_eq_spec (x y : layout.NativeLayout) :
    ∃ b, layout.NativeLayout.Insts.CoreCmpPartialEqNativeLayout.eq x y = ok b ∧ (b = true ↔ x = y) := by
  obtain ⟨xs, xa⟩ := x; obtain ⟨ys, ya⟩ := y
  unfold layout.NativeLayout.Insts.CoreCmpPartialEqNativeLayout.eq
  by_cases h1 : xs = ys <;> by_cases h2 : xa = ya <;> simp [h1, h2]

theorem layout_extent_eq_spec (x y : layout.LayoutExtent) :
    ∃ b, layout.LayoutExtent.Insts.CoreCmpPartialEqLayoutExtent.eq x y = ok b ∧ (b = true ↔ x = y) := by
  obtain ⟨xs, xa⟩ := x; obtain ⟨ys, ya⟩ := y
  unfold layout.LayoutExtent.Insts.CoreCmpPartialEqLayoutExtent.eq
  by_cases h1 : xs = ys <;> by_cases h2 : xa = ya <;> simp [h1, h2]

theorem native_wire_error_eq_spec (x y : layout.NativeWireError) :
    ∃ b, layout.NativeWireError.Insts.CoreCmpPartialEqNativeWireError.eq x y = ok b ∧ (b = true ↔ x = y) := by
  cases x <;> cases y <;>
    simp [layout.NativeWireError.Insts.CoreCmpPartialEqNativeWireError.eq, layout.NativeWireError.read_discriminant]

end UpWireNativeCore
