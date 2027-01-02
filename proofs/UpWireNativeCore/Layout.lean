-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Common

/-!
# `layout`: widths, offsets, extents, released span order and error labels

Covers `ExtentCeiling::{new,try_from_u64,octets}`, `ScalarKind::width`,
`NativeLayout::{new,size,alignment,value_offset,extent,spans_ordered}`,
`LayoutExtent::{value_offset,outer_len,exceeds_ceiling}` and the derived `PartialEq`
implementations of `NativeLayout`, `LayoutExtent` and `NativeWireError` against live
`UPProtocol.Spec.Wires.Native` (`up-spec-lean4` `v0.12.1`).
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native

namespace UpWireNativeCore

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

/-- `NativeLayout::new` admits an alignment iff it is a nonzero power of two, matching
`Identity.structured` (`0 < a && (a &&& (a - 1)) == 0`). -/
theorem new_spec (size alignment : U32) :
    ∃ r, layout.NativeLayout.impl.new size alignment = ok r ∧
      match r with
      | .Ok l => 0 < alignment.val ∧ (alignment.val &&& (alignment.val - 1)) = 0 ∧
          l.size_bytes = size ∧ l.alignment_bytes = alignment
      | .Err e => ¬(0 < alignment.val ∧ (alignment.val &&& (alignment.val - 1)) = 0) ∧
          absCause e = some .layout := by
  unfold layout.NativeLayout.impl.new
  rw [is_power_of_two_u32_eq]
  simp only [bind_ok]
  by_cases h : 0 < alignment.val ∧ (alignment.val &&& (alignment.val - 1)) = 0
  · have hb : (decide (0 < alignment.val) && ((alignment.val &&& (alignment.val - 1)) == 0)) = true := by
      simp [h.1, h.2]
    rw [hb]
    exact ⟨_, rfl, h.1, h.2, rfl, rfl⟩
  · have hb : (decide (0 < alignment.val) && ((alignment.val &&& (alignment.val - 1)) == 0)) = false := by
      by_cases h1 : 0 < alignment.val <;> simp [h1] at h ⊢; exact h
    rw [hb]
    exact ⟨_, rfl, h, rfl⟩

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
  unfold layout.LayoutExtent.impl.exceeds_ceiling
  simp only [u32_to_u64_eq, bind_ok]
  apply congrArg ok
  apply decide_eq_decide.mpr
  change (core.convert.num.FromU64U32.from c.max_octets).val < e.outer_bytes.val ↔ _
  rw [from_u64_u32_val]

theorem v1_ceiling : Native.NativeProfile.v1.ceiling = 8192 := by decide

/-- The v1 ceiling of the crate is the live `Native.NativeProfile.v1.ceiling`. -/
theorem ceiling_v1 : layout.ExtentCeiling.impl.V1.max_octets.val = Native.NativeProfile.v1.ceiling := by
  rw [v1_ceiling]; simp [layout.ExtentCeiling.impl.V1]

/-- A deployment ceiling is representable exactly when it fits the 32-bit `Length` field, and it is
then the ceiling of every live `Native.NativeProfile` with that cap. -/
theorem ceiling_try_from_spec (n : U64) :
    ∃ r, layout.ExtentCeiling.impl.try_from_u64 n = ok r ∧
      match r with
      | .Ok c => c.max_octets.val = n.val ∧ ∀ s, (Native.NativeProfile.mk s n.val).ceiling = n.val
      | .Err e => 2 ^ 32 ≤ n.val ∧ absCause e = some .extent := by
  unfold layout.ExtentCeiling.impl.try_from_u64
  obtain ⟨o, ho, hspec⟩ := u64_to_u32_checked_spec n
  rw [ho, bind_ok]
  cases o with
  | none => exact ⟨.Err .Extent, rfl, hspec, rfl⟩
  | some narrow =>
    refine ⟨.Ok { max_octets := narrow }, rfl, hspec.1, fun s => ?_⟩
    simp only [Native.NativeProfile.ceiling, wireU32Max]
    omega

/-! ## Released span order (`Native.ordered`) -/

theorem spans_ordered_loop_spec (spans : Slice layout.FieldSpan) (limit : U64) :
    ∀ (k : Nat) (idx : Usize) (next : U64), spans.length - idx.val = k → idx.val ≤ spans.length →
      layout.NativeLayout.impl.spans_ordered_loop idx spans limit next =
        ok (ordered limit.val next.val ((spans.val.drop idx.val).map absSpan))
  | 0, idx, next, hk, hj => by
    rw [layout.NativeLayout.impl.spans_ordered_loop, loop.eq_1]
    have hlen : spans.val.length ≤ idx.val := by simp [Slice.length] at *; omega
    simp only [layout.NativeLayout.impl.spans_ordered_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
      List.getElem?_eq_none hlen, bind_ok, List.drop_of_length_le hlen, List.map_nil]
    rfl
  | k + 1, idx, next, hk, hj => by
    rw [layout.NativeLayout.impl.spans_ordered_loop, loop.eq_1]
    have hlt : idx.val < spans.val.length := by simp [Slice.length] at *; omega
    have hdrop : spans.val.drop idx.val = spans.val[idx.val] :: spans.val.drop (idx.val + 1) :=
      List.drop_eq_getElem_cons hlt
    simp only [layout.NativeLayout.impl.spans_ordered_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
      List.getElem?_eq_getElem hlt, bind_ok, lift, hdrop, List.map_cons, ordered, absSpan]
    set span := spans.val[idx.val]
    have ho := span.offset.hBounds
    have hs := span.size.hBounds
    have hstop : (core.num.U64.saturating_add (core.convert.num.FromU64U32.from span.offset)
        (core.convert.num.FromU64U32.from span.size)).val = span.offset.val + span.size.val := by
      change (UScalar.saturating_add _ _).val = _
      rw [sat_add_val_of_le]
      · simp
      · simp at ho hs ⊢; omega
    by_cases c1 : next ≤ core.convert.num.FromU64U32.from span.offset
    · have c1' : next.val ≤ span.offset.val := by simpa [from_u64_u32_val] using c1
      simp only [c1, ↓reduceIte]
      by_cases c2 : 0#u32 < span.size
      · have c2' : 0 < span.size.val := by simpa using c2
        simp only [c2, ↓reduceIte]
        by_cases c3 : core.num.U64.saturating_add (core.convert.num.FromU64U32.from span.offset)
            (core.convert.num.FromU64U32.from span.size) ≤ limit
        · have c3' : span.offset.val + span.size.val ≤ limit.val := by
            rw [← hstop]; exact c3
          simp only [c3, ↓reduceIte, bind_ok]
          have hnext : (core.num.U64.saturating_add (core.num.U64.saturating_add
              (core.convert.num.FromU64U32.from span.offset) (core.convert.num.FromU64U32.from span.size))
              1#u64).val = span.offset.val + span.size.val + 1 := by
            change (UScalar.saturating_add _ _).val = _
            rw [sat_add_val_of_le, hstop]
            · simp
            · simp [hstop] at ho hs ⊢; omega
          have hsucc := usize_succ idx spans.val.length hlt (by have := spans.length_ineq; omega)
          have ih := spans_ordered_loop_spec spans limit k (core.num.Usize.saturating_add idx 1#usize)
            (core.num.U64.saturating_add (core.num.U64.saturating_add
              (core.convert.num.FromU64U32.from span.offset) (core.convert.num.FromU64U32.from span.size)) 1#u64)
            (by simp [Slice.length] at *; omega) (by simp [Slice.length] at *; omega)
          rw [hsucc, hnext] at ih
          have hc : decide (next.val ≤ span.offset.val ∧ 0 < span.size.val ∧
              span.offset.val + span.size.val ≤ limit.val) = true := by simp [c1', c2', c3']
          simp only [hc, Bool.true_and]
          simp only [layout.NativeLayout.impl.spans_ordered_loop, layout.NativeLayout.impl.spans_ordered_loop.body,
            core.slice.Slice.get, core.slice.index.Usize.get,
            Slice.getElem?_Usize_eq, bind_ok, lift] at ih
          exact ih
        · have c3' : ¬ span.offset.val + span.size.val ≤ limit.val := by
            rw [← hstop]; exact c3
          simp [c3, c3']
      · have c2' : ¬ 0 < span.size.val := by simpa using c2
        simp [c2, c2']
    · have c1' : ¬ next.val ≤ span.offset.val := by simpa [from_u64_u32_val] using c1
      simp [c1, c1']

theorem spans_ordered_refines (l : layout.NativeLayout) (spans : Slice layout.FieldSpan)
    (a : Agreement) (hl : LayoutOf l a) :
    ∃ b, layout.NativeLayout.impl.spans_ordered l spans = ok b ∧
      b = ordered a.expected.size 0 (spans.val.map absSpan) := by
  unfold layout.NativeLayout.impl.spans_ordered
  simp only [lift, bind_ok]
  have h := spans_ordered_loop_spec spans (core.convert.num.FromU64U32.from l.size_bytes) _ 0#usize 0#u64
    rfl (by simp)
  rw [h]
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
