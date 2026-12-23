-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Rem
import UPProtocol.Spec.Wires.Lease

/-!
# Shared refinement vocabulary for `up-wire-native`

Abstraction functions and relations from the Aeneas model of the Rust crate to the frozen
`UPProtocol.Spec.Wires.{Native,Lease,Profile}` specification, the checked arithmetic lemmas
(`offset`, divisibility, saturating and checked operations) and the big-endian header field
decoder (`E2E.field`).
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native

namespace UpWireNativeCore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false

/-! ## Result plumbing -/

theorem ok_of_spec {α} {m : Result α} {p : α → Prop} (h : WP.spec m p) : ∃ r, m = ok r ∧ p r := by
  revert h
  refine Result.cases (motive := fun m => WP.spec m p → ∃ r, m = ok r ∧ p r) m ?_ ?_ ?_
  · intro r h; exact ⟨r, rfl, by simpa using h⟩
  · intro i k h; simp at h
  · intro h; simp at h

theorem spec_of_ok {α} {m : Result α} {p : α → Prop} {r : α} (h : m = ok r) (hp : p r) :
    WP.spec m p := by
  subst h; simpa using hp

@[simp] theorem ite_ok {α} (c : Prop) [Decidable c] (x y : α) :
    (if c then (ok x : Result α) else ok y) = ok (if c then x else y) := by
  split <;> rfl

@[simp] theorem ite_then_false (c : Prop) [Decidable c] (x : Bool) :
    (if c then x else false) = (decide c && x) := by
  by_cases h : c <;> simp [h]

@[simp] theorem ite_true_else (c : Prop) [Decidable c] (y : Bool) :
    (if c then true else y) = (decide c || y) := by
  by_cases h : c <;> simp [h]

@[simp] theorem nat_beq_eq_decide (x y : Nat) : (x == y) = decide (x = y) := by
  by_cases h : x = y <;> simp [h]

/-! ## Bytes -/

/-- A Rust `&[u8]` as the spec's `Bytes`. -/
def oct (s : Slice U8) : Bytes := s.val.map UScalar.bv

/-- A Rust `[u8; N]` as the spec's `Bytes`. -/
def octA {n : Usize} (a : Array U8 n) : Bytes := a.val.map UScalar.bv

@[simp] theorem oct_length (s : Slice U8) : (oct s).length = s.length := by
  simp [oct, Slice.length]

@[simp] theorem octA_length {n : Usize} (a : Array U8 n) : (octA a).length = n.val := by
  simp [octA]

theorem oct_to_slice {n : Usize} (a : Array U8 n) : oct (Array.to_slice a) = octA a := by
  simp [oct, octA, Array.to_slice]

/-! ## Scalar lemmas -/

theorem sat_add_val {ty : UScalarTy} (x y : UScalar ty) :
    (UScalar.saturating_add x y).val = min (UScalar.max ty) (x.val + y.val) := by
  simp only [UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have : UScalar.max ty = 2 ^ ty.numBits - 1 := by simp [UScalar.max]
  have hp : 0 < 2 ^ ty.numBits := Nat.two_pow_pos _
  omega

theorem sat_add_val_of_le {ty : UScalarTy} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    (UScalar.saturating_add x y).val = x.val + y.val := by
  rw [sat_add_val]; omega

theorem sat_sub_val {ty : UScalarTy} (x y : UScalar ty) :
    (UScalar.saturating_sub x y).val = x.val - y.val := by
  simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, Nat.zero_max]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  simp only [UScalar.val] at this
  omega

@[simp] theorem u64_max_eq : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
@[simp] theorem uscalar_u64_max_eq : UScalar.max UScalarTy.U64 = 18446744073709551615 := by simp
@[simp] theorem u128_max_eq : U128.max = 340282366920938463463374607431768211455 := by
  simp [U128.max, U128.numBits]
@[simp] theorem uscalar_u128_max_eq :
    UScalar.max UScalarTy.U128 = 340282366920938463463374607431768211455 := by simp

theorem usize_max_le : Usize.max ≤ 2 ^ 64 - 1 := by
  simp only [Usize.max, Usize.numBits]
  cases System.Platform.numBits_eq <;> simp [*]

theorem usize_lt (u : Usize) : u.val < 2 ^ 64 := by
  have := u.hBounds; have := usize_max_le; scalar_tac

theorem usize_succ (j : Usize) (m : Nat) (h : j.val < m) (hm : m ≤ Usize.max) :
    (core.num.Usize.saturating_add j 1#usize).val = j.val + 1 := by
  change (UScalar.saturating_add j 1#usize).val = _
  rw [sat_add_val_of_le]
  · simp
  · rw [UScalar.max_USize_eq]; simp; omega

theorem cast_val_of_lt {src : UScalarTy} (tgt : UScalarTy) (x : UScalar src)
    (h : x.val < 2 ^ tgt.numBits) : (UScalar.cast tgt x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ h]

@[simp] theorem cast_u64_u32 (x : U32) : (UScalar.cast UScalarTy.U64 x).val = x.val :=
  cast_val_of_lt _ _ (by have := x.hBounds; simp at *; omega)

@[simp] theorem cast_u128_u32 (x : U32) : (UScalar.cast UScalarTy.U128 x).val = x.val :=
  cast_val_of_lt _ _ (by have := x.hBounds; simp at *; omega)

@[simp] theorem cast_u128_u64 (x : U64) : (UScalar.cast UScalarTy.U128 x).val = x.val :=
  cast_val_of_lt _ _ (by have := x.hBounds; simp at *; omega)

@[simp] theorem cast_u128_u8 (x : U8) : (UScalar.cast UScalarTy.U128 x).val = x.val :=
  cast_val_of_lt _ _ (by have := x.hBounds; simp at *; omega)

@[simp] theorem cast_u64_usize (x : Usize) : (UScalar.cast UScalarTy.U64 x).val = x.val :=
  cast_val_of_lt _ _ (by have := usize_lt x; simp; omega)

@[simp] theorem cast_u64_len {α} (s : Slice α) : (UScalar.cast UScalarTy.U64 (Slice.len s)).val = s.val.length := by
  rw [cast_u64_usize, Slice.len_val]

theorem u64_eq_iff (x y : U64) : x = y ↔ x.val = y.val := by
  constructor
  · intro h; rw [h]
  · intro h; exact UScalar.eq_of_val_eq h

theorem u128_eq_iff (x y : U128) : x = y ↔ x.val = y.val := by
  constructor
  · intro h; rw [h]
  · intro h; exact UScalar.eq_of_val_eq h

theorem u32_eq_iff (x y : U32) : x = y ↔ x.val = y.val := by
  constructor
  · intro h; rw [h]
  · intro h; exact UScalar.eq_of_val_eq h

theorem u16_eq_iff (x y : U16) : x = y ↔ x.val = y.val := by
  constructor
  · intro h; rw [h]
  · intro h; exact UScalar.eq_of_val_eq h

theorem u8_eq_iff (x y : U8) : x = y ↔ x.val = y.val := by
  constructor
  · intro h; rw [h]
  · intro h; exact UScalar.eq_of_val_eq h

theorem u16_bne_eq (x y : U16) : (x != y) = !decide (x.val = y.val) := by
  by_cases h : x = y
  · subst h; simp
  · have : x.val ≠ y.val := fun e => h (UScalar.eq_of_val_eq e)
    simp [h, this]

theorem u64_bne_eq (x y : U64) : (x != y) = !decide (x.val = y.val) := by
  by_cases h : x = y
  · subst h; simp
  · have : x.val ≠ y.val := fun e => h (UScalar.eq_of_val_eq e)
    simp [h, this]

/-! ## Divisibility with natural-number semantics (`x % 0 = x`) -/

theorem divisible_eq (x d : U64) : layout.divisible x d = ok (decide (x.val % d.val = 0)) := by
  unfold layout.divisible
  have h := core.num.checked_rem_UScalar_bv_spec x d
  simp only [checked_rem_eq, U64.checked_rem, lift, bind_ok]
  split at h
  · rename_i z hz
    simp only [hz]
    obtain ⟨_, hzv, _⟩ := h
    congr 1
    apply decide_eq_decide.mpr
    rw [u64_eq_iff, ← hzv]; simp
  · rename_i hz
    simp only [hz]
    congr 1
    apply decide_eq_decide.mpr
    rw [u64_eq_iff, h, Nat.mod_zero]; rfl

theorem sum_divisible_eq (a b : U64) (d : U32) :
    layout.sum_divisible a b d = ok (decide ((a.val + b.val) % d.val = 0)) := by
  unfold layout.sum_divisible
  have hd := d.hBounds
  have h1 := core.num.checked_rem_UScalar_bv_spec a (UScalar.cast UScalarTy.U64 d)
  simp only [checked_rem_eq, U64.checked_rem, lift, bind_ok]
  split at h1
  · rename_i z hz
    simp only [hz]
    obtain ⟨hnz, hzv, _⟩ := h1
    have h2 := core.num.checked_rem_UScalar_bv_spec b (UScalar.cast UScalarTy.U64 d)
    split at h2
    · rename_i y hy
      simp only [hy]
      obtain ⟨_, hyv, _⟩ := h2
      rw [cast_u64_u32] at hnz hzv hyv
      have hzl : z.val < d.val := by rw [hzv]; exact Nat.mod_lt _ (by omega)
      have hyl : y.val < d.val := by rw [hyv]; exact Nat.mod_lt _ (by omega)
      have hsat : (core.num.U64.saturating_add z y).val = z.val + y.val := by
        change (UScalar.saturating_add z y).val = _
        rw [sat_add_val_of_le]; simp at hd ⊢; omega
      rw [divisible_eq, hsat, cast_u64_u32, hzv, hyv, ← Nat.add_mod]
    · rename_i hy
      exact absurd h2 hnz
  · rename_i hz
    simp only [hz]
    rw [cast_u64_u32] at h1
    rw [h1, Nat.mod_zero]
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;> simp [ha, hb, u64_eq_iff]

/-! ## Native value offset (`Native.offset`) -/

/-- `((h + A - 1) / A) * A`, the spec's unbounded rounding of `h` up to `A`. -/
def roundUp (align h : Nat) : Nat := ((h + align - 1) / align) * align

theorem roundUp_zero (h : Nat) : roundUp 0 h = 0 := by simp [roundUp]

theorem roundUp_pos (h A : Nat) (hA : 0 < A) :
    roundUp A h = if h % A = 0 then h else h + (A - h % A) := by
  unfold roundUp
  have hd := Nat.div_add_mod h A
  have hr := Nat.mod_lt h hA
  split
  · rename_i h0
    have e : h + A - 1 = (A - 1) + A * (h / A) := by omega
    rw [e, Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.mul_comm]
    omega
  · rename_i h0
    have e : h + A - 1 = (h % A + A - 1) + A * (h / A) := by omega
    rw [e, Nat.add_mul_div_left _ _ hA]
    have h1 : (h % A + A - 1) / A = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    rw [h1, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega

theorem roundUp_le (A h : Nat) (hA : 0 < A) : roundUp A h ≤ h + A := by
  rw [roundUp_pos h A hA]; split <;> omega

theorem roundUp_ge (A h : Nat) (hA : 0 < A) : h ≤ roundUp A h := by
  rw [roundUp_pos h A hA]; split <;> omega

theorem value_offset_spec (l : layout.NativeLayout) (h : U32) :
    ∃ r, layout.NativeLayout.impl.value_offset l h = ok r ∧ r.val = roundUp l.alignment_bytes.val h.val := by
  unfold layout.NativeLayout.impl.value_offset
  have hc := core.num.checked_rem_UScalar_bv_spec (UScalar.cast UScalarTy.U64 h)
    (UScalar.cast UScalarTy.U64 l.alignment_bytes)
  simp only [checked_rem_eq, U64.checked_rem, lift, bind_ok]
  have hh := h.hBounds; have ha := l.alignment_bytes.hBounds
  split at hc
  · rename_i z hz
    simp only [hz]
    obtain ⟨hnz, hzv, _⟩ := hc
    simp only [cast_u64_u32] at hnz hzv
    have hA : 0 < l.alignment_bytes.val := by omega
    rw [roundUp_pos _ _ hA]
    split
    · refine ⟨_, rfl, ?_⟩
      have h0 : h.val % l.alignment_bytes.val = 0 := by rw [← hzv]; rfl
      simp only [cast_u64_u32, h0, ↓reduceIte]
    · rename_i z0
      refine ⟨_, rfl, ?_⟩
      have hz0 : z.val ≠ 0 := by intro e; apply z0; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
      have hzlt : z.val < l.alignment_bytes.val := by rw [hzv]; exact Nat.mod_lt _ hA
      change (UScalar.saturating_add _ (UScalar.saturating_sub _ _)).val = _
      rw [sat_add_val_of_le, sat_sub_val]
      · simp only [cast_u64_u32, hzv, show ¬ h.val % l.alignment_bytes.val = 0 by omega, ↓reduceIte]
      · rw [sat_sub_val]; simp only [cast_u64_u32, UScalar.max]; simp at hh ha ⊢; omega
  · rename_i hz
    simp only [hz]
    refine ⟨_, rfl, ?_⟩
    simp only [cast_u64_u32] at hc
    rw [hc, roundUp_zero]; rfl

theorem roundUp_lt (A h : Nat) (hA : A < 2 ^ 32) (hh : h < 2 ^ 32) : roundUp A h < 2 ^ 33 := by
  rcases Nat.eq_zero_or_pos A with h0 | hpos
  · rw [h0, roundUp_zero]; omega
  · have := roundUp_le A h hpos; omega

/-- `layout.NativeLayout.impl.extent` places the value at `roundUp A h` and ends at `roundUp A h + size`. -/
theorem extent_spec (l : layout.NativeLayout) (h : U32) :
    ∃ e, layout.NativeLayout.impl.extent l h = ok e ∧
      e.offset_bytes.val = roundUp l.alignment_bytes.val h.val ∧
      e.outer_bytes.val = roundUp l.alignment_bytes.val h.val + l.size_bytes.val := by
  unfold layout.NativeLayout.impl.extent
  obtain ⟨r, hr, hv⟩ := value_offset_spec l h
  simp only [hr, bind_ok, lift]
  refine ⟨_, rfl, hv, ?_⟩
  have hb := roundUp_lt l.alignment_bytes.val h.val (by have := l.alignment_bytes.hBounds; simpa using this)
    (by have := h.hBounds; simpa using this)
  have hs := l.size_bytes.hBounds
  change (UScalar.saturating_add _ _).val = _
  rw [sat_add_val_of_le, hv, cast_u64_u32]
  rw [cast_u64_u32, hv]; simp only [UScalar.max]; simp at hs ⊢; omega

theorem extent_outer (l : layout.NativeLayout) (h : U32) :
    ∃ n, (do let le ← layout.NativeLayout.impl.extent l h; layout.LayoutExtent.impl.outer_len le) = ok n ∧
      n.val = roundUp l.alignment_bytes.val h.val + l.size_bytes.val := by
  obtain ⟨e, he, _, ho⟩ := extent_spec l h
  exact ⟨e.outer_bytes, by simp [he, layout.LayoutExtent.impl.outer_len], ho⟩

/-! ## Big-endian header fields (`E2E.field`) -/

theorem readBE_append_single (l : Bytes) (x : Octet) :
    readBE (l ++ [x]) = readBE l * 256 + x.toNat := by
  simp [readBE, readLE]; ring

theorem readLE_lt : ∀ (l : Bytes), readLE l < 256 ^ l.length
  | [] => by simp [readLE]
  | b :: bs => by
    have h1 := readLE_lt bs
    have h2 : b.toNat < 256 := b.isLt
    simp only [readLE, List.length_cons, pow_succ]
    omega

theorem readBE_lt (l : Bytes) : readBE l < 256 ^ l.length := by
  simpa [readBE] using readLE_lt l.reverse

theorem field_lt (f : Bytes) (o w : Nat) : E2E.field f o w < 256 ^ w := by
  unfold E2E.field
  have := readBE_lt ((f.drop o).take w)
  have hl : ((f.drop o).take w).length ≤ w := by simp
  exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hl)

theorem read_field_loop_spec (width : Usize) (tail : Slice U8) :
    ∀ (k : Nat) (acc : U128) (idx : Usize), width.val - idx.val = k → idx.val ≤ width.val →
      acc.bv = BitVec.ofNat 128 (readBE ((oct tail).take idx.val)) →
      profile.read_field_loop width tail acc idx
        ⦃ r => r.bv = BitVec.ofNat 128 (readBE ((oct tail).take width.val)) ⦄
  | 0, acc, idx, hk, hj, hacc => by
    rw [profile.read_field_loop, loop.eq_1]
    have hjw : ¬ idx < width := by scalar_tac
    have : idx.val = width.val := by omega
    simp [profile.read_field_loop.body, hjw, ← this, hacc]
  | k + 1, acc, idx, hk, hj, hacc => by
    rw [profile.read_field_loop, loop.eq_1]
    have hjw : idx < width := by scalar_tac
    by_cases hin : idx.val < tail.length
    · have hlt : idx.val < tail.val.length := hin
      simp only [profile.read_field_loop.body, hjw, ↓reduceIte, core.slice.Slice.get,
        core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt, bind_ok, lift]
      have hsucc := usize_succ idx width.val (by scalar_tac) (by scalar_tac)
      have ih := read_field_loop_spec width tail k
        (core.num.U128.wrapping_add (core.num.U128.wrapping_mul acc 256#u128)
          (UScalar.cast UScalarTy.U128 tail.val[idx.val]))
        (core.num.Usize.saturating_add idx 1#usize) (by omega) (by omega) (by
          rw [hsucc, List.take_add_one, List.getElem?_eq_getElem (by simpa using hlt),
            Option.toList_some, readBE_append_single]
          simp only [core.num.U128.wrapping_add_bv_eq, core.num.U128.wrapping_mul_bv_eq, hacc,
            UScalar.cast_bv_eq]
          apply BitVec.eq_of_toNat_eq
          simp [oct, BitVec.toNat_mul, BitVec.toNat_add])
      simp only [profile.read_field_loop, profile.read_field_loop.body,
        core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq, bind_ok, lift] at ih
      exact ih
    · have hlt : ¬ idx.val < tail.val.length := hin
      simp only [profile.read_field_loop.body, hjw, ↓reduceIte, core.slice.Slice.get,
        core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq, List.getElem?_eq_none (by omega : tail.val.length ≤ idx.val), bind_ok,
        WP.spec_ok]
      rw [hacc, List.take_of_length_le (by simp [oct]; omega),
        List.take_of_length_le (by simp [oct]; omega)]

theorem read_field_bv (frame : Slice U8) (offset width : Usize) :
    profile.read_field frame offset width
      ⦃ r => r.bv = BitVec.ofNat 128 (E2E.field (oct frame) offset.val width.val) ⦄ := by
  unfold profile.read_field
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, bind_ok]
  split
  · simp only [bind_ok]
    have hd : oct (frame.drop offset) = (oct frame).drop offset.val := by
      simp [oct, Slice.drop, List.map_drop]
    have := read_field_loop_spec width (frame.drop offset) width.val 0#u128 0#usize
      (by simp) (by simp) (by simp [readBE, readLE])
    rw [hd] at this
    simpa [E2E.field] using this
  · simp only [bind_ok, WP.spec_ok]
    have : (oct frame).length ≤ offset.val := by simp [Slice.length] at *; omega
    simp [E2E.field, List.drop_of_length_le this, readBE, readLE]

/-- For widths of at most 16 octets the decoded field is exact. -/
theorem read_field_spec (frame : Slice U8) (offset width : Usize) (hw : width.val ≤ 16) :
    ∃ r, profile.read_field frame offset width = ok r ∧
      r.val = E2E.field (oct frame) offset.val width.val := by
  obtain ⟨r, hr, hbv⟩ := ok_of_spec (read_field_bv frame offset width)
  refine ⟨r, hr, ?_⟩
  have hlt := field_lt (oct frame) offset.val width.val
  have h16 : 256 ^ width.val ≤ 2 ^ 128 := by
    calc 256 ^ width.val ≤ 256 ^ 16 := Nat.pow_le_pow_right (by norm_num) hw
      _ = 2 ^ 128 := by norm_num
  have : r.val = r.bv.toNat := rfl
  rw [this, hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-! ## Abstraction of enumerations -/

/-- `Native.Branch`. -/
def absBranch : profile.AccessBranch → Branch
  | .Value => .value
  | .HeaderOnly => .headerOnly

/-- `Native.AdmittedExtent`. -/
def absAdmitted : profile.AdmittedExtent → Native.AdmittedExtent
  | .Value => .value
  | .HeaderOnly => .header
  | .EqualExtent => .tie

/-- Inverse of `absAdmitted`. -/
def concAdmitted : Native.AdmittedExtent → profile.AdmittedExtent
  | .value => .Value
  | .header => .HeaderOnly
  | .tie => .EqualExtent

/-- Inverse of `absBranch`. -/
def concBranch : Branch → profile.AccessBranch
  | .value => .Value
  | .headerOnly => .HeaderOnly

@[simp] theorem absAdmitted_conc (x : Native.AdmittedExtent) : absAdmitted (concAdmitted x) = x := by
  cases x <;> rfl

@[simp] theorem absBranch_conc (x : Branch) : absBranch (concBranch x) = x := by
  cases x <;> rfl

/-- `Native.Shape`. -/
def absShape : profile.VerifiedShape → Shape
  | .PlainValue => .plainValue
  | .TopicValue => .topicValue
  | .RequestValue => .requestValue
  | .ResponseValue => .responseValue
  | .Failed => .failed
  | .FinalControl => .finalControl
  | .AdvisoryControl => .advisoryControl

/-- `Native.Atom`. -/
def absAtom : layout.ScalarKind → Atom
  | .U8 => .u8 | .I8 => .i8 | .U16 => .u16 | .I16 => .i16 | .U32 => .u32
  | .I32 => .i32 | .F32 => .f32 | .U64 => .u64 | .I64 => .i64 | .F64 => .f64

/-- `Native.Span`. -/
def absSpan (s : layout.FieldSpan) : Span := ⟨s.offset.val, s.size.val⟩

/-! ## Agreements, paths and frames -/

/-- The Rust layout carries the agreed size and alignment of `a.expected`. -/
def LayoutOf (l : layout.NativeLayout) (a : Agreement) : Prop :=
  a.expected.size = l.size_bytes.val ∧ a.expected.alignment = l.alignment_bytes.val

/-- Header length of a profile. -/
def headerOf : profile.NativeProfile → Nat
  | .Plain => 0
  | .Topic => 32
  | .Request => 48
  | .Response => 48

/-- A profile names the route mode: the header family and whether the route is a reply. -/
def ProfileOf : profile.NativeProfile → Mode → Prop
  | .Plain, m => m = .plain
  | .Topic, m => ∃ t, m = .ingress t ∧ t.plan.key.kind ≠ .request
  | .Request, m => ∃ t, m = .ingress t ∧ t.plan.key.kind = .request
  | .Response, m => ∃ c tie, m = .reply c tie

theorem header_of_profile {p : profile.NativeProfile} {m : Mode} (h : ProfileOf p m) :
    header m = headerOf p := by
  cases p <;> simp only [ProfileOf] at h
  · subst h; rfl
  · obtain ⟨t, rfl, hk⟩ := h; simp [header, hk, headerOf]
  · obtain ⟨t, rfl, hk⟩ := h; simp [header, hk, headerOf]
  · obtain ⟨c, tie, rfl⟩ := h; rfl

theorem offset_of_layout {l : layout.NativeLayout} {a : Agreement} (hl : LayoutOf l a) (h : Nat) :
    offset a h = roundUp l.alignment_bytes.val h := by
  simp [offset, roundUp, hl.2]

theorem extent_of_layout {l : layout.NativeLayout} {a : Agreement} (hl : LayoutOf l a) (h : Nat) :
    extent a h = roundUp l.alignment_bytes.val h + l.size_bytes.val := by
  simp [extent, offset_of_layout hl, hl.1]

/-- `Native.Trust`. -/
def absTrust (p : view.PeerCompatibility) : Trust :=
  ⟨p.writer_level.map (·.val), p.reader_level.val,
    (match p.sharing with | .OneWay => false | .Bilateral => true), p.service_level.val⟩

/-- `Agreement.copyService`. -/
def absService (s : Option copy_plan.CopyService) : Option (Nat × Nat) :=
  s.map fun c => (c.reader_level.val, c.service_level.val)

/-- Reservation flag. -/
def reservedB : copy_plan.StorageReservation → Bool
  | .Reserved => true
  | .Unreserved => false

/-- Race-safety flag. -/
def raceFreeB : copy_plan.CopyMechanism → Bool
  | .RaceFree => true
  | .Racing => false

/-- `Native.Path`. -/
def absPath : view.AccessPath → Path
  | .Direct p => .direct (absTrust p)
  | .PrivateCopy c => .copy c.destination.val c.capacity.val (reservedB c.reservation)
      (raceFreeB c.mechanism)

/-- Payload presence flag. -/
def presentB : view.PayloadPresence → Bool
  | .Present => true
  | .Absent => false

/-- Writer exclusion flag. -/
def exclusiveB : view.WriterExclusion → Bool
  | .Exclusive => true
  | .Shared => false

/-- Physical evidence of an arrival agrees with the spec frame. -/
def FrameOf (rf : view.ArrivalFrame) (f : Frame) : Prop :=
  f.base = rf.base.val ∧ f.capacity = rf.capacity.val ∧ f.initialized = rf.initialized.val ∧
    f.generation = rf.generation.val ∧ f.packet.bytes.length = rf.payload_len.val ∧
    f.packet.present = presentB rf.presence ∧ f.exclusive = exclusiveB rf.exclusion ∧
    f.packet.encoding = rf.encoding_id.val

/-- Writer evidence agrees with the spec writer; the fingerprint `fp` of the agreed layout
equals the observed fingerprint exactly when the complete identities agree. -/
def WriterOf (fp : U64) (a : Agreement) : Option view.WriterEvidence → Option Writer → Prop
  | some e, some w => (e.fingerprint = fp ↔ w.identity = a.expected) ∧
      w.generation = e.generation.val ∧ w.hash = e.selector.map (·.val)
  | e, w => e.isNone ∧ w.isNone

/-- A checked Rust wire stands for a spec agreement on mode `m`. Which setup predicate passed is a
separate fact: `Deployment.lean` has the generic one, and the pinned `Native.setup` is its v1 case. -/
def WireOf (w : layout.NativeWire) (m : Mode) (a : Agreement) : Prop :=
  ProfileOf w.route_profile m ∧ LayoutOf w.agreed_layout a ∧ a.encoding = w.encoding_raw.val ∧
    a.path = absPath w.access_path ∧ a.copyService = absService w.service ∧
    a.peerGeneration = w.writer.generation.val ∧ a.requiredHash = w.writer.selector.map (·.val)

/-! ## Lease vocabulary -/

/-- `Rpc.Owner`. -/
def absOwner : lease.ReturnStatus → Rpc.Owner
  | .Held => .held
  | .Deferred => .deferred
  | .Returned => .returned

/-- Immediate completion flag. -/
def immediateB : lease.ReturnTiming → Bool
  | .Immediate => true
  | .Later => false

/-- `Native.Bound` on either clock. -/
def absBound {c : Clock} (b : lease.DeadlineBound) : Bound c := ⟨b.limit.val, b.observed.map (·.val)⟩

/-- `Native.Wait`. -/
def absWait : lease.WaitPolicy → Wait
  | .Idle => .idle
  | .Bounded op ttl => .bounded (absBound op) (ttl.map absBound)

/-- `Native.Signal`. -/
def absSignal : lease.WaitSignal → Signal
  | .Accepted => .accepted
  | .SendFailure => .sendFailure
  | .Cancel => .cancel
  | .Wake => .wake
  | .PeerLoss => .peerLoss
  | .Shutdown => .shutdown

/-- `Native.Progress`. -/
def absProgress : lease.WaitProgress → Progress
  | .Pending => .pending
  | .Success => .success
  | .Failed => .failed
  | .Expired => .expired
  | .Cancelled => .cancelled
  | .ReportedLoss => .reportedLoss

/-- Inverse of `absProgress`. -/
def concProgress : Progress → lease.WaitProgress
  | .pending => .Pending
  | .success => .Success
  | .failed => .Failed
  | .expired => .Expired
  | .cancelled => .Cancelled
  | .reportedLoss => .ReportedLoss

@[simp] theorem absProgress_conc (x : Progress) : absProgress (concProgress x) = x := by
  cases x <;> rfl

/-- `Native.Key`. -/
def absKey (k : lease.StorageKey) : Key :=
  ⟨k.source_base.val, k.storage_generation.val, k.backing_address.val⟩

/-- `Native.Transport`. -/
def absTransport : lease.TransmitPath → Transport
  | .ZeroCopy => .zeroCopy
  | .Owned => .owned
  | .Forwarding addr align mech => .forwarding addr.val align.val (raceFreeB mech)

/-- A Rust transmit state stands for a spec phase; an initialized slot records the written
length and branch of the spec's bytes and partition. -/
def TxRel : lease.TransmitState → Tx → Prop
  | .Pending, t => t = .pending
  | .Granted p n, t => t = .granted (absTransport p) n.val
  | .Initialized p w br, t => ∃ bs part, t = .initialized (absTransport p) bs part ∧
      bs.length = w.val ∧ part.branch = absBranch br
  | .Sent c, t => t = .sent c.val
  | .Returned, t => t = .returned

/-- An admitted arrival carries the storage key, layout and route profile of the spec arrival, and
an image of exactly its payload length. -/
def ArrivalOf (x : arrival.AdmittedArrival) (m : Mode) (a : Agreement) (f : Frame) : Prop :=
  absKey x.lease_key = key f a.path ∧ LayoutOf x.agreed_layout a ∧ ProfileOf x.route_profile m ∧
    (oct x.image).length = f.packet.bytes.length

/-- A Rust lease agrees with a spec lease on every field it carries. -/
def LeaseOf (n : lease.NativeLease) (l : Lease) : Prop :=
  l.identity = absKey n.lease_key ∧ l.owner = absOwner n.holder ∧
    l.layout.size = n.agreed_layout.size_bytes.val ∧
    l.layout.alignment = n.agreed_layout.alignment_bytes.val ∧ l.headerLen = n.header_bytes.val

/-- Declared sender membership flag (`E2E.member`). -/
def declaredB : arrival.SenderMembership → Bool
  | .Declared => true
  | .Undeclared => false

/-- Call tenure correlation flag (`Rpc.correlate`). -/
def matchedB : arrival.CallTieCheck → Bool
  | .Matched => true
  | .Unmatched => false

/-- Common-gate `Native.Refusal` named by a `BorrowError`; `Unscreened` and `ProtectedProfile` are
post-admission lease issuance errors rather than common-screen refusals. -/
def absBorrowError : lease.BorrowError → Option Refusal
  | .Tie => some .tie
  | .Membership => some .membership
  | .Clock => some .clock
  | .Deadline => some .deadline
  | .ResponseAge => some .responseAge
  | .Operation => some .operation
  | .Unprotected => some .unprotected
  | .Unscreened => none
  | .ProtectedProfile => none

/-- A Rust `ScreenCheck` agrees with the spec mode, arrival frame, wait and reply age inputs. -/
def ScreenCheckOf (g : arrival.ScreenCheck) (m : Mode) (f : Frame) (w : Wait)
    (created ttl : Option Nat) : Prop :=
  absWait g.wait = w ∧
    match m with
    | .plain => True
    | .ingress t => declaredB g.sender = member t.plan f.packet.sender
    | .reply c tie =>
        matchedB g.call_tie = (Rpc.correlate c tie).isSome ∧
        declaredB g.sender = member c.plan f.packet.sender ∧
        g.call_deadline.val = c.deadline ∧
        g.response_created.map (·.val) = created ∧
        g.response_ttl.map (·.val) = ttl

/-- Spec-level common-screen conditions witnessing that `assessWithAge` enters `inspectArrival`
with `Native.Screened m a f`. -/
def ScreenedSpec (m : Mode) (a : Agreement) (f : Frame) (w : Wait)
    (created ttl : Option Nat) : Prop :=
  Native.Screened m a f ∧
    match m with
    | .plain => eventOK .plain w = true
    | .ingress t =>
        member t.plan f.packet.sender = true ∧
        eventOK m w = true ∧
        f.packet.present = true ∧ f.packet.encoding = a.encoding
    | .reply c tie =>
        (Rpc.correlate c tie).isSome = true ∧
        member c.plan f.packet.sender = true ∧
        Rpc.timeVerdict c.deadline ⟨wallReading w, created, ttl, eventOK m w⟩ = .onTime ∧
        f.packet.present = true ∧ f.packet.encoding = a.encoding

/-- A Rust `ScreenedArrival` carries a checked wire, frame and spec `ScreenedSpec` proof. -/
def ScreenedOf (sa : arrival.ScreenedArrival) (m : Mode) (a : Agreement) (f : Frame)
    (w : Wait) (created ttl : Option Nat) : Prop :=
  WireOf sa.wire m a ∧ FrameOf sa.frame f ∧ ScreenedSpec m a f w created ttl

end UpWireNativeCore
