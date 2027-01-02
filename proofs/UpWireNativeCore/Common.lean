-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Rem
import UPProtocol.Spec.Wires.Lease
import UPProtocol.Spec.Profile.Wires.Native

/-!
# Shared refinement vocabulary for `up-wire-native`

Abstraction functions and relations from the Aeneas model of the Rust crate to the live
`UPProtocol.Spec.Wires.{Native,Lease,Profile}` and `UPProtocol.Spec.Profile.Wires.Native`
specifications (`up-spec-lean4` `v0.12.1`), checked arithmetic lemmas (`offset`, divisibility,
lossless widening, power-of-two checks), and the bounds-checked big-endian header field decoder.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native

namespace UpWireNativeCore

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

theorem oct_take (f : Slice U8) (n : Nat) (_h : n ≤ f.val.length) :
    oct (Slice.from (f.val.slice 0 n) (by have := f.property; simp [List.slice])) = (oct f).take n := by
  simp [oct, List.slice, List.map_take]

theorem oct_drop (f : Slice U8) (i : Usize) : oct (f.drop i) = (oct f).drop i.val := by
  simp [oct, Slice.drop, List.map_drop]

theorem oct_len (s : Slice U8) : (oct s).length = s.val.length := by simp [oct]

theorem slice_len_le_max {α} (s : Slice α) : s.val.length ≤ Usize.max := s.length_ineq

theorem usize_max_ge : 4294967295 ≤ Usize.max := by
  simp only [Usize.max, Usize.numBits]
  cases System.Platform.numBits_eq <;> simp [*]

theorem bne_true_val {ty : UScalarTy} (a c : UScalar ty) : (a != c) = true ↔ a.val ≠ c.val := by
  rw [bne_iff_ne]; constructor
  · intro h e; exact h ((UScalar.eq_equiv _ _).mpr e)
  · intro h e; exact h (congrArg UScalar.val e)

theorem shr_and_one_eq_one (x i : Nat) : ((x >>> i) &&& 1 = 1) ↔ x.testBit i = true := by
  rw [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  have hmod : (x >>> i) % 2 = 0 ∨ (x >>> i) % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h]

theorem list_set_opt_none {α} : ∀ (l : List α) (i : Nat), l.set_opt i none = l
  | [], _ => by simp
  | _ :: xs, 0 => by simp
  | _ :: xs, i + 1 => by simp [List.set_opt, list_set_opt_none xs i]

theorem list_set_opt_some {α} : ∀ (l : List α) (i : Nat) (y : α), l.set_opt i (some y) = l.set i y
  | [], _, _ => by simp
  | _ :: xs, 0, _ => by simp
  | _ :: xs, i + 1, y => by simp [List.set_opt, list_set_opt_some xs i y]

/-! ## Scalar lemmas and lossless conversion helpers -/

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

@[simp] theorem cast_u64_usize (x : Usize) : (UScalar.cast UScalarTy.U64 x).val = x.val :=
  cast_val_of_lt _ _ (by have := usize_lt x; simp; omega)

@[simp] theorem cast_u64_len {α} (s : Slice α) : (UScalar.cast UScalarTy.U64 (Slice.len s)).val = s.val.length := by
  rw [cast_u64_usize, Slice.len_val]

theorem usize_to_u64_eq (x : Usize) :
    layout.usize_to_u64 x = ok (UScalar.cast UScalarTy.U64 x) := rfl

theorem usize_to_u64_spec (x : Usize) :
    ∃ r, layout.usize_to_u64 x = ok r ∧ r.val = x.val :=
  ⟨UScalar.cast UScalarTy.U64 x, rfl, cast_u64_usize x⟩

@[simp] theorem cast_usize_u32 (x : U32) : (UScalar.cast UScalarTy.Usize x).val = x.val := by
  have hx : x.val < 2 ^ 32 := by have := x.hBounds; simpa using this
  have hge : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    simp only [UScalarTy.numBits]
    cases System.Platform.numBits_eq <;> simp [*]
  exact cast_val_of_lt _ _ (by omega)

theorem u32_to_usize_eq (x : U32) :
    layout.u32_to_usize x = ok (UScalar.cast UScalarTy.Usize x) := rfl

theorem u32_to_usize_spec (x : U32) :
    ∃ r, layout.u32_to_usize x = ok r ∧ r.val = x.val :=
  ⟨UScalar.cast UScalarTy.Usize x, rfl, cast_usize_u32 x⟩

theorem u64_to_u32_checked_spec (n : U64) :
    ∃ r, layout.u64_to_u32_checked n = ok r ∧
      match r with
      | some v => v.val = n.val ∧ n.val < 2 ^ 32
      | none => 2 ^ 32 ≤ n.val := by
  unfold layout.u64_to_u32_checked
  by_cases h : n > 4294967295#u64
  · simp only [h, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    have : 4294967295 < n.val := by simpa using h
    omega
  · have h' : n.val ≤ 4294967295 := by simpa using h
    simp only [h, ↓reduceIte]
    set a := core.num.U64.to_le_bytes n with ha
    have hlen : a.val.length = 8 := by
      rw [ha]; simp [core.num.U64.to_le_bytes, BitVec.toLEBytes_length]
    have h0 : Array.index_usize a 0#usize = ok (a.val[0]'(by omega)) := by
      obtain ⟨r, hr, hval⟩ := ok_of_spec (Array.index_usize_spec a 0#usize (by simp [hlen]))
      rw [hr, hval]; rfl
    have h1 : Array.index_usize a 1#usize = ok (a.val[1]'(by omega)) := by
      obtain ⟨r, hr, hval⟩ := ok_of_spec (Array.index_usize_spec a 1#usize (by simp [hlen]))
      rw [hr, hval]; rfl
    have h2 : Array.index_usize a 2#usize = ok (a.val[2]'(by omega)) := by
      obtain ⟨r, hr, hval⟩ := ok_of_spec (Array.index_usize_spec a 2#usize (by simp [hlen]))
      rw [hr, hval]; rfl
    have h3 : Array.index_usize a 3#usize = ok (a.val[3]'(by omega)) := by
      obtain ⟨r, hr, hval⟩ := ok_of_spec (Array.index_usize_spec a 3#usize (by simp [hlen]))
      rw [hr, hval]; rfl
    set res := core.num.U32.from_le_bytes (Array.make 4#usize [
      a.val[0]'(by omega), a.val[1]'(by omega), a.val[2]'(by omega), a.val[3]'(by omega)])
    have hrun : (do
        let a1 ← lift (core.num.U64.to_le_bytes n)
        let b0 ← Array.index_usize a1 0#usize
        let b1 ← Array.index_usize a1 1#usize
        let b2 ← Array.index_usize a1 2#usize
        let b3 ← Array.index_usize a1 3#usize
        let i ← lift (core.num.U32.from_le_bytes (Array.make 4#usize [ b0, b1, b2, b3 ]))
        ok (some i)) = ok (some res) := by
      simp only [← ha, lift, bind_ok]
      rw [h0, bind_ok, h1, bind_ok, h2, bind_ok, h3, bind_ok]
    have hbv : res.bv = n.bv.setWidth 32 := by
      apply BitVec.eq_of_getElem_eq
      intro j hj
      simp only [res, core.num.U32.from_le_bytes, U32.bv, BitVec.getElem_cast, BitVec.getElem_setWidth]
      rw [BitVec.fromLEBytes_getElem]
      have hbyte : ∀ k (hk : k < 4),
          U8.bv (a.val[k]'(by omega)) =
            n.bv.toLEBytes[k]'(by simp [BitVec.toLEBytes_length]; omega) := by
        intro k hk
        have heq : a.val = n.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
          simp [ha, core.num.U64.to_le_bytes]
        have hg := congrArg (fun l => l[k]?) heq
        have h1 : a.val[k]? = some (a.val[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
        have h2 : (n.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[k]? =
            some (@UScalar.mk UScalarTy.U8 (n.bv.toLEBytes[k]'(by simp [BitVec.toLEBytes_length]; omega))) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem (by simp [BitVec.toLEBytes_length]; omega), Option.map_some]
        rw [h1, h2, Option.some.injEq] at hg
        rw [hg]
      have hj64 : j < 64 := by omega
      have hstep : ∀ k (hk : k < 4), j / 8 = k →
          Byte.testBit (U8.bv (a.val[k]'(by omega))) (j % 8) = n.bv.getLsbD j := by
        intro k hk hkd
        rw [hbyte k hk, BitVec.toLEBytes_getElem_testBit n.bv k (j % 8)
          (by simp [BitVec.toLEBytes_length]; omega) (by omega), BitVec.getLsbD_eq_getElem hj64]
        have he : 8 * k + j % 8 = j := by omega
        simp [he]
      have hidx : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 := by omega
      rcases hidx with hd | hd | hd | hd
      · simp only [hd, List.map_cons, List.map_nil, List.getElem_cons_zero, Array.make_val]
        exact hstep 0 (by omega) hd
      · simp only [hd, List.map_cons, List.map_nil, List.getElem_cons_succ, List.getElem_cons_zero,
          Array.make_val]
        exact hstep 1 (by omega) hd
      · simp only [hd, List.map_cons, List.map_nil, List.getElem_cons_succ, List.getElem_cons_zero,
          Array.make_val]
        exact hstep 2 (by omega) hd
      · simp only [hd, List.map_cons, List.map_nil, List.getElem_cons_succ, List.getElem_cons_zero,
          Array.make_val]
        exact hstep 3 (by omega) hd
    have hval : res.val = n.val := by
      have hn : n.bv.toNat ≤ 4294967295 := h'
      change res.bv.toNat = n.bv.toNat
      rw [hbv, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    exact ⟨some res, hrun, hval, by omega⟩

theorem from_u64_u32_val (x : U32) : (core.convert.num.FromU64U32.from x).val = x.val :=
  core.convert.num.FromU64U32.from_val_eq x

theorem from_u128_u8_val (x : U8) : (core.convert.num.FromU128U8.from x).val = x.val :=
  core.convert.num.FromU128U8.from_val_eq x

theorem array_index_usize_eq {α : Type} {n : Usize} (v : Array α n) (i : Usize)
    (hi : i.val < v.val.length) :
    Array.index_usize v i = ok (v.val[i.val]'hi) := by
  obtain ⟨r, hr, hval⟩ := ok_of_spec (Array.index_usize_spec v i hi)
  rw [hr, hval]

/-- `layout.u32_to_u64` widens a `u32` via little-endian bytes to the exact same `u64` value as
`core.convert.num.FromU64U32.from`. -/
theorem u32_to_u64_eq (x : U32) :
    layout.u32_to_u64 x = ok (core.convert.num.FromU64U32.from x) := by
  unfold layout.u32_to_u64
  set a := core.num.U32.to_le_bytes x with ha
  have hlen : a.val.length = 4 := by
    rw [ha]; simp [core.num.U32.to_le_bytes, BitVec.toLEBytes_length]
  have h0 : Array.index_usize a 0#usize = ok (a.val[0]'(by omega)) :=
    array_index_usize_eq a 0#usize (by simp [hlen])
  have h1 : Array.index_usize a 1#usize = ok (a.val[1]'(by omega)) :=
    array_index_usize_eq a 1#usize (by simp [hlen])
  have h2 : Array.index_usize a 2#usize = ok (a.val[2]'(by omega)) :=
    array_index_usize_eq a 2#usize (by simp [hlen])
  have h3 : Array.index_usize a 3#usize = ok (a.val[3]'(by omega)) :=
    array_index_usize_eq a 3#usize (by simp [hlen])
  simp only [lift, bind_ok]
  rw [h0, bind_ok, h1, bind_ok, h2, bind_ok, h3, bind_ok]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  show (core.num.U64.from_le_bytes _).bv.toNat = (core.convert.num.FromU64U32.from x).bv.toNat
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simp only [core.num.U64.from_le_bytes, core.convert.num.FromU64U32.from, U64.bv,
    BitVec.getElem_cast, BitVec.getElem_setWidth]
  rw [BitVec.fromLEBytes_getElem]
  have hbv : ∀ k (hk : k < 4),
      U8.bv (a.val[k]'(by omega)) =
        x.bv.toLEBytes[k]'(by simp [BitVec.toLEBytes_length]; omega) := by
    intro k hk
    have heq : a.val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
      simp [ha, core.num.U32.to_le_bytes]
    have hg := congrArg (fun l => l[k]?) heq
    have h1 : a.val[k]? = some (a.val[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have h2 : (x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[k]? =
        some (@UScalar.mk UScalarTy.U8 (x.bv.toLEBytes[k]'(by simp [BitVec.toLEBytes_length]; omega))) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (by simp [BitVec.toLEBytes_length]; omega), Option.map_some]
    rw [h1, h2, Option.some.injEq] at hg
    rw [hg]
  by_cases hj32 : j < 32
  · have hidx : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 := by omega
    have hstep : ∀ k (hk : k < 4), j / 8 = k →
        Byte.testBit (U8.bv (a.val[k]'(by omega))) (j % 8) = x.bv.getLsbD j := by
      intro k hk hkd
      rw [hbv k hk, BitVec.toLEBytes_getElem_testBit x.bv k (j % 8) (by simp [BitVec.toLEBytes_length]; omega)
        (by omega), BitVec.getLsbD_eq_getElem hj32]
      have he : 8 * k + j % 8 = j := by omega
      simp [he]
    rcases hidx with hd | hd | hd | hd
    · simp only [hd, List.map_cons, List.map_nil, List.getElem_cons_zero, Array.make_val]
      exact hstep 0 (by omega) hd
    · simp only [hd, List.map_cons, List.map_nil, List.getElem_cons_succ, List.getElem_cons_zero,
        Array.make_val]
      exact hstep 1 (by omega) hd
    · simp only [hd, List.map_cons, List.map_nil, List.getElem_cons_succ, List.getElem_cons_zero,
        Array.make_val]
      exact hstep 2 (by omega) hd
    · simp only [hd, List.map_cons, List.map_nil, List.getElem_cons_succ, List.getElem_cons_zero,
        Array.make_val]
      exact hstep 3 (by omega) hd
  · have hzero : Byte.testBit (U8.bv 0#u8) (j % 8) = false := by
      simp [Byte.testBit]
    have hrhs : x.bv.getLsbD j = false := BitVec.getLsbD_of_ge x.bv j (by omega)
    rw [hrhs]
    have hd4 : j / 8 = 4 ∨ j / 8 = 5 ∨ j / 8 = 6 ∨ j / 8 = 7 := by omega
    rcases hd4 with hd | hd | hd | hd <;>
      simp only [hd, List.map_cons, List.map_nil, List.getElem_cons_succ, List.getElem_cons_zero,
        Array.make_val, hzero]

theorem u32_to_u64_spec (x : U32) :
    ∃ r, layout.u32_to_u64 x = ok r ∧ r.val = x.val :=
  ⟨core.convert.num.FromU64U32.from x, u32_to_u64_eq x, from_u64_u32_val x⟩

/-- `layout.is_power_of_two_u32` agrees with the exact `Identity.structured` alignment predicate
`0 < value.val && (value.val &&& (value.val - 1)) == 0`. -/
theorem is_power_of_two_u32_eq (x : U32) :
    layout.is_power_of_two_u32 x = ok (decide (0 < x.val) && ((x.val &&& (x.val - 1)) == 0)) := by
  unfold layout.is_power_of_two_u32
  by_cases hx : x = 0#u32
  · subst hx; simp
  · have hpos : 0 < x.val := by
      have : x.val ≠ 0 := fun h => hx (UScalar.eq_of_val_eq (by simpa using h))
      omega
    have hne : (x != 0#u32) = true := by simpa using hx
    simp only [hne, ↓reduceIte, lift, bind_ok]
    congr 1
    have hsub : (core.num.U32.wrapping_sub x 1#u32).val = x.val - 1 := by
      rw [core.num.U32.wrapping_sub_val_eq]
      have hsz : UScalar.size UScalarTy.U32 = 2 ^ 32 := by rw [UScalar.size_def]; rfl
      have hb : x.val < 2 ^ 32 := by have := x.hBounds; simpa using this
      have h1 : (1#u32 : U32).val = 1 := rfl
      rw [hsz, h1, show x.val + (2 ^ 32 - 1) = (x.val - 1) + 2 ^ 32 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hand : (x &&& core.num.U32.wrapping_sub x 1#u32).val = x.val &&& (x.val - 1) := by
      rw [UScalar.val_and, hsub]
    simp only [hpos, decide_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, beq_iff_eq]
    constructor
    · intro h; rw [← hand, h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by rw [hand, h]; rfl)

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

theorem u16_bne_eq (x y : U16) : (x != y) = !decide (x.val = y.val) := by
  by_cases h : x = y
  · subst h; simp
  · have : x.val ≠ y.val := fun e => h (UScalar.eq_of_val_eq e)
    simp [h, this]

theorem checked_add_cases (x y : U64) :
    (U64.checked_add x y = none ∧ U64.max < x.val + y.val) ∨
      (∃ z, U64.checked_add x y = some z ∧ z.val = x.val + y.val) := by
  have h := core.num.checked_add_UScalar_bv_spec x y
  simp only [U64.checked_add]
  split at h
  · rename_i z hz; exact Or.inr ⟨z, hz, h.2.1⟩
  · rename_i hz; exact Or.inl ⟨hz, by simpa using h⟩

theorem checked_add_is_some_iff (x y : U64) :
    core.option.Option.is_some (U64.checked_add x y) = decide (x.val + y.val ≤ U64.max) := by
  rcases checked_add_cases x y with ⟨h, hgt⟩ | ⟨z, h, hz⟩
  · rw [h]; simp only [core.option.Option.is_some, u64_max_eq] at hgt ⊢; simp [show ¬ x.val + y.val ≤ 18446744073709551615 by omega]
  · rw [h]; simp only [core.option.Option.is_some, u64_max_eq]
    have hb : z.val < 18446744073709551616 := by have := z.hBounds; simpa using this
    simp [show x.val + y.val ≤ 18446744073709551615 by omega]

/-! ## Divisibility with natural-number semantics (`x % 0 = x`) -/

theorem divisible_eq (x d : U64) : layout.divisible x d = ok (decide (x.val % d.val = 0)) := by
  unfold layout.divisible
  have h := core.num.checked_rem_UScalar_bv_spec x d
  simp only [checked_rem_eq, U64.checked_rem, bind_ok]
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
  simp only [u32_to_u64_eq, bind_ok]
  have hc := core.num.checked_rem_UScalar_bv_spec (core.convert.num.FromU64U32.from h)
    (core.convert.num.FromU64U32.from l.alignment_bytes)
  simp only [checked_rem_eq, U64.checked_rem, lift, bind_ok]
  have hh := h.hBounds; have ha := l.alignment_bytes.hBounds
  split at hc
  · rename_i z hz
    simp only [hz]
    obtain ⟨hnz, hzv, _⟩ := hc
    simp only [from_u64_u32_val] at hnz hzv
    have hA : 0 < l.alignment_bytes.val := by omega
    rw [roundUp_pos _ _ hA]
    split
    · refine ⟨_, rfl, ?_⟩
      have h0 : h.val % l.alignment_bytes.val = 0 := by rw [← hzv]; rfl
      simp only [from_u64_u32_val, h0, ↓reduceIte]
    · rename_i z0
      refine ⟨_, rfl, ?_⟩
      have hz0 : z.val ≠ 0 := by intro e; apply z0; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
      have hzlt : z.val < l.alignment_bytes.val := by rw [hzv]; exact Nat.mod_lt _ hA
      change (UScalar.saturating_add _ (UScalar.saturating_sub _ _)).val = _
      rw [sat_add_val_of_le, sat_sub_val]
      · simp only [from_u64_u32_val, hzv, show ¬ h.val % l.alignment_bytes.val = 0 by omega, ↓reduceIte]
      · rw [sat_sub_val]; simp only [from_u64_u32_val, UScalar.max]; simp at hh ha ⊢; omega
  · rename_i hz
    simp only [hz]
    refine ⟨_, rfl, ?_⟩
    simp only [from_u64_u32_val] at hc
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
  simp only [hr, u32_to_u64_eq, bind_ok, lift]
  refine ⟨_, rfl, hv, ?_⟩
  have hb := roundUp_lt l.alignment_bytes.val h.val (by have := l.alignment_bytes.hBounds; simpa using this)
    (by have := h.hBounds; simpa using this)
  have hs := l.size_bytes.hBounds
  change (UScalar.saturating_add _ _).val = _
  rw [sat_add_val_of_le, hv, from_u64_u32_val]
  rw [from_u64_u32_val, hv]; simp only [UScalar.max]; simp at hs ⊢; omega

/-! ## Bounds-checked big-endian header fields (`E2E.field`) -/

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
      idx.val ≤ tail.length →
      acc.bv = BitVec.ofNat 128 (readBE ((oct tail).take idx.val)) →
      profile.read_field_loop width tail acc idx
        ⦃ r =>
          match r with
          | none => tail.length < width.val
          | some v => width.val ≤ tail.length ∧
              v.bv = BitVec.ofNat 128 (readBE ((oct tail).take width.val)) ⦄
  | 0, acc, idx, hk, hj, hle, hacc => by
    rw [profile.read_field_loop, loop.eq_1]
    have hjw : ¬ idx < width := by scalar_tac
    have hidx : idx.val = width.val := by omega
    simp only [profile.read_field_loop.body, hjw, ↓reduceIte, bind_ok, WP.spec_ok]
    exact ⟨by omega, by rw [← hidx, hacc]⟩
  | k + 1, acc, idx, hk, hj, hle, hacc => by
    rw [profile.read_field_loop, loop.eq_1]
    have hjw : idx < width := by scalar_tac
    by_cases hin : idx.val < tail.length
    · have hlt : idx.val < tail.val.length := hin
      simp only [profile.read_field_loop.body, hjw, ↓reduceIte, core.slice.Slice.get,
        core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt, bind_ok, lift]
      have hsucc := usize_succ idx width.val (by scalar_tac) (by scalar_tac)
      have ih := read_field_loop_spec width tail k
        (core.num.U128.wrapping_add (core.num.U128.wrapping_mul acc 256#u128)
          (core.convert.num.FromU128U8.from tail.val[idx.val]))
        (core.num.Usize.saturating_add idx 1#usize) (by omega) (by omega) (by omega) (by
          rw [hsucc, List.take_add_one, List.getElem?_eq_getElem (by simpa using hlt),
            Option.toList_some, readBE_append_single]
          simp only [core.num.U128.wrapping_add_bv_eq, core.num.U128.wrapping_mul_bv_eq, hacc,
            core.convert.num.FromU128U8.from_bv_eq]
          apply BitVec.eq_of_toNat_eq
          simp [oct, BitVec.toNat_mul, BitVec.toNat_add])
      simp only [profile.read_field_loop, profile.read_field_loop.body,
        core.slice.Slice.get, core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq, bind_ok, lift] at ih
      exact ih
    · have hlt : ¬ idx.val < tail.val.length := hin
      simp only [profile.read_field_loop.body, hjw, ↓reduceIte, core.slice.Slice.get,
        core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq, List.getElem?_eq_none (by omega : tail.val.length ≤ idx.val), bind_ok,
        WP.spec_ok]
      omega

theorem read_field_bv (frame : Slice U8) (offset width : Usize) :
    profile.read_field frame offset width
      ⦃ r =>
        match r with
        | none => frame.length < offset.val + width.val
        | some v => offset.val + width.val ≤ frame.length ∧
            v.bv = BitVec.ofNat 128 (E2E.field (oct frame) offset.val width.val) ⦄ := by
  unfold profile.read_field
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  split
  · rename_i hoff
    simp only [bind_ok]
    have hd : oct (frame.drop offset) = (oct frame).drop offset.val := by
      simp [oct, Slice.drop, List.map_drop]
    have hdl : (frame.drop offset).length = frame.length - offset.val := by
      simp [Slice.length, Slice.drop]
    have hspec := read_field_loop_spec width (frame.drop offset) width.val 0#u128 0#usize
      (by simp) (by simp) (by simp) (by simp [readBE, readLE])
    obtain ⟨r, hr, hpost⟩ := ok_of_spec hspec
    rw [hr]
    simp only [WP.spec_ok]
    cases r with
    | none => simp only [hdl] at hpost; omega
    | some v =>
      simp only [hdl, hd] at hpost
      exact ⟨by omega, hpost.2⟩
  · rename_i hoff
    simp only [bind_ok, WP.spec_ok]
    have : frame.length < offset.val := by
      have : ¬ offset.val ≤ frame.val.length := by simpa [Slice.length] using hoff
      simp [Slice.length]; omega
    omega

/-- Bounds-checked header field decode: returns `none` when `offset + width > frame.length`, and
for widths of at most 16 octets when in bounds returns `some r` with `r.val = E2E.field (oct frame) offset width`. -/
theorem read_field_spec (frame : Slice U8) (offset width : Usize) (hw : width.val ≤ 16) :
    ∃ r, profile.read_field frame offset width = ok r ∧
      match r with
      | none => frame.length < offset.val + width.val
      | some v => offset.val + width.val ≤ frame.length ∧
          v.val = E2E.field (oct frame) offset.val width.val := by
  obtain ⟨r, hr, hpost⟩ := ok_of_spec (read_field_bv frame offset width)
  refine ⟨r, hr, ?_⟩
  cases r with
  | none => exact hpost
  | some v =>
    refine ⟨hpost.1, ?_⟩
    have hlt := field_lt (oct frame) offset.val width.val
    have h16 : 256 ^ width.val ≤ 2 ^ 128 := by
      calc 256 ^ width.val ≤ 256 ^ 16 := Nat.pow_le_pow_right (by norm_num) hw
        _ = 2 ^ 128 := by norm_num
    have : v.val = v.bv.toNat := rfl
    rw [this, hpost.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem read_field_some_of_le (frame : Slice U8) (offset width : Usize) (hw : width.val ≤ 16)
    (hle : offset.val + width.val ≤ frame.length) :
    ∃ v, profile.read_field frame offset width = ok (some v) ∧
      v.val = E2E.field (oct frame) offset.val width.val := by
  obtain ⟨r, hr, hpost⟩ := read_field_spec frame offset width hw
  cases r with
  | none => omega
  | some v => exact ⟨v, hr, hpost.2⟩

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

/-- A checked Rust wire stands for a spec agreement on mode `m`. -/
def WireOf (w : layout.NativeWire) (m : Mode) (a : Agreement) : Prop :=
  ProfileOf w.route_profile m ∧ LayoutOf w.agreed_layout a ∧ a.encoding = w.encoding_raw.val ∧
    a.path = absPath w.access_path ∧ a.copyService = absService w.service ∧
    a.peerGeneration = w.writer.generation.val ∧ a.requiredHash = w.writer.selector.map (·.val)

/-- Address-space representability for an arrival frame and its route path: neither the source
allocation nor any private-copy destination wraps past `U64.max`. -/
def RangeSafe (a : Agreement) (f : Frame) : Prop :=
  f.base + f.capacity ≤ U64.max ∧
    match a.path with
    | .direct _ => True
    | .copy dest cap _ _ => dest + cap ≤ U64.max

/-- The judged storage range (arrival allocation on `Direct`, private copy area on `PrivateCopy`)
is non-null, non-wrapping in `u64`, and wide enough for the arrival's byte extent. -/
def judgedStorageSafe (a : Agreement) (f : Frame) : Prop :=
  match a.path with
  | .direct _ =>
      f.base ≠ 0 ∧ f.base + f.capacity ≤ U64.max ∧ f.packet.bytes.length ≤ f.capacity
  | .copy dest cap _ _ =>
      dest ≠ 0 ∧ dest + cap ≤ U64.max ∧ f.packet.bytes.length ≤ cap

/-- Active pre-shifted covered spans stored on a `NativeWire` (empty if count exceeds `32`). -/
def coveredSpansOf (w : layout.NativeWire) : List up_wire_e2e.profile1.CoveredSpan :=
  if w.covered_span_count.val ≤ 32 then
    w.covered_spans.val.take w.covered_span_count.val
  else []

/-- Active declared sender Data-IDs stored on a `NativeWire` (empty if count exceeds `16`). -/
def declaredSendersOf (w : layout.NativeWire) : List up_wire_e2e.data_id.DataId :=
  if w.declared_sender_count.val ≤ 16 then
    w.declared_senders.val.take w.declared_sender_count.val
  else []

/-- Whether an optional sender `DataId` is listed in `w`'s declared-sender table. -/
def senderInWire (w : layout.NativeWire) (s : Option up_wire_e2e.data_id.DataId) : Bool :=
  match s with
  | none => false
  | some d => decide (d.raw.val ∈ (declaredSendersOf w).map (·.raw.val))

/-- Abstract a `up-wire-e2e` `SequenceStamp` to `E2E.Stamp`. -/
def absStamp (s : up_wire_e2e.stamp.SequenceStamp) : E2E.Stamp :=
  ⟨s.counter.raw.val, s.incarnation.raw.val⟩

/-- Abstract a Rust `CallTenure` to `Rpc.Tenure`. -/
def absTenure (t : arrival.CallTenure) : Rpc.Tenure :=
  ⟨t.method.val, t.request_id.val, t.generation.val⟩

/-- A Rust `PendingCall` agrees with the live `Rpc.Client` call state and reply echo expectation. -/
def PendingCallOf (pc : arrival.PendingCall) (c : Rpc.Client) (pkt : Rpc.Packet) : Prop :=
  absTenure pc.tenure = c.tenure ∧
  pc.route_method.val = c.plan.key.resource ∧
  c.plan.key.kind = .response ∧
  (pc.state = .Open ↔ c.openCall = true ∧ c.claimed = false) ∧
  pc.deadline.val = c.deadline ∧
  pc.reply.client_id.raw.val = c.clientID ∧
  absStamp pc.reply.sent_stamp = c.sent ∧
  pc.reply.outer_commstatus.raw.val = pkt.outer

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
  absKey x.lease_key = key f a.path ∧ LayoutOf x.wire.agreed_layout a ∧
    ProfileOf x.wire.route_profile m ∧ (oct x.image).length = f.packet.bytes.length

/-- A Rust lease agrees with a spec lease on every field it carries. -/
def LeaseOf (n : lease.NativeLease) (l : Lease) : Prop :=
  l.identity = absKey n.lease_key ∧ l.owner = absOwner n.holder ∧
    l.layout.size = n.agreed_layout.size_bytes.val ∧
    l.layout.alignment = n.agreed_layout.alignment_bytes.val ∧ l.headerLen = n.header_bytes.val

/-- Map a receive-side `E2eError` to the live `E2E.Fault`. -/
def absFault? : up_wire_e2e.profile1.E2eError → Option E2E.Fault
  | .Corrupt => some .corrupt
  | .UndeclaredId => some .undeclaredID
  | .IdentityMismatch => some .identityMismatch
  | _ => none

/-- `Native.Refusal` named by a `BorrowError`; issuance-guard errors (`Unscreened`,
`ProtectedProfile`, `PlainProfile`) and verified non-value replies (`NonValueResponse`) carry no
error refusal. -/
def absBorrowError : lease.BorrowError → Option Refusal
  | .Tie => some .tie
  | .Membership => some .membership
  | .Clock => some .clock
  | .Deadline => some .deadline
  | .ResponseAge => some .responseAge
  | .Operation => some .operation
  | .Unprotected => some .unprotected
  | .Wire e => (absFault? e).map .wire
  | .Misaddressed => some .misaddressed
  | .Stale => some .stale
  | .WrongCall => some .wrongCall
  | .OuterStatus => some .outerStatus
  | .Unscreened => none
  | .ProtectedProfile => none
  | .PlainProfile => none
  | .NonValueResponse _ => none

/-- A Rust `ScreenCheck` agrees with the route wire's declared senders, spec mode, arrival frame,
wait policy, and response call tenure / age inputs. -/
def ScreenCheckOf (w : layout.NativeWire) (g : arrival.ScreenCheck) (m : Mode) (f : Frame)
    (wait : Wait) (created ttl : Option Nat) : Prop :=
  absWait g.wait = wait ∧
    match m with
    | .plain => True
    | .ingress t =>
        senderInWire w g.sender = member t.plan f.packet.sender
    | .reply c tie =>
        senderInWire w g.sender = member c.plan f.packet.sender ∧
        match g.response with
        | none => Rpc.correlate c tie = none
        | some resp =>
            PendingCallOf resp.call c f.packet ∧
            absTenure resp.observed = tie ∧
            resp.response_created.map (·.val) = created ∧
            resp.response_ttl.map (·.val) = ttl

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

/-- Carried sender and reply expectations attached to a screened/pending/admitted arrival. -/
def ScreenedCarry (w : layout.NativeWire) (expected_sender : Option up_wire_e2e.data_id.DataId)
    (reply : Option up_wire_e2e.response.ReplyExpectation) (m : Mode) (f : Frame) : Prop :=
  match m with
  | .plain => expected_sender = none ∧ reply = none
  | .ingress _ =>
      ∃ d, expected_sender = some d ∧
        d.raw.val ∈ (declaredSendersOf w).map (·.raw.val) ∧
        reply = none
  | .reply c _ =>
      ∃ d rep, expected_sender = some d ∧
        d.raw.val ∈ (declaredSendersOf w).map (·.raw.val) ∧
        reply = some rep ∧
        rep.client_id.raw.val = c.clientID ∧
        absStamp rep.sent_stamp = c.sent ∧
        rep.outer_commstatus.raw.val = f.packet.outer

/-- A Rust `ScreenedArrival` carries a checked wire, frame, carried sender/reply expectations,
and spec `ScreenedSpec` proof. -/
def ScreenedOf (sa : arrival.ScreenedArrival) (m : Mode) (a : Agreement) (f : Frame)
    (w : Wait) (created ttl : Option Nat) : Prop :=
  WireOf sa.wire m a ∧ FrameOf sa.frame f ∧ ScreenedSpec m a f w created ttl ∧
    ScreenedCarry sa.wire sa.expected_sender sa.reply m f

/-- `Native.precopy` after its setup guard (for arbitrary deployment profiles `Native.NativeProfile`). -/
def admission (m : Mode) (a : Agreement) (f : Frame) : Except Refusal Native.AdmittedExtent := do
  let pkt := f.packet
  if header m = 0 then
    if !pkt.present then throw .missingPayload
    if pkt.encoding != a.encoding then throw .encoding
  if !storageOK a f || !permitted a.path a f then throw .storage
  let some x := admittedExtent m a pkt.bytes.length | throw .length
  if x = .value then valueIdentity m a f
  return x

theorem precopy_eq_admission (m : Mode) (a : Agreement) (f : Frame) (h : setup a (header m) = none) :
    Native.precopy m a f = admission m a f := by
  unfold Native.precopy admission
  simp only [h]
  rfl

/-- `Native.writeOnce` after its setup guard. -/
def writeAdmitted (tx : Tx) (a : Agreement) (h : Nat) (bs : Bytes) : Option Tx := do
  let .granted path n := tx | none
  guard (forwardingOK a h path = true)
  let br := writeBranch h bs
  let part ← layoutPartition a h br
  guard (n = extent a h ∧ bs.length = writeExtent a h br ∧ bs.length ≤ n)
  guard (br = .headerOnly → methodOK .response bs = true ∧ field bs 4 4 = 48)
  return .initialized path bs part

theorem writeOnce_eq_writeAdmitted (tx : Tx) (a : Agreement) (h : Nat) (bs : Bytes)
    (hs : setup a h = none) : writeOnce tx a h bs = writeAdmitted tx a h bs := by
  unfold writeOnce writeAdmitted
  cases tx <;> simp [hs, guard]

end UpWireNativeCore
