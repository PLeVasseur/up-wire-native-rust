-- SPDX-License-Identifier: Apache-2.0
import UpWireNative.Funs

/-!
# Division-free remainder (`layout.checked_rem`)

`layout.checked_rem` computes `value % divisor` by restoring shift-subtract long division in pure
`u64` arithmetic with an explicit carry check when `rest >= 2^63`, so the crate links no division
instruction, no soft-division runtime helper, and no `u128` widening casts. Its loop keeps the
partial remainder of the bits read so far: after reading every bit above position `k`,
`rest = (value / 2 ^ k) % divisor`. `checked_rem_eq` shows that the function returns exactly
`U64.checked_rem` (`none` for divisor zero, otherwise `some (value % divisor)`).
-/

open Aeneas Aeneas.Std Result

namespace UpWireNativeCore

/-- One long-division step: appending the next lower bit `b` of `2 * q + b` to the partial
remainder `q % m` and subtracting `m` at most once yields `(2 * q + b) % m`. -/
theorem rem_step (q b m : Nat) (hm : 0 < m) (hb : b < 2) :
    (if 2 * (q % m) + b ≥ m then 2 * (q % m) + b - m else 2 * (q % m) + b) = (2 * q + b) % m := by
  have hr := Nat.mod_lt q hm
  have key : (2 * q + b) % m = (2 * (q % m) + b) % m := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (2 * (q % m)), Nat.mul_mod 2 (q % m), Nat.mod_mod]
  rw [key]
  generalize q % m = r at *
  split_ifs with h
  · have h1 : 2 * r + b - m < m := by omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt h1]
  · have h1 : 2 * r + b < m := by omega
    rw [Nat.mod_eq_of_lt h1]

theorem sat_sub_one_val (x : U32) : (core.num.U32.saturating_sub x 1#u32).val = x.val - 1 := by
  change (UScalar.saturating_sub _ _).val = _
  simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, Nat.zero_max]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  simp only [UScalar.val] at this
  have h1 : (1#u32 : U32).bv.toNat = 1 := rfl
  rw [h1]
  omega

/-- `value >>> s` for an in-range shift returns the natural-number quotient by `2 ^ s`. -/
theorem shr_eq (value : U64) (s : U32) (hs : s.val < 64) :
    ∃ z, value >>> s = ok z ∧ z.val = value.val / 2 ^ s.val := by
  refine ⟨⟨value.bv.ushiftRight s.val⟩, ?_, ?_⟩
  · simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight]
    have hs' : s.val < UScalarTy.U64.numBits := by simpa using hs
    simp only [hs', ↓reduceIte]
  · show (value.bv.ushiftRight s.val).toNat = value.bv.toNat / 2 ^ s.val
    show (value.bv >>> s.val).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem checked_rem_loop_unfold (value divisor rest : U64) (bit : U32) :
    layout.checked_rem_loop value divisor rest bit =
      (do
        let r ← layout.checked_rem_loop.body value divisor rest bit
        match r with
        | .cont (rest', bit') => layout.checked_rem_loop value divisor rest' bit'
        | .done y => ok y) := by
  rw [layout.checked_rem_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨a, b⟩ | y <;> rfl

theorem checked_rem_loop_spec (value divisor : U64) (hm0 : 0 < divisor.val) :
    ∀ (k : Nat) (rest : U64) (bit : U32), bit.val = k → k ≤ 64 →
      rest.val = (value.val / 2 ^ k) % divisor.val →
      ∃ r, layout.checked_rem_loop value divisor rest bit = ok r ∧ r.val = value.val % divisor.val
  | 0, rest, bit, hk, _, hr => by
    rw [checked_rem_loop_unfold]
    have hb : ¬ (bit > 0#u32) := by intro h; scalar_tac
    simp only [layout.checked_rem_loop.body, hb, ↓reduceIte, bind_ok]
    exact ⟨rest, rfl, by simpa using hr⟩
  | k + 1, rest, bit, hk, hk64, hr => by
    rw [checked_rem_loop_unfold]
    have hb : bit > 0#u32 := by scalar_tac
    have hsub : (core.num.U32.saturating_sub bit 1#u32).val = k := by rw [sat_sub_one_val]; omega
    obtain ⟨z, hz, hzv⟩ := shr_eq value (core.num.U32.saturating_sub bit 1#u32) (by omega)
    simp only [layout.checked_rem_loop.body, hb, ↓reduceIte, bind_ok, lift, hz]
    have hdm : divisor.val < 2 ^ 64 := by have := divisor.hBounds; simpa using this
    have hrlt : rest.val < divisor.val := by rw [hr]; exact Nat.mod_lt _ hm0
    have hdig : (z &&& 1#u64).val = (value.val / 2 ^ k) % 2 := by
      rw [UScalar.val_and, hzv, hsub]
      exact Nat.and_one_is_mod _
    have hd2 : (value.val / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by rw [UScalar.size_def]; rfl
    have hsh_raw : (core.num.U64.wrapping_add (core.num.U64.wrapping_mul rest 2#u64) (z &&& 1#u64)).val =
        (2 * rest.val + (value.val / 2 ^ k) % 2) % 2 ^ 64 := by
      rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, hdig, hsz]
      have h2 : (2#u64 : U64).val = 2 := rfl
      rw [h2, Nat.mod_add_mod, Nat.mul_comm]
    have hq : value.val / 2 ^ k = 2 * (value.val / 2 ^ (k + 1)) + (value.val / 2 ^ k) % 2 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
    have hstep := rem_step (value.val / 2 ^ (k + 1)) ((value.val / 2 ^ k) % 2) divisor.val hm0 hd2
    rw [← hr, ← hq] at hstep
    by_cases hcarry : rest ≥ 9223372036854775808#u64
    · have hcarry' : 2 ^ 63 ≤ rest.val := by
        change (9223372036854775808#u64 : U64).val ≤ rest.val at hcarry
        have : (9223372036854775808#u64 : U64).val = 2 ^ 63 := by decide
        omega
      have hsh_val : (core.num.U64.wrapping_add (core.num.U64.wrapping_mul rest 2#u64) (z &&& 1#u64)).val =
          2 * rest.val + (value.val / 2 ^ k) % 2 - 2 ^ 64 := by
        rw [hsh_raw]; omega
      have hge : 2 * rest.val + (value.val / 2 ^ k) % 2 ≥ divisor.val := by omega
      simp only [hcarry, ↓reduceIte, bind_ok]
      refine checked_rem_loop_spec value divisor hm0 k _ _ hsub (by omega) ?_
      rw [core.num.U64.wrapping_sub_val_eq, hsh_val, hsz, ← hstep]
      simp only [hge, ↓reduceIte]
      have heq : 2 * rest.val + (value.val / 2 ^ k) % 2 - 2 ^ 64 + (2 ^ 64 - divisor.val) =
          2 * rest.val + (value.val / 2 ^ k) % 2 - divisor.val := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]
    · have hncarry : rest.val < 2 ^ 63 := by
        have hlt : rest.val < (9223372036854775808#u64 : U64).val := Nat.lt_of_not_ge hcarry
        have : (9223372036854775808#u64 : U64).val = 2 ^ 63 := by decide
        omega
      have hsh_val : (core.num.U64.wrapping_add (core.num.U64.wrapping_mul rest 2#u64) (z &&& 1#u64)).val =
          2 * rest.val + (value.val / 2 ^ k) % 2 := by
        rw [hsh_raw, Nat.mod_eq_of_lt (by omega)]
      simp only [hcarry, ↓reduceIte]
      by_cases hc : core.num.U64.wrapping_add (core.num.U64.wrapping_mul rest 2#u64) (z &&& 1#u64) ≥ divisor
      · have hc' : 2 * rest.val + (value.val / 2 ^ k) % 2 ≥ divisor.val := by
          rw [← hsh_val]; exact hc
        simp only [hc, ↓reduceIte, bind_ok]
        refine checked_rem_loop_spec value divisor hm0 k _ _ hsub (by omega) ?_
        rw [core.num.U64.wrapping_sub_val_eq, hsh_val, hsz, ← hstep]
        simp only [hc', ↓reduceIte]
        have heq : 2 * rest.val + (value.val / 2 ^ k) % 2 + (2 ^ 64 - divisor.val) =
            (2 * rest.val + (value.val / 2 ^ k) % 2 - divisor.val) + 2 ^ 64 := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hc' : ¬ 2 * rest.val + (value.val / 2 ^ k) % 2 ≥ divisor.val := by
          rw [← hsh_val]; exact hc
        simp only [hc, ↓reduceIte, bind_ok]
        refine checked_rem_loop_spec value divisor hm0 k _ _ hsub (by omega) ?_
        rw [hsh_val, ← hstep]
        simp only [hc', ↓reduceIte]

/-- `layout.checked_rem` is exactly `U64.checked_rem`: `none` for divisor zero, otherwise
`some (value % divisor)`. -/
theorem checked_rem_eq (v d : U64) : layout.checked_rem v d = ok (U64.checked_rem v d) := by
  unfold layout.checked_rem
  have h := U64.checked_rem_bv_spec v d
  by_cases hd : d = 0#u64
  · subst hd
    simp only [↓reduceIte]
    split at h
    · exact absurd rfl h.1
    · rename_i hz; rw [hz]
  · simp only [hd, ↓reduceIte]
    have hdv : d.val ≠ 0 := fun e => hd (UScalar.eq_of_val_eq (by simpa using e))
    have hm0 : 0 < d.val := Nat.pos_of_ne_zero hdv
    obtain ⟨r, hr, hrv⟩ := checked_rem_loop_spec v d hm0 64 0#u64 64#u32 rfl (le_refl _)
      (by
        have hv : v.val < 2 ^ 64 := by have := v.hBounds; simpa using this
        rw [Nat.div_eq_of_lt hv, Nat.zero_mod]; rfl)
    simp only [hr, bind_ok]
    split at h
    · rename_i z hz
      rw [hz]
      congr 2
      exact UScalar.eq_of_val_eq (hrv.trans h.2.1.symm)
    · exact absurd h hdv

end UpWireNativeCore
