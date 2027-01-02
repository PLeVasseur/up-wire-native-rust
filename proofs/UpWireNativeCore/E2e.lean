-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Common

/-!
# Extracted `up-core` and `up-wire-e2e` Profile 1 dependency proofs

Covers every extracted `up_core.*` (`LeaseEvidence::is_valid`, `UCode::{from_i32,is_ok}`,
`UStatusCode::raw_code`, `RefusalCode::from_code`) and `up_wire_e2e.*` (`Crc64Xz`,
`read_big_endian_field`, `DataId::new`, `Incarnation::get`, `RefusalKind::from_wire_code`,
`ResponseFields::decode`, `E2eProfile1::{classify_id,check_integrity_spans,verify_spans}`,
`VerifiedSpans::{data_id,stamp,reply_outcome,check_echo,span_count,span}`) function pulled
into `UpWireNative.Funs` by Aeneas.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E

namespace UpWireNativeCore

/-! ## `up_core` helpers -/

/-- `up_core::frame::LeaseEvidence::is_valid` checks power-of-two alignment,
`initialized_len ≤ extent`, and (when `payload_base ≠ 0`) alignment and non-wrapping `usize`
range `payload_base + extent ≤ Usize.max`. -/
theorem lease_evidence_is_valid_eq (ev : up_core.frame.LeaseEvidence) :
    up_core.frame.LeaseEvidence.impl.is_valid ev =
      ok (decide (0 < ev.payload_align.val ∧
        (ev.payload_align.val &&& (ev.payload_align.val - 1)) = 0 ∧
        ev.initialized_len.val ≤ ev.extent.val ∧
        (ev.payload_base.val = 0 ∨
          ((ev.payload_base.val &&& (ev.payload_align.val - 1)) = 0 ∧
           ev.payload_base.val + ev.extent.val ≤ Usize.max)))) := by
  unfold up_core.frame.LeaseEvidence.impl.is_valid
  have halign :
      (if ev.payload_align != 0#u32 then do
        let i ← lift (core.num.U32.wrapping_sub ev.payload_align 1#u32)
        let i1 ← lift (ev.payload_align &&& i)
        ok (i1 = 0#u32)
      else ok false) =
      ok (decide (0 < ev.payload_align.val) &&
        ((ev.payload_align.val &&& (ev.payload_align.val - 1)) == 0)) := by
    simpa [layout.is_power_of_two_u32] using is_power_of_two_u32_eq ev.payload_align
  rw [halign, bind_ok]
  by_cases ha : 0 < ev.payload_align.val ∧ (ev.payload_align.val &&& (ev.payload_align.val - 1)) = 0
  · have haB : (decide (0 < ev.payload_align.val) &&
        ((ev.payload_align.val &&& (ev.payload_align.val - 1)) == 0)) = true := by
      simp [ha.1, ha.2]
    rw [haB]
    by_cases hbase : ev.payload_base = 0#usize
    · have hbaseV : ev.payload_base.val = 0 := by rw [hbase]; rfl
      simp only [hbase, ↓reduceIte, bind_ok]
      by_cases hle : ev.initialized_len.val ≤ ev.extent.val
      · have hle' : ev.initialized_len ≤ ev.extent := hle
        simp [hle', hle, ha.1, ha.2]
      · have hle' : ¬ ev.initialized_len ≤ ev.extent := hle
        simp [hle', hle, ha.1, ha.2]
    · have hbaseV : ev.payload_base.val ≠ 0 := fun h =>
        hbase (UScalar.eq_of_val_eq (by simpa using h))
      simp only [hbase, ↓reduceIte, lift, bind_ok, hbaseV, false_or]
      have hmask : (core.num.Usize.wrapping_sub (UScalar.cast .Usize ev.payload_align) 1#usize).val =
          ev.payload_align.val - 1 := by
        rw [core.num.Usize.wrapping_sub_val_eq, cast_usize_u32]
        have hsz : UScalar.size UScalarTy.Usize = 2 ^ UScalarTy.Usize.numBits := by
          rw [UScalar.size_def]
        have hge : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
          simp only [UScalarTy.numBits]
          cases System.Platform.numBits_eq <;> simp [*]
        have hlt : ev.payload_align.val < 2 ^ 32 := by have := ev.payload_align.hBounds; simpa using this
        have h1 : (1#usize : Usize).val = 1 := rfl
        rw [hsz, h1, show ev.payload_align.val + (2 ^ UScalarTy.Usize.numBits - 1) =
            (ev.payload_align.val - 1) + 2 ^ UScalarTy.Usize.numBits by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hand : (ev.payload_base &&&
          core.num.Usize.wrapping_sub (UScalar.cast .Usize ev.payload_align) 1#usize).val =
          ev.payload_base.val &&& (ev.payload_align.val - 1) := by
        rw [UScalar.val_and, hmask]
      have hcheck : core.option.Option.is_some
          (Usize.checked_add ev.payload_base (UScalar.cast .Usize ev.extent)) =
          decide (ev.payload_base.val + ev.extent.val ≤ Usize.max) := by
        have hc := core.num.checked_add_UScalar_bv_spec ev.payload_base (UScalar.cast .Usize ev.extent)
        simp only [Usize.checked_add]
        split at hc
        · rename_i z hz
          rw [hz]
          have hzv : z.val = ev.payload_base.val + ev.extent.val := by
            rw [hc.2.1, cast_usize_u32]
          have hzb : z.val ≤ Usize.max := by
            have := z.hBounds
            simp only [Usize.max, Usize.numBits, UScalar.val] at this ⊢; omega
          simp [core.option.Option.is_some, show ev.payload_base.val + ev.extent.val ≤ Usize.max by omega]
        · rename_i hz
          rw [hz]
          have hgt : Usize.max < ev.payload_base.val + ev.extent.val := by
            rw [← cast_usize_u32 ev.extent, ← UScalar.max_USize_eq]; exact hc
          simp [core.option.Option.is_some, show ¬ ev.payload_base.val + ev.extent.val ≤ Usize.max by omega]
      by_cases h0 : (ev.payload_base &&&
          core.num.Usize.wrapping_sub (UScalar.cast .Usize ev.payload_align) 1#usize) = 0#usize
      · have h0v : ev.payload_base.val &&& (ev.payload_align.val - 1) = 0 := by
          rw [← hand, h0]; rfl
        simp only [h0, ↓reduceIte, hcheck, bind_ok]
        by_cases hle : ev.initialized_len.val ≤ ev.extent.val
        · have hle' : ev.initialized_len ≤ ev.extent := hle
          simp [hle', hle, ha.1, ha.2, h0v]
        · have hle' : ¬ ev.initialized_len ≤ ev.extent := hle
          simp [hle', hle, ha.1, ha.2, h0v]
      · have h0v : ev.payload_base.val &&& (ev.payload_align.val - 1) ≠ 0 := fun e =>
          h0 (UScalar.eq_of_val_eq (by rw [hand, e]; rfl))
        simp only [h0, ↓reduceIte, bind_ok]
        by_cases hle : ev.initialized_len.val ≤ ev.extent.val
        · have hle' : ev.initialized_len ≤ ev.extent := hle
          simp [hle', hle, ha.1, ha.2, h0v]
        · have hle' : ¬ ev.initialized_len ≤ ev.extent := hle
          simp [hle', hle, ha.1, ha.2, h0v]
  · have haB : (decide (0 < ev.payload_align.val) &&
        ((ev.payload_align.val &&& (ev.payload_align.val - 1)) == 0)) = false := by
      by_cases h1 : 0 < ev.payload_align.val <;> simp [h1] at ha ⊢; exact ha
    rw [haB]
    have hfa : ¬(0 < ev.payload_align.val ∧
        (ev.payload_align.val &&& (ev.payload_align.val - 1)) = 0 ∧
        ev.initialized_len.val ≤ ev.extent.val ∧
        (ev.payload_base.val = 0 ∨
          ((ev.payload_base.val &&& (ev.payload_align.val - 1)) = 0 ∧
           ev.payload_base.val + ev.extent.val ≤ Usize.max))) := by
      intro h; exact ha ⟨h.1, h.2.1⟩
    rw [decide_eq_false hfa]
    by_cases hbase : ev.payload_base = 0#usize
    · simp [hbase]
    · simp only [hbase, ↓reduceIte, lift, bind_ok]
      split <;> simp

/-- Abstract the pinned `up-core` code to `UPProtocol.UCode`. -/
def absUCode : up_core.status.UCode → UCode
  | .Ok => .ok
  | .Cancelled => .cancelled
  | .Unknown => .unknown
  | .InvalidArgument => .invalidArgument
  | .DeadlineExceeded => .deadlineExceeded
  | .NotFound => .notFound
  | .AlreadyExists => .alreadyExists
  | .PermissionDenied => .permissionDenied
  | .ResourceExhausted => .resourceExhausted
  | .FailedPrecondition => .failedPrecondition
  | .Aborted => .aborted
  | .OutOfRange => .outOfRange
  | .Unimplemented => .unimplemented
  | .Internal => .internal
  | .Unavailable => .unavailable
  | .DataLoss => .dataLoss
  | .Unauthenticated => .unauthenticated

theorem absUCode_le (c : up_core.status.UCode) : (absUCode c).toNat ≤ 16 := by cases c <;> decide

theorem ucode_toNat_eq_zero (c : up_core.status.UCode) : (absUCode c).toNat = 0 ↔ absUCode c = .ok := by
  cases c <;> decide

theorem ucode_from_i32_spec (x : I32) :
    up_core.status.UCode.impl.from_i32 x ⦃ r =>
      match r with
      | some c => x.val = ((absUCode c).toNat : Int)
      | none => ¬ (0 ≤ x.val ∧ x.val ≤ 16) ⦄ := by
  unfold up_core.status.UCode.impl.from_i32
  split <;> try (simp only [WP.spec_ok]; rfl)
  rename_i h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  simp only [WP.spec_ok]
  rintro ⟨hl, hu⟩
  have h : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨
      x.val = 7 ∨ x.val = 8 ∨ x.val = 9 ∨ x.val = 10 ∨ x.val = 11 ∨ x.val = 12 ∨ x.val = 13 ∨
      x.val = 14 ∨ x.val = 15 ∨ x.val = 16 := by omega
  rcases h with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · exact h0 ((IScalar.eq_equiv _ _).mpr e)
  · exact h1 ((IScalar.eq_equiv _ _).mpr e)
  · exact h2 ((IScalar.eq_equiv _ _).mpr e)
  · exact h3 ((IScalar.eq_equiv _ _).mpr e)
  · exact h4 ((IScalar.eq_equiv _ _).mpr e)
  · exact h5 ((IScalar.eq_equiv _ _).mpr e)
  · exact h6 ((IScalar.eq_equiv _ _).mpr e)
  · exact h7 ((IScalar.eq_equiv _ _).mpr e)
  · exact h8 ((IScalar.eq_equiv _ _).mpr e)
  · exact h9 ((IScalar.eq_equiv _ _).mpr e)
  · exact h10 ((IScalar.eq_equiv _ _).mpr e)
  · exact h11 ((IScalar.eq_equiv _ _).mpr e)
  · exact h12 ((IScalar.eq_equiv _ _).mpr e)
  · exact h13 ((IScalar.eq_equiv _ _).mpr e)
  · exact h14 ((IScalar.eq_equiv _ _).mpr e)
  · exact h15 ((IScalar.eq_equiv _ _).mpr e)
  · exact h16 ((IScalar.eq_equiv _ _).mpr e)

theorem ucode_is_ok_spec (c : up_core.status.UCode) :
    up_core.status.UCode.impl.is_ok c ⦃ b => b = decide (absUCode c = .ok) ⦄ := by
  cases c <;> simp [up_core.status.UCode.impl.is_ok, absUCode]

theorem refusal_code_from_code_spec (c : up_core.status.UCode) :
    up_core.status.RefusalCode.impl.from_code c ⦃ r =>
      match r with
      | some rc => rc.refused_code = c ∧ absUCode c ≠ .ok
      | none => absUCode c = .ok ⦄ := by
  unfold up_core.status.RefusalCode.impl.from_code
  step with ucode_is_ok_spec as ⟨b, hb⟩
  split <;> simp_all

/-! ## Big-endian byte helpers for extracted `up-wire-e2e` codecs -/

private def mk8 (b : Octet) : U8 := ⟨b⟩

@[simp] private theorem mk8_bv (b : Octet) : (mk8 b).bv = b := rfl

private theorem writeLE_length : ∀ (w n : Nat), (writeLE w n).length = w
  | 0, _ => rfl
  | w + 1, n => by simp [writeLE, writeLE_length w (n / 256)]

private theorem writeBE_length (w n : Nat) : (writeBE w n).length = w := by
  simp [writeBE, writeLE_length]

private theorem writeLE_getElem : ∀ (w n i : Nat) (hi : i < w),
    (writeLE w n)[i]'(by rw [writeLE_length]; exact hi) = BitVec.ofNat 8 (n / 256 ^ i)
  | 0, _, _, hi => by omega
  | w + 1, n, 0, _ => by simp [writeLE]
  | w + 1, n, i + 1, hi => by
    simp only [writeLE, List.getElem_cons_succ]
    rw [writeLE_getElem w (n / 256) i (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ']

private theorem writeBE_getElem (w n j : Nat) (hj : j < w) :
    (writeBE w n)[j]'(by rw [writeBE_length]; exact hj) = BitVec.ofNat 8 (n / 256 ^ (w - 1 - j)) := by
  have hl : (writeLE w n).length = w := writeLE_length w n
  simp only [writeBE, List.getElem_reverse]
  have hi : (writeLE w n).length - 1 - j = w - 1 - j := by omega
  simp only [hi]
  exact writeLE_getElem w n (w - 1 - j) (by omega)

private theorem array_getElem_of_toBEBytes {n : Usize} (a : Array U8 n) (w m j : Nat)
    (h : a.val = (writeBE w m).map (@UScalar.mk UScalarTy.U8)) (hj : j < n.val) (hw : w = n.val) :
    a.val[j]'(by simp [hj]) = mk8 (BitVec.ofNat 8 (m / 256 ^ (w - 1 - j))) := by
  have hlt : j < w := by omega
  have hget : a.val[j]'(by simp [hj]) =
      ((writeBE w m).map (@UScalar.mk UScalarTy.U8))[j]'(by simp [writeBE_length, hlt]) := by
    simp only [h]
  rw [hget, List.getElem_map, writeBE_getElem w m j hlt]
  rfl

private theorem toLEBytes_eq_writeLE (k : Nat) (b : BitVec (8 * k)) :
    b.toLEBytes = writeLE k b.toNat := by
  apply List.ext_getElem
  · rw [BitVec.toLEBytes_length, writeLE_length]; omega
  · intro i h1 h2
    have hik : i < k := by rw [writeLE_length] at h2; exact h2
    rw [writeLE_getElem k b.toNat i hik]
    apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 8
    · have htb := BitVec.toLEBytes_getElem_testBit b i j h1 ⟨hj, by omega⟩
      change (b.toLEBytes[i]'h1).testBit j = _
      rw [htb, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
      rw [show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]]
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    · have hfa := BitVec.toLEBytes_getElem_testBit_eq_false b i j h1 (.inl (by omega))
      change (b.toLEBytes[i]'h1).testBit j = _
      rw [hfa, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow]
      simp [show ¬ j < 8 by omega]

private theorem toBEBytes_eq_writeBE (k : Nat) (b : BitVec (8 * k)) :
    b.toBEBytes = writeBE k b.toNat := by
  simp only [BitVec.toBEBytes, writeBE, toLEBytes_eq_writeLE]

private theorem readBE_append (a b : Bytes) : readBE (a ++ b) = readBE a * 256 ^ b.length + readBE b := by
  induction b using List.reverseRecOn with
  | nil => simp [readBE, readLE]
  | append_singleton l x ih =>
    rw [← List.append_assoc, readBE_append_single, ih, readBE_append_single]
    simp [pow_succ]; ring

private theorem mul_pow_or_add (a b : Nat) : ∀ k, b < 2 ^ k → (a * 2 ^ k) ||| b = a * 2 ^ k + b
  | 0, hb => by
    have hb0 : b = 0 := by omega
    rw [hb0]; simp
  | k + 1, hb => by
    have ih := mul_pow_or_add a (b / 2) k (by rw [Nat.pow_succ] at hb; omega)
    have h1 : (a * 2 ^ (k + 1)) ||| b = 2 * ((a * 2 ^ k) ||| (b / 2)) + b % 2 := by
      apply Nat.eq_of_testBit_eq; intro j
      cases j with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero,
          Nat.pow_succ, ← Nat.mul_assoc]
        have h0 : a * 2 ^ k * 2 % 2 = 0 := by omega
        have h2 : (2 * (a * 2 ^ k ||| b / 2) + b % 2) % 2 = b % 2 := by omega
        simp [h0, h2]
      | succ m =>
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
          Nat.pow_succ, ← Nat.mul_assoc]
        have hdiv1 : a * 2 ^ k * 2 / 2 = a * 2 ^ k := by omega
        have hdiv2 : (2 * (a * 2 ^ k ||| b / 2) + b % 2) / 2 = a * 2 ^ k ||| b / 2 := by omega
        rw [hdiv1, hdiv2, Nat.testBit_or]
    rw [h1, ih, Nat.pow_succ, ← Nat.mul_assoc]; omega

private theorem fromLEBytes_toNat : ∀ (l : List (BitVec 8)), (BitVec.fromLEBytes l).toNat = readLE l
  | [] => by simp [BitVec.fromLEBytes, readLE]
  | b :: l => by
    have ih := fromLEBytes_toNat l
    have hlt : readLE l < 256 ^ l.length := readLE_lt l
    have hpow : 256 ^ l.length = 2 ^ (8 * l.length) := by
      rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
    have hlt2 : readLE l < 2 ^ (8 * l.length) := by omega
    have hltW : readLE l * 2 ^ 8 < 2 ^ (8 * (l.length + 1)) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hlt2 (by decide)
    have hb256 : b.toNat < 2 ^ (8 * (l.length + 1)) :=
      lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [BitVec.fromLEBytes, List.length_cons, readLE, BitVec.toNat_or,
      BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, ih]
    rw [Nat.mod_eq_of_lt hb256, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by decide) (by omega)))]
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hltW, Nat.or_comm, mul_pow_or_add _ _ 8 b.isLt]
    omega

private theorem fromBEBytes_toNat (l : List (BitVec 8)) : (BitVec.fromBEBytes l).toNat = readBE l := by
  simp only [BitVec.fromBEBytes, BitVec.toNat_cast, readBE, fromLEBytes_toNat]

private theorem from_be_bytes_u16_val (a : Array U8 2#usize) :
    (core.num.U16.from_be_bytes a).val = readBE (octA a) := by
  simp only [UScalar.val, core.num.U16.from_be_bytes, BitVec.toNat_cast, fromBEBytes_toNat]; rfl

private theorem from_be_bytes_u32_val (a : Array U8 4#usize) :
    (core.num.U32.from_be_bytes a).val = readBE (octA a) := by
  simp only [UScalar.val, core.num.U32.from_be_bytes, BitVec.toNat_cast, fromBEBytes_toNat]; rfl

private theorem from_be_bytes_u64_val (a : Array U8 8#usize) :
    (core.num.U64.from_be_bytes a).val = readBE (octA a) := by
  simp only [UScalar.val, core.num.U64.from_be_bytes, BitVec.toNat_cast, fromBEBytes_toNat]; rfl

private theorem from_be_bytes_i32_toNat (a : Array U8 4#usize) :
    (core.num.I32.from_be_bytes a).bv.toNat = readBE (octA a) := by
  simp only [core.num.I32.from_be_bytes, I32.bv, BitVec.toNat_cast, fromBEBytes_toNat]; rfl

private theorem readLE_writeLE : ∀ (w n : Nat), readLE (writeLE w n) = n % 256 ^ w
  | 0, n => by simp [writeLE, readLE, Nat.mod_one]
  | w + 1, n => by
    simp only [writeLE, readLE, readLE_writeLE w (n / 256), BitVec.toNat_ofNat]
    have hp : 256 ^ (w + 1) = 256 * 256 ^ w := by rw [Nat.pow_succ']
    have hdm : n = 256 * (n / 256) + n % 256 := (Nat.div_add_mod n 256).symm
    have hq : n / 256 = 256 ^ w * (n / 256 / 256 ^ w) + n / 256 % 256 ^ w :=
      (Nat.div_add_mod (n / 256) (256 ^ w)).symm
    have hlt : n % 256 + 256 * (n / 256 % 256 ^ w) < 256 * 256 ^ w := by
      have h1 : n % 256 < 256 := Nat.mod_lt n (by decide)
      have h2 : n / 256 % 256 ^ w < 256 ^ w := Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
      omega
    have h28 : (2 : Nat) ^ 8 = 256 := rfl
    rw [hp, h28]
    conv_rhs => rw [hdm, hq]
    have heq : 256 * (256 ^ w * (n / 256 / 256 ^ w) + n / 256 % 256 ^ w) + n % 256 =
        (n % 256 + 256 * (n / 256 % 256 ^ w)) + (256 * 256 ^ w) * (n / 256 / 256 ^ w) := by ring
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem readBE_writeBE (w n : Nat) : readBE (writeBE w n) = n % 256 ^ w := by
  simp [readBE, writeBE, readLE_writeLE]

private theorem writeBE_2 (n : Nat) : writeBE 2 n = [BitVec.ofNat 8 (n / 2^8), BitVec.ofNat 8 n] := by
  simp [writeBE, writeLE]
private theorem writeBE_4 (n : Nat) : writeBE 4 n =
    [BitVec.ofNat 8 (n / 2^24), BitVec.ofNat 8 (n / 2^16), BitVec.ofNat 8 (n / 2^8), BitVec.ofNat 8 n] := by
  simp [writeBE, writeLE, Nat.div_div_eq_div_mul]
private theorem writeBE_8 (n : Nat) : writeBE 8 n =
    [BitVec.ofNat 8 (n / 2^56), BitVec.ofNat 8 (n / 2^48), BitVec.ofNat 8 (n / 2^40),
     BitVec.ofNat 8 (n / 2^32), BitVec.ofNat 8 (n / 2^24), BitVec.ofNat 8 (n / 2^16),
     BitVec.ofNat 8 (n / 2^8), BitVec.ofNat 8 n] := by
  simp [writeBE, writeLE, Nat.div_div_eq_div_mul]

/-! ## `up_wire_e2e::checksum` -/

@[simp] theorem e2e_u64_all_ones_bv : up_wire_e2e.checksum.U64_ALL_ONES.bv = 0xffffffffffffffff#64 := by
  unfold up_wire_e2e.checksum.U64_ALL_ONES; decide

@[step]
theorem e2e_usize_to_u64_spec (x : Usize) : up_wire_e2e.checksum.usize_to_u64 x ⦃ r => r.val = x.val ⦄ := by
  unfold up_wire_e2e.checksum.usize_to_u64
  simp only [WP.spec_ok, cast_u64_usize]

@[step]
theorem e2e_u8_to_u64_spec (x : U8) : up_wire_e2e.checksum.u8_to_u64 x ⦃ r => r.val = x.val ⦄ := by
  unfold up_wire_e2e.checksum.u8_to_u64
  simp only [WP.spec_ok, from_be_bytes_u64_val, octA, Array.make, Array.from_val,
    List.map_cons, List.map_nil]
  simp [readBE, readLE]

@[step]
theorem e2e_u128_low_u8_spec (x : U128) : up_wire_e2e.checksum.u128_low_u8 x ⦃ r => r.val = x.val % 256 ⦄ := by
  unfold up_wire_e2e.checksum.u128_low_u8
  step as ⟨a, ha⟩
  rw [toBEBytes_eq_writeBE 16 x.bv] at ha
  step as ⟨b15, hb15⟩
  rw [hb15, array_getElem_of_toBEBytes a 16 x.val 15 ha (by decide) rfl]
  change (BitVec.ofNat 8 (x.val / 256 ^ (16 - 1 - 15))).toNat = x.val % 256
  simp

@[step]
theorem e2e_u128_low_u16_spec (x : U128) : up_wire_e2e.checksum.u128_low_u16 x ⦃ r => r.val = x.val % 2 ^ 16 ⦄ := by
  unfold up_wire_e2e.checksum.u128_low_u16
  step as ⟨a, ha⟩
  rw [toBEBytes_eq_writeBE 16 x.bv] at ha
  have hget := array_getElem_of_toBEBytes a 16 x.val
  step as ⟨b14, hb14⟩
  step as ⟨b15, hb15⟩
  rw [from_be_bytes_u16_val]
  simp only [octA, Array.make, Array.from_val, List.map_cons, List.map_nil,
    hb14, hb15, hget 14 ha (by decide) rfl, hget 15 ha (by decide) rfl, mk8_bv]
  have hlist : ([BitVec.ofNat 8 (x.val / 256 ^ (16 - 1 - 14)),
      BitVec.ofNat 8 (x.val / 256 ^ (16 - 1 - 15))] : Bytes) = writeBE 2 x.val := by
    simp [writeBE_2]
  rw [hlist, readBE_writeBE]; norm_num

@[step]
theorem e2e_u128_low_u32_spec (x : U128) : up_wire_e2e.checksum.u128_low_u32 x ⦃ r => r.val = x.val % 2 ^ 32 ⦄ := by
  unfold up_wire_e2e.checksum.u128_low_u32
  step as ⟨a, ha⟩
  rw [toBEBytes_eq_writeBE 16 x.bv] at ha
  have hget := array_getElem_of_toBEBytes a 16 x.val
  step as ⟨b12, hb12⟩
  step as ⟨b13, hb13⟩
  step as ⟨b14, hb14⟩
  step as ⟨b15, hb15⟩
  rw [from_be_bytes_u32_val]
  simp only [octA, Array.make, Array.from_val, List.map_cons, List.map_nil,
    hb12, hb13, hb14, hb15, hget 12 ha (by decide) rfl, hget 13 ha (by decide) rfl,
    hget 14 ha (by decide) rfl, hget 15 ha (by decide) rfl, mk8_bv]
  have hlist : ([BitVec.ofNat 8 (x.val / 256 ^ (16 - 1 - 12)),
      BitVec.ofNat 8 (x.val / 256 ^ (16 - 1 - 13)),
      BitVec.ofNat 8 (x.val / 256 ^ (16 - 1 - 14)),
      BitVec.ofNat 8 (x.val / 256 ^ (16 - 1 - 15))] : Bytes) = writeBE 4 x.val := by
    simp [writeBE_4]
  rw [hlist, readBE_writeBE]; norm_num

@[step]
theorem e2e_u128_low_u64_spec (x : U128) : up_wire_e2e.checksum.u128_low_u64 x ⦃ r => r.val = x.val % 2 ^ 64 ⦄ := by
  unfold up_wire_e2e.checksum.u128_low_u64
  step as ⟨a, ha⟩
  rw [toBEBytes_eq_writeBE 16 x.bv] at ha
  have hget := array_getElem_of_toBEBytes a 16 x.val
  step as ⟨b8, hb8⟩
  step as ⟨b9, hb9⟩
  step as ⟨b10, hb10⟩
  step as ⟨b11, hb11⟩
  step as ⟨b12, hb12⟩
  step as ⟨b13, hb13⟩
  step as ⟨b14, hb14⟩
  step as ⟨b15, hb15⟩
  rw [from_be_bytes_u64_val]
  simp only [octA, Array.make, Array.from_val, List.map_cons, List.map_nil,
    hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15,
    hget 8 ha (by decide) rfl, hget 9 ha (by decide) rfl,
    hget 10 ha (by decide) rfl, hget 11 ha (by decide) rfl,
    hget 12 ha (by decide) rfl, hget 13 ha (by decide) rfl,
    hget 14 ha (by decide) rfl, hget 15 ha (by decide) rfl, mk8_bv]
  have hlist : ([BitVec.ofNat 8 (x.val / 256 ^ (16 - 1 - 8)),
      BitVec.ofNat 8 (x.val / 256 ^ (16 - 1 - 9)),
      BitVec.ofNat 8 (x.val / 256 ^ (16 - 1 - 10)),
      BitVec.ofNat 8 (x.val / 256 ^ (16 - 1 - 11)),
      BitVec.ofNat 8 (x.val / 256 ^ (16 - 1 - 12)),
      BitVec.ofNat 8 (x.val / 256 ^ (16 - 1 - 13)),
      BitVec.ofNat 8 (x.val / 256 ^ (16 - 1 - 14)),
      BitVec.ofNat 8 (x.val / 256 ^ (16 - 1 - 15))] : Bytes) = writeBE 8 x.val := by
    simp [writeBE_8]
  rw [hlist, readBE_writeBE]; norm_num

theorem e2e_read_big_endian_field_loop_spec (width : Usize) (tail : Slice U8) :
    ∀ (k : Nat) (acc : U128) (idx : Usize), width.val - idx.val = k → idx.val ≤ width.val →
      acc.bv = BitVec.ofNat 128 (readBE ((oct tail).take idx.val)) →
      up_wire_e2e.checksum.read_big_endian_field_loop width tail acc idx
        ⦃ r => r.bv = BitVec.ofNat 128 (readBE ((oct tail).take width.val)) ⦄
  | 0, acc, idx, hk, hj, hacc => by
    rw [up_wire_e2e.checksum.read_big_endian_field_loop, loop.eq_1]
    have hjw : ¬ idx < width := by scalar_tac
    have : idx.val = width.val := by omega
    simp [up_wire_e2e.checksum.read_big_endian_field_loop.body, hjw, ← this, hacc]
  | k + 1, acc, idx, hk, hj, hacc => by
    rw [up_wire_e2e.checksum.read_big_endian_field_loop, loop.eq_1]
    have hjw : idx < width := by scalar_tac
    by_cases hin : idx.val < tail.length
    · have hlt : idx.val < tail.val.length := hin
      simp only [up_wire_e2e.checksum.read_big_endian_field_loop.body, hjw, ↓reduceIte,
        core.slice.Slice.get, core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt, bind_ok, lift]
      have hsucc := usize_succ idx width.val (by scalar_tac) (by scalar_tac)
      have ih := e2e_read_big_endian_field_loop_spec width tail k
        (core.num.U128.wrapping_add (core.num.U128.wrapping_mul acc 256#u128)
          (core.convert.num.FromU128U8.from tail.val[idx.val]))
        (core.num.Usize.saturating_add idx 1#usize) (by omega) (by omega) (by
          rw [hsucc, List.take_add_one, List.getElem?_eq_getElem (by simpa using hlt),
            Option.toList_some, readBE_append_single]
          simp only [core.num.U128.wrapping_add_bv_eq, core.num.U128.wrapping_mul_bv_eq, hacc,
            core.convert.num.FromU128U8.from_bv_eq]
          apply BitVec.eq_of_toNat_eq
          simp [oct, BitVec.toNat_mul, BitVec.toNat_add])
      simp only [up_wire_e2e.checksum.read_big_endian_field_loop,
        up_wire_e2e.checksum.read_big_endian_field_loop.body,
        core.slice.Slice.get, core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq, bind_ok, lift] at ih
      exact ih
    · have hlt : ¬ idx.val < tail.val.length := hin
      simp only [up_wire_e2e.checksum.read_big_endian_field_loop.body, hjw, ↓reduceIte,
        core.slice.Slice.get, core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq, List.getElem?_eq_none (by omega : tail.val.length ≤ idx.val),
        bind_ok, WP.spec_ok]
      rw [hacc, List.take_of_length_le (by simp [oct]; omega),
        List.take_of_length_le (by simp [oct]; omega)]

theorem e2e_read_big_endian_field_spec (frame : Slice U8) (offset width : Usize) :
    up_wire_e2e.checksum.read_big_endian_field frame offset width
      ⦃ r => r.bv = BitVec.ofNat 128 (E2E.field (oct frame) offset.val width.val) ⦄ := by
  unfold up_wire_e2e.checksum.read_big_endian_field
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  split
  · simp only [bind_ok]
    have hd : oct (frame.drop offset) = (oct frame).drop offset.val := by
      simp [oct, Slice.drop, List.map_drop]
    have := e2e_read_big_endian_field_loop_spec width (frame.drop offset) width.val 0#u128 0#usize
      (by simp) (by simp) (by simp [readBE, readLE])
    rw [hd] at this
    simpa [E2E.field] using this
  · simp only [bind_ok, WP.spec_ok]
    have : (oct frame).length ≤ offset.val := by simp [Slice.length] at *; omega
    simp [E2E.field, List.drop_of_length_le this, readBE, readLE]

@[step]
theorem e2e_read_big_endian_field_val_spec (f : Slice U8) (o w : Usize) (hw : w.val ≤ 16) :
    up_wire_e2e.checksum.read_big_endian_field f o w ⦃ r => r.val = E2E.field (oct f) o.val w.val ⦄ := by
  apply WP.spec_mono (e2e_read_big_endian_field_spec f o w)
  intro r hr
  have hlt : E2E.field (oct f) o.val w.val < 2 ^ 128 :=
    lt_of_lt_of_le (field_lt _ _ _) (by
      calc 256 ^ w.val ≤ 256 ^ 16 := Nat.pow_le_pow_right (by decide) hw
        _ = 2 ^ 128 := by norm_num)
  have := congrArg BitVec.toNat hr
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt hlt] at this
  exact this

@[step]
theorem e2e_crc_initial_spec :
    up_wire_e2e.checksum.Crc64Xz.impl.initial ⦃ c => c.register.bv = 0xffffffffffffffff#64 ⦄ := by
  simp [up_wire_e2e.checksum.Crc64Xz.impl.initial]

@[step]
theorem e2e_crc_step_bit_spec (x : U64) :
    up_wire_e2e.checksum.Crc64Xz.impl.step_bit x ⦃ y => y.bv = E2E.bitStep x.bv ⦄ := by
  unfold up_wire_e2e.checksum.Crc64Xz.impl.step_bit
  step as ⟨v, hv⟩
  have hv' : v.bv = x.bv >>> 1 := by
    apply BitVec.eq_of_toNat_eq
    simpa using hv
  have hbit : (x &&& 1#u64 = 1#u64) ↔ x.bv.getLsbD 0 = true := by
    rw [UScalar.eq_equiv, UScalar.val_and]
    exact shr_and_one_eq_one x.val 0
  simp only [bind_ok, lift, E2E.bitStep, hbit]
  split <;> simp [hv', up_wire_e2e.checksum.CRC64_XZ_POLYNOMIAL]

theorem e2e_crc_feed_loop_spec (k : Nat) (x n : U64) (hk : n.val = k) :
    up_wire_e2e.checksum.Crc64Xz.impl.feed_byte_loop x n ⦃ y => y.bv = E2E.steps k x.bv ⦄ := by
  induction k generalizing x n with
  | zero =>
    have hn : ¬ n > 0#u64 := by scalar_tac
    rw [up_wire_e2e.checksum.Crc64Xz.impl.feed_byte_loop, loop.eq_1]
    simp [up_wire_e2e.checksum.Crc64Xz.impl.feed_byte_loop.body, hn, E2E.steps]
  | succ k ih =>
    have hn : n > 0#u64 := by scalar_tac
    rw [up_wire_e2e.checksum.Crc64Xz.impl.feed_byte_loop, loop.eq_1]
    simp only [up_wire_e2e.checksum.Crc64Xz.impl.feed_byte_loop.body, hn, ↓reduceIte, lift, bind_ok]
    obtain ⟨a, ha, hav⟩ := ok_of_spec (e2e_crc_step_bit_spec x)
    simp only [ha, bind_ok, E2E.steps]
    have ht := ih a (core.num.U64.saturating_sub n 1#u64) (by
      have hs : (core.num.U64.saturating_sub n 1#u64).val = n.val - 1 := sat_sub_val n 1#u64
      omega)
    rw [show E2E.bitStep x.bv = a.bv from hav.symm]
    simpa only [up_wire_e2e.checksum.Crc64Xz.impl.feed_byte_loop,
      up_wire_e2e.checksum.Crc64Xz.impl.feed_byte_loop.body, lift, bind_ok] using ht

@[step]
theorem e2e_crc_feed_byte_spec (x : U64) (b : U8) :
    up_wire_e2e.checksum.Crc64Xz.impl.feed_byte x b ⦃ y => y.bv = E2E.feed x.bv b.bv ⦄ := by
  unfold up_wire_e2e.checksum.Crc64Xz.impl.feed_byte
  step as ⟨u, hu⟩
  simp only [lift, bind_ok]
  apply WP.spec_mono (e2e_crc_feed_loop_spec 8 _ _ rfl)
  intro y hy
  have hbv : u.bv = b.bv.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, UScalar.bv_toNat, UScalar.bv_toNat, hu,
      Nat.mod_eq_of_lt (lt_of_lt_of_le b.hBounds (by decide))]
  simpa [E2E.feed, hbv] using hy

theorem e2e_crc_update_loop_spec (bs : Slice U8) :
    ∀ (k : Nat) (i : Usize) (x : U64), bs.val.length - i.val = k →
      up_wire_e2e.checksum.Crc64Xz.impl.update_loop i bs x
        ⦃ y => y.bv = ((oct bs).drop i.val).foldl E2E.feed x.bv ⦄
  | 0, i, x, hk => by
    have hi : bs.val.length ≤ i.val := by omega
    rw [up_wire_e2e.checksum.Crc64Xz.impl.update_loop, loop.eq_1]
    simp [up_wire_e2e.checksum.Crc64Xz.impl.update_loop.body, core.slice.Slice.get,
      List.getElem?_eq_none hi,
      List.drop_eq_nil_of_le (show (oct bs).length ≤ i.val by simpa [oct] using hi)]
  | k + 1, i, x, hk => by
    have hi : i.val < bs.val.length := by omega
    rw [up_wire_e2e.checksum.Crc64Xz.impl.update_loop, loop.eq_1]
    simp only [up_wire_e2e.checksum.Crc64Xz.impl.update_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi, bind_ok]
    obtain ⟨a, ha, hav⟩ := ok_of_spec (e2e_crc_feed_byte_spec x bs.val[i.val])
    simp only [ha, lift, bind_ok]
    have hn := usize_succ i bs.val.length hi (slice_len_le_max bs)
    have recStep := e2e_crc_update_loop_spec bs k (core.num.Usize.saturating_add i 1#usize) a (by omega)
    rw [hn] at recStep
    rw [List.drop_eq_getElem_cons (show i.val < (oct bs).length by simpa [oct] using hi)]
    simp only [List.foldl_cons]
    simp only [up_wire_e2e.checksum.Crc64Xz.impl.update_loop,
      up_wire_e2e.checksum.Crc64Xz.impl.update_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, lift, bind_ok] at recStep
    apply WP.spec_mono recStep
    intro y hy
    rw [hy, hav]
    simp [oct]

@[step]
theorem e2e_crc_update_spec (c : up_wire_e2e.checksum.Crc64Xz) (bs : Slice U8) :
    up_wire_e2e.checksum.Crc64Xz.impl.update c bs
      ⦃ c' => c'.register.bv = (oct bs).foldl E2E.feed c.register.bv ⦄ := by
  unfold up_wire_e2e.checksum.Crc64Xz.impl.update
  step with e2e_crc_update_loop_spec bs bs.val.length 0#usize c.register (by simp) as ⟨r, hr⟩
  simpa using hr

@[step]
theorem e2e_crc_finalize_spec (c : up_wire_e2e.checksum.Crc64Xz) :
    up_wire_e2e.checksum.Crc64Xz.impl.finalize c
      ⦃ y => y.bv = c.register.bv ^^^ 0xffffffffffffffff#64 ⦄ := by
  simp [up_wire_e2e.checksum.Crc64Xz.impl.finalize]

/-! ## `up_wire_e2e::data_id`, `stamp`, `response` -/

@[step]
theorem e2e_data_id_new_spec (raw : U32) :
    up_wire_e2e.data_id.DataId.impl.new raw ⦃ d => d.raw = raw ⦄ := by
  simp [up_wire_e2e.data_id.DataId.impl.new]

@[step]
theorem e2e_incarnation_get_spec (inc : up_wire_e2e.stamp.Incarnation) :
    up_wire_e2e.stamp.Incarnation.impl.get inc ⦃ v => v = inc.raw ⦄ := by
  simp [up_wire_e2e.stamp.Incarnation.impl.get]

@[step]
theorem e2e_u16_to_i32_spec (x : U16) :
    up_wire_e2e.response.u16_to_i32 x ⦃ r => r.val = (x.val : Int) ⦄ := by
  unfold up_wire_e2e.response.u16_to_i32
  step as ⟨a, ha⟩
  rw [toBEBytes_eq_writeBE 2 x.bv] at ha
  have hget := array_getElem_of_toBEBytes a 2 x.val
  step as ⟨b0, hb0⟩
  step as ⟨b1, hb1⟩
  have hlist : ([0#u8.bv, 0#u8.bv, BitVec.ofNat 8 (x.val / 256 ^ (2 - 1 - 0)),
      BitVec.ofNat 8 (x.val / 256 ^ (2 - 1 - 1))] : Bytes) =
      [0#8, 0#8] ++ writeBE 2 x.val := by
    simp [writeBE_2]
  have hnat : (core.num.I32.from_be_bytes (Array.make 4#usize [0#u8, 0#u8, b0, b1])).bv.toNat = x.val := by
    rw [from_be_bytes_i32_toNat]
    simp only [octA, Array.make, Array.from_val, List.map_cons, List.map_nil,
      hb0, hb1, hget 0 ha (by decide) rfl, hget 1 ha (by decide) rfl, mk8_bv]
    rw [hlist, readBE_append, readBE_writeBE]
    have hzero : readBE [0#8, 0#8] = 0 := by decide
    have hlt : x.val < 256 ^ 2 := by have := x.hBounds; norm_num at this ⊢; exact this
    rw [hzero, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hlt]
  have hxlt : 2 * x.val < 2 ^ 32 := by have := x.hBounds; norm_num at this ⊢; omega
  change (core.num.I32.from_be_bytes (Array.make 4#usize [0#u8, 0#u8, b0, b1])).bv.toInt = (x.val : Int)
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [hnat]; exact hxlt), hnat]

def kindCode : up_wire_e2e.response.RefusalKind → Nat
  | .Stale => 1
  | .Duplicate => 2
  | .OutOfWindow => 3
  | .BelowFloor => 4
  | .Contended => 5
  | .Retired => 6
  | .Older => 7

theorem kindCode_range (k : up_wire_e2e.response.RefusalKind) : 1 ≤ kindCode k ∧ kindCode k ≤ 7 := by
  cases k <;> decide

theorem e2e_refusal_kind_from_wire_code_spec (x : U8) :
    up_wire_e2e.response.RefusalKind.impl.from_wire_code x ⦃ r =>
      match r with
      | some k => x.val = kindCode k
      | none => ¬ (1 ≤ x.val ∧ x.val ≤ 7) ⦄ := by
  unfold up_wire_e2e.response.RefusalKind.impl.from_wire_code
  split <;> try (simp only [WP.spec_ok]; rfl)
  rename_i h1 h2 h3 h4 h5 h6 h7
  simp only [WP.spec_ok]
  rintro ⟨hl, hu⟩
  have h : x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 := by omega
  rcases h with e | e | e | e | e | e | e
  · exact h1 ((UScalar.eq_equiv _ _).mpr e)
  · exact h2 ((UScalar.eq_equiv _ _).mpr e)
  · exact h3 ((UScalar.eq_equiv _ _).mpr e)
  · exact h4 ((UScalar.eq_equiv _ _).mpr e)
  · exact h5 ((UScalar.eq_equiv _ _).mpr e)
  · exact h6 ((UScalar.eq_equiv _ _).mpr e)
  · exact h7 ((UScalar.eq_equiv _ _).mpr e)

def outcomeRow : up_wire_e2e.response.ReplyOutcome → Nat × Nat × Nat
  | .Value => (0, 0, 0)
  | .Failed c => (1, (absUCode c.refused_code).toNat, 0)
  | .FinalRefusal k => (2, 10, kindCode k)
  | .AdvisoryRefusal k => (3, 10, kindCode k)

def outcomeShape : up_wire_e2e.response.ReplyOutcome → Native.Shape
  | .Value => .responseValue
  | .Failed _ => .failed
  | .FinalRefusal _ => .finalControl
  | .AdvisoryRefusal _ => .advisoryControl

def OutcomeWF : up_wire_e2e.response.ReplyOutcome → Prop
  | .Failed c => absUCode c.refused_code ≠ .ok
  | _ => True

def rowOf (f : up_wire_e2e.response.ResponseFields) : Nat × Nat × Nat :=
  (f.result.val, f.status.val, f.refusal.val)

private theorem e2e_check_eq (r s k : Nat) : E2E.checkResponseFields r s k =
    if 3 < r then .error (.fieldOutOfRange .result)
    else if r = 0 then
      (if s ≠ 0 then .error (.fieldOutOfRange .status)
       else if k ≠ 0 then .error (.fieldOutOfRange .refusalKind) else .ok ())
    else if r = 1 then
      (if ¬ (1 ≤ s ∧ s ≤ 16) then .error (.fieldOutOfRange .status)
       else if k ≠ 0 then .error (.fieldOutOfRange .refusalKind) else .ok ())
    else
      (if s ≠ 10 then .error (.fieldOutOfRange .status)
       else if ¬ (1 ≤ k ∧ k ≤ 7) then .error (.fieldOutOfRange .refusalKind) else .ok ()) := by
  unfold E2E.checkResponseFields
  match r with
  | 0 => simp
  | 1 => simp; split_ifs <;> first | rfl | (exfalso; omega)
  | 2 => simp; split_ifs <;> first | rfl | (exfalso; omega)
  | 3 => simp; split_ifs <;> first | rfl | (exfalso; omega)
  | n + 4 => simp

theorem e2e_tuple_eq_check (r s k : Nat) :
    E2E.responseTuple r s k = true ↔ E2E.checkResponseFields r s k = .ok () := by
  rw [e2e_check_eq]
  unfold E2E.responseTuple
  match r with
  | 0 => simp; split_ifs <;> simp_all
  | 1 => simp; split_ifs <;> simp_all
  | 2 => simp; split_ifs <;> simp_all
  | 3 => simp; split_ifs <;> simp_all
  | n + 4 => simp

@[step]
theorem e2e_response_fields_decode_spec (f : up_wire_e2e.response.ResponseFields) :
    up_wire_e2e.response.ResponseFields.impl.decode f ⦃ r =>
      match r with
      | .Ok o => E2E.checkResponseFields f.result.val f.status.val f.refusal.val = .ok () ∧
          outcomeRow o = rowOf f ∧ OutcomeWF o
      | .Err _ => E2E.checkResponseFields f.result.val f.status.val f.refusal.val ≠ .ok () ⦄ := by
  unfold up_wire_e2e.response.ResponseFields.impl.decode
  simp only [e2e_check_eq]
  have hrs : up_wire_e2e.response.REFUSED_STATUS.val = 10 := by
    simp [up_wire_e2e.response.REFUSED_STATUS]
  split
  · rename_i h
    have h' : 3 < f.result.val := by scalar_tac
    simp [h']
  rename_i h
  have h3 : ¬ 3 < f.result.val := by scalar_tac
  split
  · rename_i h0
    have h0' : f.result.val = 0 := by simp [h0]
    split
    · rename_i hs
      rw [bne_true_val] at hs
      have hs' : f.status.val ≠ 0 := by simpa using hs
      simp [hs']
    · rename_i hs
      rw [bne_true_val, not_not] at hs
      have hs' : f.status.val = 0 := by simpa using hs
      split
      · rename_i hk
        rw [bne_true_val] at hk
        have hk' : f.refusal.val ≠ 0 := by simpa using hk
        simp [hs', hk']
      · rename_i hk
        rw [bne_true_val, not_not] at hk
        have hk' : f.refusal.val = 0 := by simpa using hk
        simp [h0', hs', hk', outcomeRow, rowOf, OutcomeWF]
  rename_i h0
  have h0' : f.result.val ≠ 0 := fun e => h0 ((UScalar.eq_equiv _ _).mpr (by simpa using e))
  split
  · rename_i h1
    have h1' : f.result.val = 1 := by simp [h1]
    step as ⟨st, hst⟩
    step with ucode_from_i32_spec as ⟨o, ho⟩
    rcases o with _ | code
    · simp only [hst] at ho
      have hbad : ¬ (1 ≤ f.status.val ∧ f.status.val ≤ 16) := by omega
      simp [h1', hbad]
    · simp only [hst] at ho
      have ho' : f.status.val = (absUCode code).toNat := by exact_mod_cast ho
      have hle := absUCode_le code
      simp only
      step with refusal_code_from_code_spec as ⟨o1, ho1⟩
      rcases o1 with _ | rc
      · have hz : f.status.val = 0 := by rw [ho']; exact (ucode_toNat_eq_zero code).mpr ho1
        simp [h1', hz]
      · obtain ⟨hrc, hne⟩ := ho1
        have hnz := (ucode_toNat_eq_zero code).not.mpr hne
        simp only
        split
        · rename_i hk
          rw [bne_true_val] at hk
          have hk' : f.refusal.val ≠ 0 := by simpa using hk
          have h16 : 1 ≤ f.status.val ∧ f.status.val ≤ 16 := by omega
          simp [h16, hk']
        · rename_i hk
          rw [bne_true_val, not_not] at hk
          have hk' : f.refusal.val = 0 := by simpa using hk
          simp only [WP.spec_ok, outcomeRow, rowOf, OutcomeWF, hrc, h1', ho', hk']
          exact ⟨by simp; omega, by simpa using hne⟩
  rename_i h1
  have h1' : f.result.val ≠ 1 := fun e => h1 ((UScalar.eq_equiv _ _).mpr (by simpa using e))
  split
  · rename_i hs
    rw [bne_true_val, hrs] at hs
    simp [hs]
  · rename_i hs
    rw [bne_true_val, not_not, hrs] at hs
    step with e2e_refusal_kind_from_wire_code_spec as ⟨o, ho⟩
    rcases o with _ | k
    · simp only at ho
      simp [hs, ho]
    · simp only at ho
      have hk := kindCode_range k
      simp only
      split
      · rename_i h2
        have h2' : f.result.val = 2 := by simp [h2]
        simp [outcomeRow, rowOf, OutcomeWF, h2', hs, ho, hk]
      · rename_i h2
        have h2' : f.result.val ≠ 2 := fun e => h2 ((UScalar.eq_equiv _ _).mpr (by simpa using e))
        have h33 : f.result.val = 3 := by omega
        simp [outcomeRow, rowOf, OutcomeWF, h33, hs, ho, hk]

/-! ## `up_wire_e2e::profile1` -/

def absFrameKind : up_wire_e2e.profile1.FrameKind → E2E.Kind
  | .Topic => .topic
  | .Request => .request
  | .Response => .response

def absNumbers (expected : up_wire_e2e.data_id.DataId)
    (declared : Slice up_wire_e2e.data_id.DataId) : E2E.Numbers :=
  ⟨expected.raw.val, declared.val.map fun d => d.raw.val⟩

def absReplyExpectation (e : up_wire_e2e.response.ReplyExpectation) : E2E.Call :=
  ⟨e.client_id.raw.val, absStamp e.sent_stamp, e.outer_commstatus.raw.val⟩

/-- Whether `spans` are in ascending non-overlapping order within `bs` starting at `cursor`. -/
def spansValid (bs : Bytes) : Nat → List up_wire_e2e.profile1.CoveredSpan → Bool
  | _, [] => true
  | cursor, s :: rest =>
    decide (cursor ≤ s.offset.val ∧ s.offset.val + s.len.val ≤ bs.length) &&
      spansValid bs (s.offset.val + s.len.val) rest

/-- Concatenation of the covered span slices of `bs` in order (padding bytes outside spans excluded). -/
def coveredSpansBytes (bs : Bytes) (spans : List up_wire_e2e.profile1.CoveredSpan) : Bytes :=
  spans.flatMap fun s => (bs.drop s.offset.val).take s.len.val

@[step]
theorem e2e_frame_kind_header_size_spec (k : up_wire_e2e.profile1.FrameKind) :
    up_wire_e2e.profile1.FrameKind.impl.header_size k ⦃ r => r.val = E2E.headerSize (absFrameKind k) ⦄ := by
  cases k <;> simp [up_wire_e2e.profile1.FrameKind.impl.header_size, absFrameKind, E2E.headerSize]

@[step]
theorem e2e_frame_kind_crc_offset_spec (k : up_wire_e2e.profile1.FrameKind) :
    up_wire_e2e.profile1.FrameKind.impl.crc_offset k ⦃ r => r.val = E2E.headerSize (absFrameKind k) - 8 ⦄ := by
  cases k <;> simp [up_wire_e2e.profile1.FrameKind.impl.crc_offset, absFrameKind, E2E.headerSize]

@[step]
theorem e2e_read_crc_spec (k : up_wire_e2e.profile1.FrameKind) (f : Slice U8) :
    up_wire_e2e.profile1.read_crc k f ⦃ r => r.val = E2E.stored (absFrameKind k) (oct f) ⦄ := by
  unfold up_wire_e2e.profile1.read_crc
  step as ⟨o, ho⟩
  step as ⟨x, hx⟩
  step as ⟨r, hr⟩
  have hlt := field_lt (oct f) o.val 8
  have hmod : x.val % 2 ^ 64 = x.val :=
    Nat.mod_eq_of_lt (by rw [hx]; norm_num at hlt ⊢; exact hlt)
  rw [hr, hmod, hx, ho]; rfl

@[step]
theorem e2e_read_stamp_spec (f : Slice U8) :
    up_wire_e2e.profile1.read_stamp f ⦃ s => absStamp s = E2E.stamp (oct f) ⦄ := by
  unfold up_wire_e2e.profile1.read_stamp
  step as ⟨a, ha⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  have hlt := field_lt (oct f) 8 6
  have hcv : c.val = E2E.field (oct f) 8 6 := by
    rw [hc, ha]; exact Nat.mod_eq_of_lt (by norm_num at hlt ⊢; omega)
  simp [absStamp, E2E.stamp, hcv, hd]

@[step]
theorem e2e_read_data_id_spec (f : Slice U8) (o : Usize) :
    up_wire_e2e.profile1.read_data_id f o ⦃ d => d.raw.val = E2E.field (oct f) o.val 4 ⦄ := by
  unfold up_wire_e2e.profile1.read_data_id
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨d, hd⟩
  have hlt := field_lt (oct f) o.val 4
  rw [hd, hy, hx, Nat.mod_eq_of_lt (by norm_num at hlt ⊢; exact hlt)]

@[step]
theorem e2e_read_response_fields_spec (f : Slice U8) :
    up_wire_e2e.profile1.read_response_fields f ⦃ r =>
      rowOf r = (E2E.field (oct f) 29 1, E2E.field (oct f) 30 2, E2E.field (oct f) 32 1) ⦄ := by
  unfold up_wire_e2e.profile1.read_response_fields
  step as ⟨a, ha⟩
  step as ⟨a1, ha1⟩
  step as ⟨b, hb⟩
  step as ⟨b1, hb1⟩
  step as ⟨c, hc⟩
  step as ⟨c1, hc1⟩
  have h1 := field_lt (oct f) 29 1
  have h2 := field_lt (oct f) 30 2
  have h3 := field_lt (oct f) 32 1
  have e1 : a1.val = E2E.field (oct f) 29 1 := by
    rw [ha1, ha]; exact Nat.mod_eq_of_lt (by norm_num at h1 ⊢; exact h1)
  have e2 : b1.val = E2E.field (oct f) 30 2 := by
    rw [hb1, hb]; exact Nat.mod_eq_of_lt (by norm_num at h2 ⊢; exact h2)
  have e3 : c1.val = E2E.field (oct f) 32 1 := by
    rw [hc1, hc]; exact Nat.mod_eq_of_lt (by norm_num at h3 ⊢; exact h3)
  simp only [rowOf, e1, e2, e3]

private theorem result_is_ok_eq {α β : Type} (r : core.result.Result α β) :
    core.result.Result.is_ok r = ok (match r with | .Ok _ => true | .Err _ => false) := by
  cases r <;> rfl

@[step]
theorem e2e_check_method_fields_spec (kind : up_wire_e2e.profile1.FrameKind) (f : Slice U8) :
    up_wire_e2e.profile1.check_method_fields kind f ⦃ b => b = E2E.methodOK (absFrameKind kind) (oct f) ⦄ := by
  unfold up_wire_e2e.profile1.check_method_fields
  cases kind
  · simp [absFrameKind, E2E.methodOK]
  · simp only [absFrameKind, E2E.methodOK]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    split_ifs with h1
    · step as ⟨c, hc⟩
      split_ifs with h2
      · step as ⟨d, hd⟩
        simp_all [UScalar.eq_equiv]
      · simp_all [UScalar.eq_equiv]
    · simp_all [UScalar.eq_equiv]
  · simp only [absFrameKind, E2E.methodOK]
    step as ⟨a, ha⟩
    split_ifs with h1
    · step as ⟨c, hc⟩
      split_ifs with h2
      · have h1' : E2E.field (oct f) 28 1 = 3 := by rw [UScalar.eq_equiv] at h1; simpa [ha] using h1
        have h2' : E2E.field (oct f) 33 7 = 0 := by rw [UScalar.eq_equiv] at h2; simpa [hc] using h2
        step as ⟨rf, hrf⟩
        simp only [rowOf, Prod.mk.injEq] at hrf
        obtain ⟨e1, e2, e3⟩ := hrf
        step as ⟨r, hr⟩
        rw [e1, e2, e3] at hr
        rw [result_is_ok_eq]
        rcases r with o | e
        · have := (e2e_tuple_eq_check _ _ _).mpr hr.1
          simp [h1', h2', this]
        · have : E2E.responseTuple (E2E.field (oct f) 29 1) (E2E.field (oct f) 30 2)
              (E2E.field (oct f) 32 1) = false := by
            rw [Bool.eq_false_iff, ne_eq, e2e_tuple_eq_check]; exact hr
          simp [this]
      · simp_all [UScalar.eq_equiv]
    · simp_all [UScalar.eq_equiv]

@[step]
theorem e2e_span_slice_spec (payload : Slice U8) (span : up_wire_e2e.profile1.CoveredSpan) :
    up_wire_e2e.profile1.span_slice payload span ⦃ r =>
      match r with
      | some s =>
          span.offset.val + span.len.val ≤ (oct payload).length ∧
          oct s = ((oct payload).drop span.offset.val).take span.len.val
      | none => ¬ (span.offset.val + span.len.val ≤ (oct payload).length) ⦄ := by
  unfold up_wire_e2e.profile1.span_slice
  simp only [core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get, oct_len]
  split
  · rename_i h1
    simp only [bind_ok]
    have hdrop_len : (payload.drop span.offset).length = payload.val.length - span.offset.val := by
      simp [Slice.drop, Slice.length]
    split
    · rename_i h2
      simp only [WP.spec_ok]
      have hle : span.offset.val + span.len.val ≤ payload.val.length := by
        simp [Slice.length] at h1
        rw [hdrop_len] at h2
        omega
      refine ⟨hle, ?_⟩
      rw [oct_take _ _ (by rw [← Slice.length, hdrop_len]; omega), oct_drop]
    · rename_i h2
      simp only [WP.spec_ok]
      simp [Slice.length] at h1
      rw [hdrop_len] at h2
      omega
  · rename_i h1
    simp only [bind_ok, WP.spec_ok]
    simp [Slice.length] at h1
    omega

private theorem e2e_fold_covered_spans_unfold (payload : Slice U8)
    (spans : Slice up_wire_e2e.profile1.CoveredSpan)
    (idx : Usize) (crc : up_wire_e2e.checksum.Crc64Xz) (cursor : Usize) :
    up_wire_e2e.profile1.fold_covered_spans_loop idx payload spans crc cursor = (do
      let cf ← up_wire_e2e.profile1.fold_covered_spans_loop.body payload spans idx crc cursor
      match cf with
      | ControlFlow.cont (i', c', cur') =>
          up_wire_e2e.profile1.fold_covered_spans_loop i' payload spans c' cur'
      | ControlFlow.done r => ok r) := by
  rw [up_wire_e2e.profile1.fold_covered_spans_loop, loop.eq_1]
  congr 1
  funext z
  rcases z with ⟨i', c', cur'⟩ | r <;> rfl

theorem e2e_fold_covered_spans_loop_spec (payload : Slice U8)
    (spans : Slice up_wire_e2e.profile1.CoveredSpan) :
    ∀ (k : Nat) (idx : Usize) (crc : up_wire_e2e.checksum.Crc64Xz) (cursor : Usize),
      spans.val.length - idx.val = k →
      up_wire_e2e.profile1.fold_covered_spans_loop idx payload spans crc cursor ⦃ r =>
        match r with
        | some out =>
            spansValid (oct payload) cursor.val (spans.val.drop idx.val) = true ∧
            out.bv = (coveredSpansBytes (oct payload) (spans.val.drop idx.val)).foldl
              E2E.feed crc.register.bv ^^^ 0xffffffffffffffff#64
        | none => spansValid (oct payload) cursor.val (spans.val.drop idx.val) = false ⦄
  | 0, idx, crc, cursor, hk => by
    have hi : spans.val.length ≤ idx.val := by omega
    rw [e2e_fold_covered_spans_unfold]
    simp only [up_wire_e2e.profile1.fold_covered_spans_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_none hi, bind_ok]
    step with e2e_crc_finalize_spec crc as ⟨out, hout⟩
    rw [List.drop_eq_nil_of_le hi]
    simp [spansValid, coveredSpansBytes, hout]
  | k + 1, idx, crc, cursor, hk => by
    have hi : idx.val < spans.val.length := by omega
    rw [e2e_fold_covered_spans_unfold]
    simp only [up_wire_e2e.profile1.fold_covered_spans_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi, bind_ok]
    have hdrop : spans.val.drop idx.val = spans.val[idx.val] :: spans.val.drop (idx.val + 1) :=
      List.drop_eq_getElem_cons hi
    split
    · rename_i hlt
      have hnot : ¬ cursor.val ≤ (spans.val[idx.val]'hi).offset.val := by scalar_tac
      simp only [bind_ok, WP.spec_ok, hdrop, spansValid, hnot, false_and, decide_false, Bool.false_and]
    · rename_i hge
      have hcur : cursor.val ≤ (spans.val[idx.val]'hi).offset.val := by scalar_tac
      step with e2e_span_slice_spec payload (spans.val[idx.val]'hi) as ⟨o, ho⟩
      rcases o with _ | bytes
      · simp only at ho
        simp only [bind_ok, WP.spec_ok, hdrop, spansValid, ho, and_false, decide_false, Bool.false_and]
      · obtain ⟨hbound, hbytes⟩ := ho
        step with e2e_crc_update_spec crc bytes as ⟨crc1, hcrc1⟩
        simp only [lift, bind_ok]
        have hcur_next : (core.num.Usize.saturating_add (spans.val[idx.val]'hi).offset
            (spans.val[idx.val]'hi).len).val =
            (spans.val[idx.val]'hi).offset.val + (spans.val[idx.val]'hi).len.val := by
          change (UScalar.saturating_add _ _).val = _
          rw [sat_add_val_of_le]
          have hpl := slice_len_le_max payload
          rw [oct_len] at hbound
          rw [UScalar.max_USize_eq]; omega
        have hidx_next := usize_succ idx spans.val.length hi (slice_len_le_max spans)
        have ih := e2e_fold_covered_spans_loop_spec payload spans k
          (core.num.Usize.saturating_add idx 1#usize) crc1
          (core.num.Usize.saturating_add (spans.val[idx.val]'hi).offset (spans.val[idx.val]'hi).len)
          (by omega)
        rw [hidx_next, hcur_next] at ih
        apply WP.spec_mono ih
        intro r hr
        rw [hdrop]
        rcases r with _ | out
        · simp only [spansValid, hcur, hbound, and_self, decide_true, Bool.true_and]
          exact hr
        · obtain ⟨hval, hbv⟩ := hr
          refine ⟨?_, ?_⟩
          · simp only [spansValid, hcur, hbound, and_self, decide_true, Bool.true_and]
            exact hval
          · simp only [coveredSpansBytes, List.flatMap_cons, List.foldl_append]
            rw [hbv, hcrc1, hbytes]
            rfl

@[step]
theorem e2e_fold_covered_spans_spec (front payload : Slice U8)
    (spans : Slice up_wire_e2e.profile1.CoveredSpan) :
    up_wire_e2e.profile1.fold_covered_spans front payload spans ⦃ r =>
      match r with
      | some out =>
          spansValid (oct payload) 0 spans.val = true ∧
          out.bv = E2E.crc (oct front ++ coveredSpansBytes (oct payload) spans.val)
      | none => spansValid (oct payload) 0 spans.val = false ⦄ := by
  unfold up_wire_e2e.profile1.fold_covered_spans
  step with e2e_crc_initial_spec as ⟨c0, hc0⟩
  step with e2e_crc_update_spec c0 front as ⟨c1, hc1⟩
  have hloop := e2e_fold_covered_spans_loop_spec payload spans spans.val.length 0#usize c1 0#usize (by simp)
  apply WP.spec_mono hloop
  intro r hr
  rcases r with _ | out
  · simpa using hr
  · obtain ⟨hval, hbv⟩ := hr
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero] at hval hbv
    refine ⟨hval, ?_⟩
    simp only [E2E.crc, List.foldl_append]
    rw [hbv, hc1, hc0]
    rfl

theorem e2e_contains_data_id_loop_spec (declared : Slice up_wire_e2e.data_id.DataId)
    (target : up_wire_e2e.data_id.DataId) :
    ∀ (k : Nat) (i : Usize), declared.val.length - i.val = k →
      up_wire_e2e.profile1.contains_data_id_loop i declared target
        ⦃ b => b = decide (target.raw.val ∈ (declared.val.drop i.val).map fun d => d.raw.val) ⦄
  | 0, i, hk => by
    have hi : declared.val.length ≤ i.val := by omega
    rw [up_wire_e2e.profile1.contains_data_id_loop, loop.eq_1]
    simp [up_wire_e2e.profile1.contains_data_id_loop.body, core.slice.Slice.get,
      List.getElem?_eq_none hi, List.drop_eq_nil_of_le hi]
  | k + 1, i, hk => by
    have hi : i.val < declared.val.length := by omega
    rw [up_wire_e2e.profile1.contains_data_id_loop, loop.eq_1]
    simp only [up_wire_e2e.profile1.contains_data_id_loop.body, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi, bind_ok]
    split
    · rename_i h
      have hval : (declared.val[i.val]).raw.val = target.raw.val := congrArg UScalar.val h
      simp only [bind_ok, WP.spec_ok]
      rw [List.drop_eq_getElem_cons hi, List.map_cons, hval]
      simp
    · rename_i h
      have hn := usize_succ i declared.val.length hi (slice_len_le_max declared)
      have recStep := e2e_contains_data_id_loop_spec declared target k
        (core.num.Usize.saturating_add i 1#usize) (by omega)
      rw [hn] at recStep
      simp only [up_wire_e2e.profile1.contains_data_id_loop,
        up_wire_e2e.profile1.contains_data_id_loop.body, core.slice.Slice.get,
        core.slice.index.Usize.get, Slice.getElem?_Usize_eq, lift, bind_ok] at recStep
      simp only [lift, bind_ok]
      apply WP.spec_mono recStep
      intro y hy
      have hne : (declared.val[i.val]).raw.val ≠ target.raw.val :=
        fun e => h ((UScalar.eq_equiv _ _).mpr e)
      rw [hy]; simp only [decide_eq_decide]
      have e : List.drop i.val (List.map (fun d : up_wire_e2e.data_id.DataId => d.raw.val) declared.val) =
          (declared.val[i.val]).raw.val ::
            List.drop (i.val + 1) (List.map (fun d : up_wire_e2e.data_id.DataId => d.raw.val) declared.val) := by
        rw [List.drop_eq_getElem_cons (by simpa using hi)]; simp
      rw [List.map_drop, List.map_drop, e]
      simp [Ne.symm hne]

@[step]
theorem e2e_contains_data_id_spec (declared : Slice up_wire_e2e.data_id.DataId)
    (target : up_wire_e2e.data_id.DataId) :
    up_wire_e2e.profile1.contains_data_id declared target
      ⦃ b => b = decide (target.raw.val ∈ declared.val.map fun d => d.raw.val) ⦄ := by
  simpa using e2e_contains_data_id_loop_spec declared target _ 0#usize rfl

@[step]
theorem e2e_classify_id_spec (expected : up_wire_e2e.data_id.DataId)
    (declared : Slice up_wire_e2e.data_id.DataId) (wire_id : up_wire_e2e.data_id.DataId) :
    up_wire_e2e.profile1.E2eProfile1.impl.classify_id expected declared wire_id ⦃ r =>
      match r with
      | .Ok () => E2E.classifyID (absNumbers expected declared) wire_id.raw.val = none
      | .Err e => ∃ f, absFault? e = some f ∧
          E2E.classifyID (absNumbers expected declared) wire_id.raw.val = some f ⦄ := by
  unfold up_wire_e2e.profile1.E2eProfile1.impl.classify_id
  step with e2e_contains_data_id_spec as ⟨b, hb⟩
  split
  · rename_i h
    rw [hb] at h
    have hm : wire_id.raw.val ∈ declared.val.map (fun d => d.raw.val) := of_decide_eq_true h
    split
    · rename_i h2
      rw [bne_true_val] at h2
      simp only [WP.spec_ok]
      exact ⟨.identityMismatch, rfl, by simp [E2E.classifyID, absNumbers, hm, h2]⟩
    · rename_i h2
      rw [bne_true_val, not_not] at h2
      obtain ⟨x, hx, hxv⟩ := List.mem_map.mp hm
      simp [E2E.classifyID, absNumbers, h2]
      exact ⟨x, hx, hxv.trans h2⟩
  · rename_i h
    rw [hb] at h
    have hm : wire_id.raw.val ∉ declared.val.map (fun d => d.raw.val) :=
      of_decide_eq_false (by simpa using h)
    simp only [WP.spec_ok]
    exact ⟨.undeclaredID, rfl, by simp [E2E.classifyID, absNumbers, hm]⟩

theorem e2e_check_integrity_spans_spec (k : up_wire_e2e.profile1.FrameKind) (f : Slice U8)
    (spans : Slice up_wire_e2e.profile1.CoveredSpan) :
    up_wire_e2e.profile1.E2eProfile1.impl.check_integrity_spans k f spans ⦃ r =>
      let payload := (oct f).drop (E2E.headerSize (absFrameKind k))
      let covered := coveredSpansBytes payload spans.val
      match r with
      | .Ok () =>
          spansValid payload 0 spans.val = true ∧
          E2E.integrity (absFrameKind k) (oct f) covered true = true
      | .Err e =>
          (spansValid payload 0 spans.val = false ∨
            E2E.integrity (absFrameKind k) (oct f) covered true = false) ∧
          absFault? e = some .corrupt ⦄ := by
  unfold up_wire_e2e.profile1.E2eProfile1.impl.check_integrity_spans
  simp only
  have hlen : (oct f).length = f.val.length := by simp [oct]
  step as ⟨h, hh⟩
  split
  · rename_i h1
    have : ¬ E2E.headerSize (absFrameKind k) ≤ f.val.length := by simp at h1; scalar_tac
    simp [E2E.integrity, hlen, this, absFault?]
  · rename_i h1
    have hle : E2E.headerSize (absFrameKind k) ≤ f.val.length := by simp at h1; scalar_tac
    step as ⟨a, ha⟩
    step as ⟨a64, ha64⟩
    step as ⟨l64, hl64⟩
    have ha64' : a64.val = E2E.field (oct f) 4 4 := by
      have hlt := field_lt (oct f) 4 4
      rw [ha64, ha, Nat.mod_eq_of_lt (by norm_num at hlt ⊢; omega)]
    have hl64' : l64.val = f.val.length := by simpa using hl64
    split
    · rename_i h2
      rw [bne_true_val] at h2
      have : E2E.field (oct f) 4 4 ≠ f.val.length := by rw [← ha64', ← hl64']; exact h2
      simp [E2E.integrity, hlen, this, absFault?]
    · rename_i h2
      rw [bne_true_val, not_not] at h2
      have h2' : E2E.field (oct f) 4 4 = f.val.length := by rw [← ha64', ← hl64']; exact h2
      step with e2e_check_method_fields_spec as ⟨b, hb⟩
      split
      · rename_i h3
        step as ⟨o, ho⟩
        simp only [core.slice.Slice.get,
          core.slice.index.SliceIndexRangeToUsizeSlice.get,
          core.slice.index.SliceIndexRangeFromUsizeSlice.get]
        have hof : o.val ≤ f.length := by simp; omega
        have hhf : h.val ≤ f.length := by simp; omega
        simp only [hof, hhf, ↓reduceIte, bind_ok]
        step with e2e_fold_covered_spans_spec as ⟨o2, ho2⟩
        rw [oct_take f o.val hof, oct_drop f h, ho, hh] at ho2
        rcases o2 with _ | computed
        · simp only [WP.spec_ok]
          exact ⟨Or.inl ho2, rfl⟩
        · obtain ⟨hval, hbv⟩ := ho2
          step with e2e_read_crc_spec as ⟨t, ht⟩
          have hcrc : computed.val =
              (E2E.crc (List.take (E2E.headerSize (absFrameKind k) - 8) (oct f) ++
                coveredSpansBytes ((oct f).drop (E2E.headerSize (absFrameKind k))) spans.val)).toNat := by
            change computed.bv.toNat = _
            rw [hbv]
          have hint : E2E.integrity (absFrameKind k) (oct f)
              (coveredSpansBytes ((oct f).drop (E2E.headerSize (absFrameKind k))) spans.val) true =
              decide (computed.val = t.val) := by
            simp only [E2E.integrity, hlen, hle, h2', ← hb, h3, hcrc, ht]; simp
          split
          · rename_i h4
            have h4' : computed.val = t.val := congrArg UScalar.val h4
            simp only [WP.spec_ok, hint, h4', decide_true]
            exact ⟨hval, trivial⟩
          · rename_i h4
            have hne : computed.val ≠ t.val := fun e => h4 ((UScalar.eq_equiv _ _).mpr e)
            simp [hint, hne, absFault?]
      · rename_i h3
        simp [E2E.integrity, ← hb, h3, absFault?]

@[step]
theorem e2e_verify_spans_spec (k : up_wire_e2e.profile1.FrameKind)
    (expected : up_wire_e2e.data_id.DataId)
    (declared : Slice up_wire_e2e.data_id.DataId) (f : Slice U8)
    (spans : Slice up_wire_e2e.profile1.CoveredSpan) :
    up_wire_e2e.profile1.E2eProfile1.impl.verify_spans k expected declared f spans ⦃ r =>
      let payload := (oct f).drop (E2E.headerSize (absFrameKind k))
      let covered := coveredSpansBytes payload spans.val
      match r with
      | .Ok v =>
          spansValid payload 0 spans.val = true ∧
          E2E.integrity (absFrameKind k) (oct f) covered true = true ∧
          E2E.classifyID (absNumbers expected declared) (E2E.field (oct f) 0 4) = none ∧
          v.frame_octets = f ∧ v.covered_spans = spans ∧ v.header_kind = k
      | .Err e =>
          ∃ fault, absFault? e = some fault ∧
            (if spansValid payload 0 spans.val && E2E.integrity (absFrameKind k) (oct f) covered true
             then E2E.classifyID (absNumbers expected declared) (E2E.field (oct f) 0 4)
             else some .corrupt) = some fault ⦄ := by
  unfold up_wire_e2e.profile1.E2eProfile1.impl.verify_spans
  step with e2e_check_integrity_spans_spec k f spans as ⟨r0, hr0⟩
  rcases r0 with _ | err
  · obtain ⟨hval, hint⟩ := hr0
    step as ⟨wid, hwid⟩
    step with e2e_classify_id_spec as ⟨r1, hr1⟩
    rw [hwid] at hr1
    rcases r1 with _ | err
    · simp only [WP.spec_ok]
      exact ⟨hval, hint, hr1, trivial, trivial, trivial⟩
    · obtain ⟨fault, hfault, hcls⟩ := hr1
      simp only [WP.spec_ok]
      exact ⟨fault, hfault, by simp [hval, hint, hcls]⟩
  · obtain ⟨hbad, hcorrupt⟩ := hr0
    simp only [WP.spec_ok]
    refine ⟨.corrupt, hcorrupt, ?_⟩
    rcases hbad with h1 | h2
    · simp [h1]
    · simp [h2]

theorem e2e_verified_spans_data_id_spec (v : up_wire_e2e.profile1.VerifiedSpans) :
    up_wire_e2e.profile1.VerifiedSpans.impl.data_id v ⦃ d =>
      d.raw.val = E2E.field (oct v.frame_octets) 0 4 ⦄ :=
  e2e_read_data_id_spec v.frame_octets 0#usize

theorem e2e_verified_spans_stamp_spec (v : up_wire_e2e.profile1.VerifiedSpans) :
    up_wire_e2e.profile1.VerifiedSpans.impl.stamp v ⦃ s =>
      absStamp s = E2E.stamp (oct v.frame_octets) ⦄ :=
  e2e_read_stamp_spec v.frame_octets

theorem e2e_verified_spans_span_count_spec (v : up_wire_e2e.profile1.VerifiedSpans) :
    up_wire_e2e.profile1.VerifiedSpans.impl.span_count v ⦃ n => n.val = v.covered_spans.val.length ⦄ := by
  simp [up_wire_e2e.profile1.VerifiedSpans.impl.span_count]

theorem e2e_verified_spans_reply_outcome_spec (v : up_wire_e2e.profile1.VerifiedSpans) :
    up_wire_e2e.profile1.VerifiedSpans.impl.reply_outcome v ⦃ r =>
      match r with
      | some o => v.header_kind = .Response ∧ OutcomeWF o ∧
          outcomeRow o = (E2E.field (oct v.frame_octets) 29 1, E2E.field (oct v.frame_octets) 30 2,
            E2E.field (oct v.frame_octets) 32 1)
      | none => absFrameKind v.header_kind = .response →
          E2E.responseTuple (E2E.field (oct v.frame_octets) 29 1)
            (E2E.field (oct v.frame_octets) 30 2) (E2E.field (oct v.frame_octets) 32 1) = false ⦄ := by
  unfold up_wire_e2e.profile1.VerifiedSpans.impl.reply_outcome
  cases hk : v.header_kind
  · simp [absFrameKind]
  · simp [absFrameKind]
  · simp only
    step as ⟨f, hf⟩
    step as ⟨r, hr⟩
    simp only [rowOf, Prod.mk.injEq] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    rcases r with o | e
    · obtain ⟨_, hrow, hwf⟩ := hr
      simp only [WP.spec_ok]
      exact ⟨hwf, by rw [hrow]; simp only [rowOf, h1, h2, h3]⟩
    · rw [h1, h2, h3] at hr
      simp only [WP.spec_ok]
      intro _
      rw [Bool.eq_false_iff, ne_eq, e2e_tuple_eq_check]
      exact hr

def EchoCause (call : E2E.Call) (k : up_wire_e2e.profile1.FrameKind) (f : Bytes) :
    up_wire_e2e.response.EchoError → Prop
  | .NotAResponse => k ≠ .Response
  | .ClientMismatch => E2E.field f 24 4 ≠ call.clientID
  | .StampMismatch => E2E.field f 24 4 = call.clientID ∧ E2E.stamp f ≠ call.sent
  | .StatusMismatch => E2E.field f 24 4 = call.clientID ∧ E2E.stamp f = call.sent ∧
      (E2E.field f 30 2 : Int) ≠ call.commstatus

theorem e2e_verified_spans_check_echo_spec (v : up_wire_e2e.profile1.VerifiedSpans)
    (e : up_wire_e2e.response.ReplyExpectation) :
    up_wire_e2e.profile1.VerifiedSpans.impl.check_echo v e ⦃ r =>
      match r with
      | .Ok () => v.header_kind = .Response ∧
          E2E.echoes (absReplyExpectation e) (oct v.frame_octets) = true
      | .Err c => ¬ (v.header_kind = .Response ∧
          E2E.echoes (absReplyExpectation e) (oct v.frame_octets) = true) ∧
          EchoCause (absReplyExpectation e) v.header_kind (oct v.frame_octets) c ⦄ := by
  unfold up_wire_e2e.profile1.VerifiedSpans.impl.check_echo
  cases hk : v.header_kind
  · simp [EchoCause]
  · simp [EchoCause]
  · simp only
    step as ⟨d, hd⟩
    split
    · rename_i h
      rw [bne_true_val, hd] at h
      have h' : E2E.field (oct v.frame_octets) 24 4 ≠ e.client_id.raw.val := h
      simp [EchoCause, E2E.echoes, absReplyExpectation, h']
    · rename_i h
      rw [bne_true_val, not_not, hd] at h
      have h' : E2E.field (oct v.frame_octets) 24 4 = e.client_id.raw.val := h
      step as ⟨s, hs⟩
      have hst : E2E.stamp (oct v.frame_octets) = absStamp e.sent_stamp ↔
          s.counter.raw.val = e.sent_stamp.counter.raw.val ∧
            s.incarnation.raw.val = e.sent_stamp.incarnation.raw.val := by
        rw [← hs]; simp [absStamp]
      split
      · rename_i hc
        rw [bne_true_val] at hc
        have : E2E.stamp (oct v.frame_octets) ≠ absStamp e.sent_stamp := fun x => hc (hst.mp x).1
        simp [EchoCause, E2E.echoes, absReplyExpectation, h', this]
      · rename_i hc
        rw [bne_true_val, not_not] at hc
        split
        · rename_i hi
          rw [bne_true_val] at hi
          have : E2E.stamp (oct v.frame_octets) ≠ absStamp e.sent_stamp := fun x => hi (hst.mp x).2
          simp [EchoCause, E2E.echoes, absReplyExpectation, h', this]
        · rename_i hi
          rw [bne_true_val, not_not] at hi
          have hst' := hst.mpr ⟨hc, hi⟩
          step as ⟨f, hf⟩
          simp only [rowOf, Prod.mk.injEq] at hf
          step as ⟨st, hstat⟩
          simp only [up_core.status.UStatusCode.impl.raw_code, bind_ok]
          have hstat' : st.val = (E2E.field (oct v.frame_octets) 30 2 : Int) := by
            rw [hstat, hf.2.1]
          split
          · rename_i hx
            have hne : (E2E.field (oct v.frame_octets) 30 2 : Int) ≠ e.outer_commstatus.raw.val := by
              rw [← hstat']; intro x
              rw [bne_iff_ne] at hx
              exact hx ((IScalar.eq_equiv _ _).mpr x)
            simp [EchoCause, E2E.echoes, absReplyExpectation, h', hst', hne]
          · rename_i hx
            have heq : (E2E.field (oct v.frame_octets) 30 2 : Int) = e.outer_commstatus.raw.val := by
              rw [← hstat']
              simp only [bne_iff_ne, ne_eq, not_not] at hx
              rw [hx]
            simp [E2E.echoes, absReplyExpectation, h', hst', heq]

theorem e2e_verified_spans_span_spec (v : up_wire_e2e.profile1.VerifiedSpans) (idx : Usize) :
    up_wire_e2e.profile1.VerifiedSpans.impl.span v idx ⦃ r =>
      let payload := (oct v.frame_octets).drop (E2E.headerSize (absFrameKind v.header_kind))
      match r with
      | some s =>
          ∃ hlt : idx.val < v.covered_spans.val.length,
            let sp := v.covered_spans.val[idx.val]'hlt
            E2E.headerSize (absFrameKind v.header_kind) ≤ (oct v.frame_octets).length ∧
            sp.offset.val + sp.len.val ≤ payload.length ∧
            oct s = (payload.drop sp.offset.val).take sp.len.val
      | none =>
          ∀ hlt : idx.val < v.covered_spans.val.length,
            let sp := v.covered_spans.val[idx.val]'hlt
            ¬ (E2E.headerSize (absFrameKind v.header_kind) ≤ (oct v.frame_octets).length ∧
               sp.offset.val + sp.len.val ≤ payload.length) ⦄ := by
  unfold up_wire_e2e.profile1.VerifiedSpans.impl.span
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
  by_cases hi : idx.val < v.covered_spans.val.length
  · simp only [List.getElem?_eq_getElem hi, bind_ok]
    set sp := v.covered_spans.val[idx.val]'hi
    step as ⟨hsz, hhsz⟩
    simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.get]
    split
    · rename_i hlen
      simp only [bind_ok]
      step with e2e_span_slice_spec as ⟨o, ho⟩
      rw [oct_drop, hhsz] at ho
      have hhe : E2E.headerSize (absFrameKind v.header_kind) ≤ (oct v.frame_octets).length := by
        rw [oct_len, ← hhsz]; simpa [Slice.length] using hlen
      rcases o with _ | s
      · intro _ hpair
        exact ho hpair.2
      · obtain ⟨hb, hs⟩ := ho
        exact ⟨hi, hhe, hb, hs⟩
    · rename_i hlen
      simp only [bind_ok, WP.spec_ok]
      have hnot : ¬ E2E.headerSize (absFrameKind v.header_kind) ≤ (oct v.frame_octets).length := by
        rw [oct_len, ← hhsz]; simpa [Slice.length] using hlen
      intro _ hpair
      exact hnot hpair.1
  · simp only [List.getElem?_eq_none (by omega : v.covered_spans.val.length ≤ idx.val), bind_ok,
      WP.spec_ok]
    intro hlt
    exact absurd hlt hi

end UpWireNativeCore
