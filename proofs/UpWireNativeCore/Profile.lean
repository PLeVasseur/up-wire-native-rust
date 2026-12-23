-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Access

/-!
# `profile`: header families, extent admission, branch selection and response rows

Covers `NativeProfile::{header_len,is_supported_header,admitted_extent,select_response,select,
write_branch,write_extent}`, `AdmittedExtent::branch`, `VerifiedShape::exposes_value`, the derived
`PartialEq` implementations of `AccessBranch` and `AdmittedExtent`, and the private response
method check against `Native.{header,supportedHeader,admittedExtent,selectResponse,select,
writeBranch,writeExtent,AdmittedExtent.branch,Shape.value}` and `E2E.{methodOK,responseTuple}`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native

namespace UpWireNativeCore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

/-- The header length constant of a profile. -/
def hdrU : profile.NativeProfile → U32
  | .Plain => 0#u32
  | .Topic => 32#u32
  | .Request => 48#u32
  | .Response => 48#u32

@[simp] theorem hdrU_val (p : profile.NativeProfile) : (hdrU p).val = headerOf p := by
  cases p <;> rfl

theorem header_len_eq (p : profile.NativeProfile) : profile.NativeProfile.impl.header_len p = ok (hdrU p) := by
  cases p <;> simp [profile.NativeProfile.impl.header_len, profile.PLAIN_HEADER_LEN, profile.TOPIC_HEADER_LEN,
    profile.METHOD_HEADER_LEN, hdrU]

theorem header_len_refines (p : profile.NativeProfile) (m : Mode) (hp : ProfileOf p m) :
    ∃ h, profile.NativeProfile.impl.header_len p = ok h ∧ h.val = header m :=
  ⟨_, header_len_eq p, by rw [hdrU_val, header_of_profile hp]⟩

theorem is_supported_header_eq (len : U64) :
    profile.NativeProfile.impl.is_supported_header len = ok (supportedHeader len.val) := by
  unfold profile.NativeProfile.impl.is_supported_header supportedHeader
  by_cases h0 : len.val = 0 <;> by_cases h1 : len.val = 32 <;> simp [h0, h1, u64_eq_iff]

/-- The extent `E` of a profile on a layout, as computed by the Rust model. -/
theorem outer_extent (p : profile.NativeProfile) (l : layout.NativeLayout) :
    ∃ e, layout.NativeLayout.impl.extent l (hdrU p) = ok e ∧
      e.outer_bytes.val = roundUp l.alignment_bytes.val (headerOf p) + l.size_bytes.val := by
  obtain ⟨e, he, _, ho⟩ := extent_spec l (hdrU p)
  exact ⟨e, he, by rw [ho, hdrU_val]⟩

theorem admitted_extent_refines (p : profile.NativeProfile) (l : layout.NativeLayout) (n : U64)
    (m : Mode) (a : Agreement) (hp : ProfileOf p m) (hl : LayoutOf l a) :
    profile.NativeProfile.impl.admitted_extent p l n = ok ((admittedExtent m a n.val).map concAdmitted) := by
  obtain ⟨e, he, ho⟩ := outer_extent p l
  unfold profile.NativeProfile.impl.admitted_extent admittedExtent
  rw [header_len_eq]
  simp only [bind_ok, he, layout.LayoutExtent.impl.outer_len]
  have hx : extent a (header m) = e.outer_bytes.val := by
    rw [extent_of_layout hl, header_of_profile hp, ho]
  rw [hx]
  cases p <;> simp only [ProfileOf] at hp
  · subst hp; by_cases h : n.val = e.outer_bytes.val <;> simp [h, u64_eq_iff, concAdmitted]
  · obtain ⟨t, rfl, _⟩ := hp
    by_cases h : n.val = e.outer_bytes.val <;> simp [h, u64_eq_iff, concAdmitted]
  · obtain ⟨t, rfl, _⟩ := hp
    by_cases h : n.val = e.outer_bytes.val <;> simp [h, u64_eq_iff, concAdmitted]
  · obtain ⟨c, tie, rfl⟩ := hp
    by_cases h : n.val = e.outer_bytes.val <;> by_cases h48 : e.outer_bytes.val = 48 <;>
      by_cases hn : n.val = 48 <;> simp [h, h48, hn, u64_eq_iff, concAdmitted]

theorem header_pair_clear_eq (frame : Slice U8) :
    profile.header_pair_clear frame =
      ok (decide (E2E.field (oct frame) 29 1 = 0 ∧ E2E.field (oct frame) 30 2 = 0)) := by
  unfold profile.header_pair_clear
  obtain ⟨r1, h1, v1⟩ := read_field_spec frame 29#usize 1#usize (by simp)
  obtain ⟨r2, h2, v2⟩ := read_field_spec frame 30#usize 2#usize (by simp)
  simp only [h1, h2, bind_ok]
  simp at v1 v2
  by_cases c1 : E2E.field (oct frame) 29 1 = 0 <;> simp [u128_eq_iff, v1, v2, c1]

theorem select_response_eq (e : U64) (frame : Slice U8) :
    profile.NativeProfile.impl.select_response e frame =
      ok ((selectResponse e.val (oct frame)).map concBranch) := by
  unfold profile.NativeProfile.impl.select_response selectResponse
  simp only [lift, bind_ok, header_pair_clear_eq, oct_length]
  have hl : (UScalar.cast UScalarTy.U64 (Slice.len frame)).val = frame.length := by
    rw [cast_u64_len]
  by_cases c1 : frame.length = 48 <;> by_cases c2 : e.val = 48 <;> by_cases c3 : frame.length = e.val <;>
    by_cases c4 : E2E.field (oct frame) 29 1 = 0 <;> by_cases c5 : E2E.field (oct frame) 30 2 = 0 <;>
    simp [u64_eq_iff, hl, c1, c2, c3, c4, c5, concBranch]

theorem select_refines (p : profile.NativeProfile) (l : layout.NativeLayout) (frame : Slice U8)
    (m : Mode) (a : Agreement) (hp : ProfileOf p m) (hl : LayoutOf l a) :
    profile.NativeProfile.impl.select p l frame = ok ((Native.select m a (oct frame)).map concBranch) := by
  obtain ⟨e, he, ho⟩ := outer_extent p l
  unfold profile.NativeProfile.impl.select Native.select
  rw [header_len_eq]
  simp only [bind_ok, he, layout.LayoutExtent.impl.outer_len, lift]
  have hx : extent a (header m) = e.outer_bytes.val := by
    rw [extent_of_layout hl, header_of_profile hp, ho]
  have hlen : (UScalar.cast UScalarTy.U64 (Slice.len frame)).val = (oct frame).length := by
    rw [cast_u64_len, oct_length]
  cases p <;> simp only [ProfileOf] at hp
  · subst hp; simp only [hx]; by_cases h : (oct frame).length = e.outer_bytes.val <;>
      simp [h, u64_eq_iff, hlen, concBranch]
  · obtain ⟨t, rfl, _⟩ := hp; simp only [hx]
    by_cases h : (oct frame).length = e.outer_bytes.val <;> simp [h, u64_eq_iff, hlen, concBranch]
  · obtain ⟨t, rfl, _⟩ := hp; simp only [hx]
    by_cases h : (oct frame).length = e.outer_bytes.val <;> simp [h, u64_eq_iff, hlen, concBranch]
  · obtain ⟨c, tie, rfl⟩ := hp
    simp only [select_response_eq, hx]

theorem branch_eq (x : profile.AdmittedExtent) (image : Slice U8) :
    profile.AdmittedExtent.impl.branch x image =
      ok (concBranch (Native.AdmittedExtent.branch (absAdmitted x) (oct image))) := by
  cases x
  · rfl
  · rfl
  · simp only [profile.AdmittedExtent.impl.branch, header_pair_clear_eq, bind_ok, absAdmitted,
      Native.AdmittedExtent.branch]
    by_cases c : E2E.field (oct image) 29 1 = 0 ∧ E2E.field (oct image) 30 2 = 0 <;> simp [c, concBranch]

theorem write_branch_eq (p : profile.NativeProfile) (frame : Slice U8) :
    profile.NativeProfile.impl.write_branch p frame =
      ok (concBranch (writeBranch (headerOf p) (oct frame))) := by
  unfold profile.NativeProfile.impl.write_branch writeBranch
  rw [header_len_eq]
  obtain ⟨r1, h1, v1⟩ := read_field_spec frame 28#usize 1#usize (by simp)
  obtain ⟨r2, h2, v2⟩ := read_field_spec frame 29#usize 1#usize (by simp)
  simp at v1 v2
  have hm : profile.METHOD_HEADER_LEN = 48#u32 := by simp [profile.METHOD_HEADER_LEN]
  simp only [bind_ok, h1, h2, hm]
  by_cases c1 : E2E.field (oct frame) 28 1 = 3 <;> by_cases c2 : E2E.field (oct frame) 29 1 = 0 <;>
    cases p <;> simp [hdrU, headerOf, concBranch, u128_eq_iff, v1, v2, c1, c2]

theorem write_extent_refines (p : profile.NativeProfile) (l : layout.NativeLayout) (br : profile.AccessBranch)
    (m : Mode) (a : Agreement) (hp : ProfileOf p m) (hl : LayoutOf l a) :
    ∃ r, profile.NativeProfile.impl.write_extent p l br = ok r ∧ r.val = writeExtent a (header m) (absBranch br) := by
  obtain ⟨e, he, ho⟩ := outer_extent p l
  rw [header_of_profile hp]
  cases br
  · refine ⟨e.outer_bytes, ?_, ?_⟩
    · simp [profile.NativeProfile.impl.write_extent, header_len_eq, he, layout.LayoutExtent.impl.outer_len]
    · simp [writeExtent, absBranch, ho, extent_of_layout hl]
  · refine ⟨UScalar.cast UScalarTy.U64 (hdrU p), ?_, ?_⟩
    · simp [profile.NativeProfile.impl.write_extent, header_len_eq]
    · simp [writeExtent, absBranch]

theorem exposes_value_eq (s : profile.VerifiedShape) :
    profile.VerifiedShape.impl.exposes_value s = ok (absShape s).value := by
  cases s <;> rfl

theorem access_branch_eq_spec (x y : profile.AccessBranch) :
    ∃ b, profile.AccessBranch.Insts.CoreCmpPartialEqAccessBranch.eq x y = ok b ∧ (b = true ↔ x = y) := by
  cases x <;> cases y <;> simp [profile.AccessBranch.Insts.CoreCmpPartialEqAccessBranch.eq, profile.AccessBranch.read_discriminant]

theorem admitted_extent_eq_spec (x y : profile.AdmittedExtent) :
    ∃ b, profile.AdmittedExtent.Insts.CoreCmpPartialEqAdmittedExtent.eq x y = ok b ∧ (b = true ↔ x = y) := by
  cases x <;> cases y <;> simp [profile.AdmittedExtent.Insts.CoreCmpPartialEqAdmittedExtent.eq, profile.AdmittedExtent.read_discriminant]

/-! ## Response method fields (`E2E.methodOK .response`) -/

theorem response_tuple_eq (r s f : U128) :
    profile.response_tuple r s f = ok (responseTuple r.val s.val f.val) := by
  unfold profile.response_tuple
  split
  · show _ = ok (responseTuple 0 s.val f.val)
    simp only [responseTuple]; split_ifs <;> simp_all [UScalar.eq_equiv]
  · show _ = ok (responseTuple 1 s.val f.val)
    simp only [responseTuple]; split_ifs <;> simp_all [UScalar.eq_equiv]
  · show _ = ok (responseTuple 2 s.val f.val)
    simp only [responseTuple]; split_ifs <;> simp_all [UScalar.eq_equiv]
  · show _ = ok (responseTuple 3 s.val f.val)
    simp only [responseTuple]; split_ifs <;> simp_all [UScalar.eq_equiv]
  · rename_i h0 h1 h2 h3
    have h0' : r.val ≠ 0 := fun e => h0 ((UScalar.eq_equiv _ _).mpr e)
    have h1' : r.val ≠ 1 := fun e => h1 ((UScalar.eq_equiv _ _).mpr e)
    have h2' : r.val ≠ 2 := fun e => h2 ((UScalar.eq_equiv _ _).mpr e)
    have h3' : r.val ≠ 3 := fun e => h3 ((UScalar.eq_equiv _ _).mpr e)
    unfold responseTuple
    split
    · exact absurd (by assumption) h0'
    · exact absurd (by assumption) h1'
    · exact absurd (by assumption) h2'
    · exact absurd (by assumption) h3'
    · rfl

theorem response_method_ok_eq (frame : Slice U8) :
    profile.response_method_ok frame = ok (methodOK .response (oct frame)) := by
  unfold profile.response_method_ok methodOK
  obtain ⟨r1, h1, v1⟩ := read_field_spec frame 28#usize 1#usize (by simp)
  obtain ⟨r2, h2, v2⟩ := read_field_spec frame 33#usize 7#usize (by simp)
  obtain ⟨r3, h3, v3⟩ := read_field_spec frame 29#usize 1#usize (by simp)
  obtain ⟨r4, h4, v4⟩ := read_field_spec frame 30#usize 2#usize (by simp)
  obtain ⟨r5, h5, v5⟩ := read_field_spec frame 32#usize 1#usize (by simp)
  simp at v1 v2 v3 v4 v5
  simp only [h1, h2, h3, h4, h5, bind_ok, response_tuple_eq, v3, v4, v5]
  by_cases c1 : E2E.field (oct frame) 28 1 = 3 <;> by_cases c2 : E2E.field (oct frame) 33 7 = 0 <;>
    simp [u128_eq_iff, v1, v2, c1, c2]

end UpWireNativeCore
