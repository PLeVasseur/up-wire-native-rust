-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Common

/-!
# Deployment profiles over the pinned v1 specification

The pinned `Native.setup` (`695061f8`) fixes the protected ceiling at 8192 octets and the release
profile name at `e2e-native-v1`. The Rust crate takes the ceiling from the deployment. This module
states the generic predicate that the crate refines and ties it to the pin:

* `DeploymentProfile`, `DeploymentProfile.ceiling`, `completeFor` and `setupFor` transcribe the
  definitions of the same meaning in `up-spec-lean4` `v0.8.0` (there `NativeProfile`).
* `setupFor_v1` proves that at the v1 profile the generic predicate **is** the pinned one.
* `admission` and `writeAdmitted` are the pinned `Native.precopy` and `Native.writeOnce` after their
  setup guard. `precopy_eq_admission` and `writeOnce_eq_writeAdmitted` prove that, so an admission
  result for any ceiling is the pinned result whenever the pinned setup also passes.
-/

open UPProtocol UPProtocol.Wires UPProtocol.Wires.E2E UPProtocol.Wires.Native

namespace UpWireNativeCore

/-- A native E2E profile: the release profile name and the cap on the protected outer extent. -/
structure DeploymentProfile where
  /-- Normative profile name that a release must carry. -/
  releaseName : String
  /-- Largest protected outer extent `E` in octets that the profile admits. -/
  maxProtectedExtent : Nat

/-- `e2e-native-v1`: at most 8192 octets. -/
def DeploymentProfile.v1 : DeploymentProfile := ⟨"e2e-native-v1", 8192⟩

/-- The profile cap clamped to the 32-bit native `Length` field. -/
def DeploymentProfile.ceiling (p : DeploymentProfile) : Nat := min p.maxProtectedExtent (2 ^ 32 - 1)

/-- `Native.complete` with the release naming profile `p`. -/
def completeFor (p : DeploymentProfile) (a : Agreement) (r : Release) (fs : List Leaf) : Bool :=
  decide (r.identity = a.expected ∧ r.encoding = a.encoding ∧ r.profile = p.releaseName) &&
    ordered a.expected.size 0 r.spans && decide (r.spans.flatMap positions = readable fs)

/-- `Native.setup` with the ceiling and release name of profile `p`. -/
def setupFor (p : DeploymentProfile) (a : Agreement) (h : Nat) : Option SetupIssue :=
  let bad := fun why => some (SetupIssue.mk a.route a.expected.typeID why)
  if !supportedHeader h then bad .header
  else if a.expected ≠ a.built ∨ a.expected.alignment = 0 then bad .layout
  else if (h = 0 ∧ ¬(0xf000 ≤ a.encoding ∧ a.encoding ≤ 0xfffe ∨ a.encoding = 0)) ∨
      (h ≠ 0 ∧ (¬a.deployment.valid ∨ a.deployment.native ≠ some a.encoding)) then
    bad .identifier
  else if h ≠ 0 ∧ extent a h > p.ceiling then bad .extent
  else if !eligiblePath a h then bad .path
  else match flatten [] 0 a.expected.size a.expected.layout with
    | none => bad .layout
    | some fs =>
      if h = 0 then none
      else match a.release with
        | none => bad .spans
        | some r => if completeFor p a r fs then none else bad .spans

theorem v1_ceiling : DeploymentProfile.v1.ceiling = 8192 := by decide

theorem completeFor_v1 (a : Agreement) (r : Release) (fs : List Leaf) :
    completeFor .v1 a r fs = complete a r fs := rfl

/-- At the v1 profile the generic setup predicate is the pinned `Native.setup`. -/
theorem setupFor_v1 (a : Agreement) (h : Nat) : setupFor .v1 a h = setup a h := by
  unfold setupFor setup
  simp only [v1_ceiling, completeFor_v1]
  rfl

/-- `Native.precopy` after its setup guard. -/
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
