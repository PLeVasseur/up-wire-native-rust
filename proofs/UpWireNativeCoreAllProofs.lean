-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Headline
import UpWireNativeCore.Witness

/-!
# Release Leaf Umbrella — `UpWireNativeCoreAllProofs`

Combines `UpWireNativeCore.Headline` (direct semantic refinement theorems against live
`up-spec-lean4` `v0.12.0` `UPProtocol.Spec.Wires.{Native,Lease,Profile,Rpc}` and
`UPProtocol.Spec.Profile.Wires.Native`) and `UpWireNativeCore.Witness` (concrete non-vacuity
witnesses for every headline theorem, fixed P0/P1 safety boundary, protected setup, and
protected borrowing path).
-/
