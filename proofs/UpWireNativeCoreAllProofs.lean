-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Clone
import UpWireNativeCore.Headline
import UpWireNativeCore.Witness

/-!
# Release Leaf Umbrella — `UpWireNativeCoreAllProofs`

Combines `UpWireNativeCore.Clone` (all `43/43` derived `Clone` identity proofs),
`UpWireNativeCore.Headline` (direct semantic refinement theorems against live `up-spec-lean4`
`v0.12.1` `UPProtocol.Spec.Wires.{Native,Lease,Profile,Rpc}` and
`UPProtocol.Spec.Profile.Wires.Native`), and `UpWireNativeCore.Witness` (concrete non-vacuity
witnesses for every headline theorem, derived `Clone` theorem, fixed P0/P1 safety boundary,
protected setup, and protected borrowing path).
-/
