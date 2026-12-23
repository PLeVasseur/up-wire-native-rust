-- SPDX-License-Identifier: Apache-2.0
import UpWireNativeCore.Headline
import UpWireNativeCore.Anchors

/-!
# Release Leaf Umbrella — `UpWireNativeCoreAllProofs`

Combines `UpWireNativeCore.Headline` (82 directly spec-anchored `*_refines` theorems plus 52
Rust-level `*_refines` theorems) and `UpWireNativeCore.Anchors` (the 52 `*_anchored` A01 theorems
for the 43 derived `Clone`, 8 derived `PartialEq::eq` and `CopyPlan::record` under the declared
anchor policy), covering all 134/134 registered obligations in `verification/obligations.json`
against `UPProtocol.Spec` at `695061f85c74c347e10ea158906f6d5efc818c8a`. Non-vacuity witnesses
live in `UpWireNativeCore.Witness`.
-/
