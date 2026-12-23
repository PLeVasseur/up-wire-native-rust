<!-- SPDX-License-Identifier: Apache-2.0 -->
# up-wire-native-rust (proven from scratch)

The agreed-layout native wire for [uProtocol](https://github.com/eclipse-uprotocol) in Rust:
released layout agreements checked at setup, native arrivals admitted in the specified pre-copy
and post-copy order, lease ownership and deadline progress, and single-use transmit storage,
grown slice by slice with machine-checked evidence. C2's `up-wire-native` safety core
has zero external or first-party dependencies (`trusted_safety_deps: []`). Future slices
may depend on `up-core` and `up-wire-e2e` only. Neither `up-core` nor `up-rust` ever
depends on this repository.

**PRODUCTION = NO-GO · SILICON_QUALIFICATION = NO-GO · ASIL-B = NO-GO.** No qualified
toolchain build, ECU silicon or safety case exists yet.

## Admission and custody

All four profiles support screening and native admission. A pending arrival is
consumed on completion. A failed post-copy check returns it with the error so
the caller can correct the image. A screened Plain value can then be consumed
by `NativeLease::issue_plain`. Protected Topic, Request and Response admissions
return `BorrowError::ProtectedProfile` at issuance. Their layout checks provide
no wire verification. Protected lending requires a verifier that checks the
exact admitted image and route, outside this dependency-free slice.

A fresh screen starts a separate event. The deployment remains responsible
for the physical storage ledger and for the truth of the supplied evidence.

## Layout

| Path | Contents |
|---|---|
| `safety-core/` | Cargo workspace with `up-wire-native`: Rust Edition 2021, MSRV 1.88, `#![no_std]`, `#![forbid(unsafe_code)]`, no external dependencies, its own `Cargo.lock`. Allocation-free native layout, alignment, lease and copy-plan core. |
| `proofs/` | Lean 4 refinement proofs of the Charon/Aeneas extraction of `safety-core` against the pinned `up-spec-lean4` specification. |
| `verification/` | Slice manifests and adapters for the shared `up-verify-harness` toolbox. |

## Verification

Each slice is checked by `up-verify-harness` `verify_slice.sh`: workspace boundaries, `cargo fmt`,
Clippy with `-D warnings`, tests and doctests, MSRV 1.88, Miri on four targets, the Charon →
Aeneas → Lean proof gate with `leanchecker --fresh` and a kernel axiom sweep, a differential
oracle against the Lean specification with a production mutant, and a target ELF audit with
QEMU smoke runs.
