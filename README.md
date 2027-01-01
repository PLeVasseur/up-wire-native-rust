<!-- SPDX-License-Identifier: Apache-2.0 -->
# up-wire-native-rust (proven from scratch)

> `PRODUCTION = NO-GO` · `SILICON_QUALIFICATION = NO-GO` · `ASIL-B = NO-GO` · `QEMU_EMULATED_ONLY` · `PRODUCT_QUALIFICATION_PASS = false`

The agreed-layout native wire for [uProtocol](https://github.com/eclipse-uprotocol) in Rust:
released layout agreements checked at setup, native arrivals admitted in the specified pre-copy
and post-copy order, lease ownership and deadline progress, and single-use transmit storage,
with machine-checked Lean 4 refinement proofs against live `up-spec-lean4` `v0.12.0`. The
`up-wire-native` safety core is standalone `#![no_std]` `#![forbid(unsafe_code)]` with zero
external or first-party dependencies. Neither `up-core` nor `up-rust` depends on this repository.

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
| `safety-core/` | Cargo workspace with `up-wire-native`: Rust Edition 2021, MSRV 1.88, `#![no_std]`, `#![forbid(unsafe_code)]`, zero external dependencies, workspace `clippy.toml`, and `Cargo.lock`. |
| `proofs/` | Lean 4 refinement proofs of the Charon/Aeneas extraction of `safety-core` against live `up-spec-lean4` `v0.12.0` (`UPProtocol.Spec.Wires.{Native,Lease,Profile}` and `UPProtocol.Spec.Profile.Wires.Native`). |
| `verification/elf/` | Bare-metal ELF audit probe and QEMU smoke vectors. |

## Verification

CI (`.github/workflows/ci.yml`) runs stock Cargo and Lake directly:
- `rustfmt +1.88.0 --edition 2021 --check` on `verification/elf/{probe,smoke}.rs` and `cargo +1.88.0 fmt --check`
- `cargo +1.88.0 clippy --all-targets -- -D warnings`, `cargo +1.88.0 test`, `RUSTDOCFLAGS="-D warnings" cargo +1.88.0 doc --no-deps`, and `cargo +1.88.0 check --target thumbv7em-none-eabihf --lib`
- `lake --no-cache --wfail build`, theorem-scoped `lake check --from-export --paranoid` (6 kernels), and `up-lean-check proofs --non-neutral --check-orphans`
