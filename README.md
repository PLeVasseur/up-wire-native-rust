<!-- SPDX-License-Identifier: Apache-2.0 -->
# up-wire-native-rust (proven from scratch)

> `PRODUCTION = NO-GO` · `SILICON_QUALIFICATION = NO-GO` · `ASIL-B = NO-GO` · `QEMU_EMULATED_ONLY` · `PRODUCT_QUALIFICATION_PASS = false`

The agreed-layout native wire for [uProtocol](https://github.com/eclipse-uprotocol) in Rust:
released layout agreements checked at setup, native arrivals admitted in the specified pre-copy
and post-copy order, lease ownership and deadline progress, and single-use transmit storage,
with machine-checked Lean 4 refinement proofs against live `up-spec-lean4` `v0.12.1`. The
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
| `safety-core/` | Cargo workspace with `up-wire-native`: Rust Edition 2021, MSRV 1.89 (toolchain `1.100.1` in `rust-toolchain.toml`), `#![no_std]`, `#![forbid(unsafe_code)]`, zero external dependencies, workspace `safety-core/clippy.toml`, and `Cargo.lock`. |
| `proofs/` | Lean 4 refinement proofs of the Charon/Aeneas extraction of `safety-core` (including all `43/43` derived `Clone` defs) against live `up-spec-lean4` `v0.12.1` (`ef16835a8a83b422f54e35fefe436079d826e693`, pinned in `proofs/SPEC_PIN.json`: `UPProtocol.Spec.Wires.{Native,Lease,Profile,Rpc}` and `UPProtocol.Spec.Profile.Wires.Native`), plus standalone `up-wire-native-drt` Lean oracle (`proofs/drt/Drt.lean`). |
| `verification/diagnostics/drt/` | Standalone deterministic Rust-vs-Lean Differential Random Testing (DRT) harness (`660` randomized + boundary vectors + negative-control self-checks) cross-checking `up-wire-native` against the compiled Lean `up-wire-native-drt` oracle. |
| `verification/elf/` | Bare-metal ELF audit probe (`up_audit_entry`) and QEMU smoke vectors (`up_smoke`) audited via `up-elf-check`. |
| `deny.toml` | Stock `cargo-deny` policy (advisories, licenses, bans, sources). |
| `.github/workflows/ci.yml` | SHA-pinned stock Cargo, `cargo-deny`, 5-ISA `up-elf-check` + QEMU smoke, Lake proof build, `up-lean-check`, `nanoda_bin` hard-error replay, theorem-scoped `lake check --paranoid` multi-kernel replay, and Rust-vs-Lean DRT cross-check. |

## Verification

CI (`.github/workflows/ci.yml`) runs stock Cargo, `cargo-deny`, 5-ISA `up-elf-check`, and Lake directly:
- `cargo +1.100.1 fmt --manifest-path safety-core/Cargo.toml --check` and `rustfmt +1.100.1 --edition 2021 --check verification/elf/{probe,smoke}.rs`
- `cargo +1.100.1 clippy --manifest-path safety-core/Cargo.toml --locked --all-targets -- -D warnings` (both `--no-default-features` and default) and `cargo +1.100.1 test --manifest-path safety-core/Cargo.toml --locked`
- `cargo deny --manifest-path safety-core/Cargo.toml --locked --config deny.toml check advisories bans licenses sources` and `RUSTDOCFLAGS="-D warnings" cargo +1.100.1 doc --manifest-path safety-core/Cargo.toml --locked --no-deps`
- 5-ISA bare-metal `up-elf-check audit --crate-dir safety-core/crates/up-wire-native --probe verification/elf/probe.rs --smoke verification/elf/smoke.rs --target all --stack-budget 4096 --qemu`
- `lake --no-cache --wfail build`, `SPEC_PIN.json` verification, `up-lean-check proofs --spec <up-spec-lean4> --project . --non-neutral --gen-prefix UpWireNative --root UpWireNativeCoreAllProofs`, `nanoda_bin` replay (`unpermitted_axiom_hard_error: true`), and `lake check --from-export ... --paranoid` (6 kernels)
- `lake --no-cache --wfail build up-wire-native-drt` and `UP_WIRE_NATIVE_DRT_REQUIRE=1 cargo +1.100.1 test --manifest-path verification/diagnostics/drt/Cargo.toml --locked` + `cargo +1.100.1 run --manifest-path verification/diagnostics/drt/Cargo.toml --locked` (`660/660` vectors, `0` divergences, negative controls)
