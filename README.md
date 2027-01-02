<!-- SPDX-License-Identifier: Apache-2.0 -->
# up-wire-native-rust (proven from scratch)

> `PRODUCTION = NO-GO` · `SILICON_QUALIFICATION = NO-GO` · `ASIL-B = NO-GO` · `QEMU_EMULATED_ONLY` · `PRODUCT_QUALIFICATION_PASS = false`

The agreed-layout native wire for [uProtocol](https://github.com/eclipse-uprotocol) in Rust:
released layout agreements and pre-shifted value spans checked at setup, `ArrivalFrame`
constructed strictly from `up_core::LeaseEvidence`, native arrivals admitted in the specified
pre-copy and post-copy order with a live storage-address tie, move-only Plain leases via
`NativeLease::issue_plain`, Profile 1 CRC-64/XZ verified protected leases for Topic, Request,
and Response routes via `NativeLease::issue_protected` (with no application value view before
CRC verification and no padding-dependent equality), deadline progress, and single-use transmit
storage, with machine-checked Lean 4 refinement proofs against live `up-spec-lean4` `v0.12.1`.
The `up-wire-native` safety core is `#![no_std]` `#![forbid(unsafe_code)]` with only exact-pinned
first-party safety cores `up-core` and `up-wire-e2e` (`default-features = false`). Neither
`up-core` nor `up-rust` depends on this repository.

## Admission, custody, and boundaries

All four profiles support screening and native admission. `LayoutAgreement` and
`DeclarationCheck` are asserted per-route setup evidence (Assumption of Use) attesting that
the compiled layout matches the deployed agreement and flattens to `LayoutEvidence::spans`.
`ArrivalFrame::from_lease_evidence` requires valid non-zero `up_core::LeaseEvidence`, and
`PendingArrival::postcopy` ties the admitted image slice's live pointer address to the judged
storage (`#[cfg(not(charon))]`, `UNPROVED_IN_AENEAS` because Charon models `&[u8]` without raw
address inspection).

A pending arrival is consumed on completion; a failed post-copy check returns it with the error
so the caller can retry. `AdmittedArrival::plain_image` returns `Some` only on
`NativeProfile::Plain` and `None` on protected routes, preventing any value view before Profile 1
verification. A screened Plain value can be consumed by `NativeLease::issue_plain`; a screened
protected Topic, Request, or Response arrival can be consumed by `NativeLease::issue_protected`,
which verifies Profile 1 framing, response-row consistency, multi-span CRC-64/XZ over the route's
pre-shifted spans, declared numerical Data-ID identity, and (for Response) echo checks over
exactly the admitted octets, yielding a move-only `ProtectedLease` whose span views and equality
ignore alignment gaps and struct padding. Stateful sender replay progression (`up_wire_e2e::ReplayWindow`)
and the physical storage ledger remain the caller's responsibility.

## Layout

| Path | Contents |
|---|---|
| `safety-core/` | Cargo workspace with `up-wire-native`: Rust Edition 2021, MSRV 1.89 (toolchain `1.100.1` in `rust-toolchain.toml`), `#![no_std]`, `#![forbid(unsafe_code)]`, exact-pinned `up-core` and `up-wire-e2e` (`default-features = false`), workspace `safety-core/clippy.toml`, and `Cargo.lock`. |
| `proofs/` | Lean 4 refinement proofs of the Charon/Aeneas extraction of `safety-core` against live `up-spec-lean4` `v0.12.1` (`ef16835a8a83b422f54e35fefe436079d826e693`, pinned in `proofs/SPEC_PIN.json`: `UPProtocol.Spec.Wires.{Native,Lease,Profile,Rpc}` and `UPProtocol.Spec.Profile.Wires.Native`), plus standalone `up-wire-native-drt` Lean oracle (`proofs/drt/Drt.lean`). |
| `verification/diagnostics/drt/` | Standalone deterministic Rust-vs-Lean Differential Random Testing (DRT) harness (`760` randomized + boundary vectors + negative-control self-checks) cross-checking `up-wire-native` against the compiled Lean `up-wire-native-drt` oracle. |
| `verification/diagnostics/binding-interop/` | Standalone `#![no_std]` zero-copy shared-memory composition tests bridging `up-wire-native`, `up-wire-e2e`, `up-core`, and `up-binding-core` under Miri (Stacked Borrows & Tree Borrows). |
| `verification/diagnostics/ui-tests/` | Compile-fail `trybuild` tests enforcing private constructors/fields, move-only custody, no-value-view-before-CRC, no padding-dependent equality, and zero-copy lifetime isolation. |
| `verification/elf/` | Bare-metal ELF audit probe (`up_audit_entry`) and QEMU smoke vectors (`up_smoke`) audited via `up-elf-check`. |
| `deny.toml` | Stock `cargo-deny` policy (advisories, licenses, bans, sources). |
| `.github/workflows/ci.yml` | SHA-pinned stock Cargo, `cargo-deny`, 5-ISA `up-elf-check` + QEMU smoke, Lake proof build, `up-lean-check`, `nanoda_bin` hard-error replay, theorem-scoped `lake check --paranoid` multi-kernel replay, PR-base frozen `lake comparator` (and candidate-vs-own-contract check on non-PR events), and Rust-vs-Lean DRT cross-check. |

## Verification

CI (`.github/workflows/ci.yml`) runs stock Cargo, `cargo-deny`, 5-ISA `up-elf-check`, and Lake directly:
- `cargo +1.100.1 fmt --manifest-path safety-core/Cargo.toml --check` and `rustfmt +1.100.1 --edition 2021 --check verification/elf/{probe,smoke}.rs`
- `cargo +1.100.1 clippy --manifest-path safety-core/Cargo.toml --locked --all-targets -- -D warnings` (both `--no-default-features` and default) and `cargo +1.100.1 test --manifest-path safety-core/Cargo.toml --locked`
- `cargo deny --manifest-path safety-core/Cargo.toml --locked --config deny.toml check advisories bans licenses sources` and `RUSTDOCFLAGS="-D warnings" cargo +1.100.1 doc --manifest-path safety-core/Cargo.toml --locked --no-deps`
- 5-ISA bare-metal `up-elf-check audit --crate-dir safety-core/crates/up-wire-native --probe verification/elf/probe.rs --smoke verification/elf/smoke.rs --target all --stack-budget 4096 --qemu`
- `lake --no-cache --wfail build`, `SPEC_PIN.json` verification, `up-lean-check proofs --spec <up-spec-lean4> --project . --non-neutral --gen-prefix UpWireNative --root UpWireNativeCoreAllProofs`, `nanoda_bin` replay (`unpermitted_axiom_hard_error: true`), and `lake check --from-export ... --paranoid` (6 kernels)
- `lake --no-cache --wfail build up-wire-native-drt` and `UP_WIRE_NATIVE_DRT_REQUIRE=1 cargo +1.100.1 test --manifest-path verification/diagnostics/drt/Cargo.toml --locked -- --include-ignored` + `cargo +1.100.1 run --manifest-path verification/diagnostics/drt/Cargo.toml --locked` (`760/760` vectors, `0` divergences, negative controls)
