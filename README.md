# up-wire-native

The native wire crate exposes the shared core's existing `NativeWire`,
`StablePayload`, `StablePayloadInit`, and `ZeroSlot`. Core and derives are pinned
to the same `up-rust` commit. There is one native mode and one set of payload
ownership rules across LoLa and iceoryx2.

This is an experimental standalone crate. The current core and macros both pin
[`08c0a83`](https://github.com/PLeVasseur/up-rust/commit/08c0a83e174afea6b227e74c9dfaadf8b0828258) on the
experimental `codex/allocator-mcu-spike` branch. At this pin, locked library
checks passed with stable 1.98.1, Rust 1.88.0 and Rust 1.100.0, and the
`public_roles` target compiled with Rust 1.88.0, on an aarch64 macOS host;
supported middleware/target configurations still need their own admission.
Unsupported transport routes remain refused during setup. No crates.io release
is enabled.

On macOS, Linux and Windows x86-64 MSVC this SDK revision selects its host
execution model automatically. For `aarch64-apple-darwin`,
`aarch64-unknown-linux-gnu` and `x86_64-unknown-linux-gnu` it also builds a small
deadline C shim natively with `clang` and `ar` (no cross-compilation). For
`x86_64-pc-windows-msvc` it builds that shim with `clang` for the explicit MSVC
target and archives it with `llvm-lib`; `CC`/`AR` may name them, and
cross-compilation is supported. Both x86-64 targets must build for a CX16 minimum
ISA, for example `-C target-feature=+cmpxchg16b`; the Windows GNU target is not
supported. The SDK's Windows support is limited to its private deadline
primitive, and no Windows build of this crate has been checked. See the
[SDK core README](https://github.com/PLeVasseur/up-rust/blob/08c0a83e174afea6b227e74c9dfaadf8b0828258/core/README.md).

```text
application's decorated payload
            │
       up-wire-native
   existing derives + NativeWire
            │
        up-rust-core
 descriptor/agreement + in-place roles
            │
     LoLa or iceoryx2 adapter
    loan → initialize → publish
    receive owner → typed borrow
```

The library is `no_std`, imports no allocator, and forbids handwritten unsafe
code. The proc-macro dependency runs on the build host. This package does not
add a runtime, executor, queue, serializer, or a second copy of the SDK.

## Existing struct derives

```rust
#[repr(C)]
#[derive(up_wire_native::StablePayload, up_wire_native::StablePayloadInit)]
#[stable_payload(type_name = "vehicle.Speed", revision = 1, crate = "up_wire_native")]
struct Speed {
    millimetres_per_second: u32,
}
```

The native `.wire(...)` selects the core's sealed `InPlace` mode. This is the
real application shape compiled in `tests/public_roles.rs`:

```rust,ignore
let prepared = Publisher::<Telemetry>::on(&setup, &uris, 0x8001)
    .wire(NativeWire::new(agreement))
    .build()?;
let runtime = setup.enter_runtime()?;
let publisher = prepared.activate(&runtime)?;

publisher.publish_in_place(|loan| {
    loan.into_initializer()
        .sequence(42)
        .temperature_milli_c(-12_500)
        .status(2)
        .reserved_fill_with(|_| 0)
        .finish()
})?;

// The transport's receive owner remains alive through this borrow.
let received = subscriber.try_recv()?;
if let Some(received) = received {
    let value = received.payload()?;
    use_value(value);
}
```

The selected binding must actually implement the native loan/receive contracts.
The code shape alone does not qualify a middleware implementation.

## C and C++ boundary

Native carriage shares an in-memory representation. Peers require an agreed
target ABI, byte order, full type descriptor and generation, plus transport-owned
storage with correct lifetime and synchronization. `repr(C)` alone establishes
none of the peer/ownership agreement. Different ABIs use a copying route under
the accepted product contract; this crate does not reinterpret them.

`tests/cross_language/telemetry.h` describes the same fixed-layout fixture as
`tests/common/mod.rs`. C11 and C++17 compile-time checks validate its size,
alignment and every field offset. The fixture uses fixed-width integers and
explicit reserved bytes; every bit pattern is valid. The C/C++ writer and Rust
example emit the same host-native 12-byte value for comparison. That check is
host fixture evidence, not deployment, target, transport or ASIL qualification.

The shared SDK's `up-native-profile` tooling remains the owner of inventory,
full agreement hashes, generation history and independently provisioned peer
admission. This package does not mint a new agreement protocol. A shortened
four-byte type token is accepted only after the core validates the full
descriptor digest; the focused test changes a digest byte outside that token
and requires refusal.

## Enum limitation

The pinned `StablePayload`, `StablePayloadInit`, and `ZeroSlot` derives support
structs and explicitly reject enums/unions. Existing history also rejected
enums. The UI fixture preserves that boundary rather than claiming support.
Native any-bits policy uses an integer tag in the shared struct with a checked
application getter. A Rust enum with restricted discriminants needs a reviewed
common-core design and complete identity/validity treatment; the wire crate
does not privately add such support.

## Evidence scope

New checks cover the crate re-exports, existing macro expansion, native role
type identity, same-storage initialization/borrowing, full-digest rejection,
and the C/C++ fixture. They do not replay earlier core evidence or establish
the transports' runtime allocation, loan cancellation, QoS, G1/G2/G4, target
ABI, recovery, or deployment acceptance.

The focused Rust compatibility target is:

```sh
cargo +1.88.0 check --locked --test public_roles
cargo +1.100.0 check --locked --test public_roles
```

These commands compile the public-role target without executing it. Rust 1.88
remains the declared minimum; the 1.100 check is an additional compatibility lane.
The crate is licensed under [Apache-2.0](LICENSE); see [NOTICE.md](NOTICE.md).
