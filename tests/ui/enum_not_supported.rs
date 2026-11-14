// Expected compile failure under the existing shared macros. Do not relabel as
// supported enum ABI. Root owns any shared macro/descriptor extension.
#[repr(C)]
#[derive(up_wire_native::StablePayload)]
#[stable_payload(type_name = "uprotocol.fixture.Status", crate = "up_wire_native")]
enum Status {
    Idle = 0,
    Ready = 1,
}
fn main() {}
