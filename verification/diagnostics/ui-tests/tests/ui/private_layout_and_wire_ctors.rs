// SPDX-License-Identifier: Apache-2.0
use up_wire_native::{
    AccessPath, ExtentCeiling, LayoutExtent, NativeLayout, NativeProfile, NativeWire,
    PeerCompatibility, SharingMode, WriterRequirement,
};

fn main() {
    let _bad_layout = NativeLayout {
        size_bytes: 24,
        alignment_bytes: 3,
    };
    let _bad_extent = LayoutExtent {
        offset_bytes: 0,
        outer_bytes: 24,
    };
    let _bad_ceiling = ExtentCeiling { max_octets: 8192 };
    let _bad_wire = NativeWire {
        agreed_layout: NativeLayout::new(24, 8).unwrap(),
        route_profile: NativeProfile::Plain,
        extent_ceiling: ExtentCeiling::V1,
        encoding_raw: 0,
        access_path: AccessPath::Direct(PeerCompatibility {
            writer_level: Some(1),
            reader_level: 1,
            sharing: SharingMode::OneWay,
            service_level: 0,
        }),
        service: None,
        writer: WriterRequirement {
            fingerprint: 1,
            generation: 1,
            selector: None,
        },
    };
}
