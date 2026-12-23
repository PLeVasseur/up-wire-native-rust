// SPDX-License-Identifier: Apache-2.0
//! Unit tests of crate-private arithmetic. The public API is tested in `tests/`.

use crate::layout::checked_rem;

#[test]
fn division_free_remainder_matches_core() {
    let values = [
        0u64,
        1,
        2,
        3,
        7,
        8,
        47,
        48,
        49,
        4095,
        4096,
        8192,
        0x8000_0000_0000_0000,
        0xffff_ffff_ffff_fffe,
        u64::MAX,
    ];
    let divisors = [
        0u64,
        1,
        2,
        3,
        5,
        8,
        48,
        64,
        4096,
        0x7fff_ffff_ffff_ffff,
        0x8000_0000_0000_0000,
        u64::MAX,
    ];
    for value in values {
        for divisor in divisors {
            assert_eq!(checked_rem(value, divisor), value.checked_rem(divisor));
        }
    }
}
