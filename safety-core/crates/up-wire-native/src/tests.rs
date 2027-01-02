// SPDX-License-Identifier: Apache-2.0
//! Unit tests of crate-private arithmetic and header field decoding. The public API is tested in
//! `tests/`.

use crate::layout::{
    checked_rem, is_power_of_two_u32, u32_to_u64, u32_to_usize, u64_to_u32_checked, usize_to_u64,
};
use crate::profile::{read_field, response_method_ok};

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
        0x7fff_ffff_ffff_ffff,
        0x8000_0000_0000_0000,
        0x8000_0000_0000_0001,
        0x8000_0000_0000_0005,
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
        0x8000_0000_0000_0001,
        0x8000_0000_0000_0005,
        0xffff_ffff_ffff_fffe,
        u64::MAX,
    ];
    for value in values {
        for divisor in divisors {
            assert_eq!(checked_rem(value, divisor), value.checked_rem(divisor));
        }
    }
}

#[test]
fn widening_and_power_of_two_helpers_match_core() {
    for value in [0u32, 1, 2, 3, 4, 7, 8, 15, 16, 0x8000_0000, u32::MAX] {
        assert_eq!(u32_to_u64(value), u64::from(value));
        assert_eq!(u32_to_usize(value), usize::try_from(value).unwrap());
        assert_eq!(is_power_of_two_u32(value), value.is_power_of_two());
    }
    for value in [0usize, 1, 48, 8192, usize::MAX] {
        assert_eq!(usize_to_u64(value), u64::try_from(value).unwrap());
    }
    assert_eq!(u64_to_u32_checked(0), Some(0));
    assert_eq!(u64_to_u32_checked(u64::from(u32::MAX)), Some(u32::MAX));
    assert_eq!(u64_to_u32_checked(u64::from(u32::MAX) + 1), None);
    assert_eq!(u64_to_u32_checked(u64::MAX), None);
}

#[test]
fn read_field_rejects_truncated_and_oob_slices() {
    assert_eq!(read_field(&[], 0, 1), None);
    assert_eq!(read_field(&[], 29, 1), None);
    assert_eq!(read_field(&[0u8; 30], 29, 2), None);
    assert_eq!(read_field(&[0u8; 31], 30, 2), None);
    assert_eq!(read_field(&[0u8; 47], 47, 1), None);
    assert_eq!(read_field(&[0u8; 48], 47, 1), Some(0));
    assert_eq!(read_field(&[0x12, 0x34, 0x56, 0x78], 1, 2), Some(0x3456));
    assert!(!response_method_ok(&[]));
    assert!(!response_method_ok(&[0u8; 47]));
}
