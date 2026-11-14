/* Copyright (c) 2026 Contributors to the Eclipse Foundation
 * SPDX-License-Identifier: Apache-2.0
 * Fixture schema, not a generated general C/C++ ABI contract. */
#ifndef UP_WIRE_NATIVE_TELEMETRY_FIXTURE_H
#define UP_WIRE_NATIVE_TELEMETRY_FIXTURE_H
#include <stdint.h>
#include <stddef.h>

typedef struct Telemetry {
    uint32_t sequence;
    int32_t temperature_milli_c;
    uint8_t status;
    uint8_t reserved[3];
} Telemetry;

#ifdef __cplusplus
#include <type_traits>
#define UP_STATIC_ASSERT static_assert
#define UP_ALIGNOF alignof
UP_STATIC_ASSERT(std::is_standard_layout<Telemetry>::value, "standard layout");
UP_STATIC_ASSERT(std::is_trivially_copyable<Telemetry>::value, "plain data");
#else
#define UP_STATIC_ASSERT _Static_assert
#define UP_ALIGNOF _Alignof
#endif
UP_STATIC_ASSERT(sizeof(Telemetry) == 12, "size");
UP_STATIC_ASSERT(UP_ALIGNOF(Telemetry) == 4, "alignment");
UP_STATIC_ASSERT(offsetof(Telemetry, sequence) == 0, "sequence offset");
UP_STATIC_ASSERT(offsetof(Telemetry, temperature_milli_c) == 4, "temperature offset");
UP_STATIC_ASSERT(offsetof(Telemetry, status) == 8, "status offset");
UP_STATIC_ASSERT(offsetof(Telemetry, reserved) == 9, "reserved offset");
#undef UP_STATIC_ASSERT
#undef UP_ALIGNOF
#endif
