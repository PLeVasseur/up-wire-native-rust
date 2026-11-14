/* Copyright (c) 2026 Contributors to the Eclipse Foundation
 * SPDX-License-Identifier: Apache-2.0 */
#include "telemetry.h"
#include <stdio.h>
int main(void) {
    const Telemetry value = { UINT32_C(0x01020304), -INT32_C(12500), 2, { 0, 0, 0 } };
    return fwrite(&value, sizeof(value), 1, stdout) == 1 ? 0 : 1;
}
