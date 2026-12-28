/*
 * Alien Arena Victor's Gift #001 — Pure-Ternary 8D Octonion Multiplier (27 Multiplications)
 * File: GIFT/001_octonions_27_ternary_kernel/octonion_mul_27.c
 * License: Apache-2.0 (Code) / CC0-1.0 (Mathematical Formula)
 *
 * Drop-in, zero-division, pure-ternary {-1, 0, +1} octonion product out = a * b
 * discovered live in Chrome at 10:23 PM PT (2026-12-27) and certified in
 * zero-Mathlib Lean 4 (`[propext]` only, `lean/sample_proofs/oct_z1_r27_ternary.lean`).
 *
 * Properties:
 *   - Exactly 27 scalar multiplications (vs. 64 schoolbook, 29 prior division-free record)
 *   - Zero divisions, zero bit-shifts, zero constants > 1 (holds over every unital ring,
 *     including integers, modular rings, characteristic 2, and noncommutative matrices)
 *
 * Self-test:
 *   clang -O3 -Wall -Wextra octonion_mul_27.c -o test_oct27 && ./test_oct27
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

void octonion_mul_27(const int64_t a[8], const int64_t b[8], int64_t out[8]) {
    const int64_t m00 = (-a[1] + a[2] - a[3] + a[5] + a[6]) * (b[5] - b[7]);
    const int64_t m01 = (a[3] - a[5]) * (b[1] - b[2] + b[4] - b[7]);
    const int64_t m02 = (-a[0] - a[1] + a[2] - a[3] + a[6] - a[7]) * (-b[4] + b[5] + b[6] - b[7]);
    const int64_t m03 = (a[1] + a[3] - a[5] - a[6]) * (b[1] - b[3] - b[5] + b[7]);
    const int64_t m04 = (a[0] + a[1]) * (-b[0] - b[1] + b[6] + b[7]);
    const int64_t m05 = (a[0] + a[1] - a[2] + a[3] + a[4] - a[5] - a[6] + a[7]) * (-b[3] + b[5]);
    const int64_t m06 = (a[0] + a[1] - a[2] + a[3] - a[4] + a[5] + a[6] - a[7]) * (b[2] - b[3]);
    const int64_t m07 = (a[0] + a[2]) * (b[7]);
    const int64_t m08 = (a[1] + a[3]) * (b[1] + b[3] - b[4] - b[6]);
    const int64_t m09 = (a[0] + a[4] + a[7]) * (b[5] + b[7]);
    const int64_t m10 = (a[7]) * (b[0]);
    const int64_t m11 = (a[3]) * (b[4]);
    const int64_t m12 = (a[1] - a[5]) * (-b[1] - b[2] - b[5] - b[6]);
    const int64_t m13 = (a[5]) * (-b[2]);
    const int64_t m14 = (a[0] + a[7]) * (b[0] - b[3] + b[5] - b[6]);
    const int64_t m15 = (a[1]) * (b[6]);
    const int64_t m16 = (a[2] - a[3]) * (-b[0] - b[1] - b[4] - b[5]);
    const int64_t m17 = (a[0] + a[1]) * (b[2] - b[3] - b[4] + b[5]);
    const int64_t m18 = (-a[1] - a[3] + a[5]) * (b[1]);
    const int64_t m19 = (a[0] + a[1] - a[2] + a[3] + a[4] - a[5] + a[6] - a[7]) * (b[0] + b[1]);
    const int64_t m20 = (a[2] - a[3]) * (b[2] - b[3] - b[6] + b[7]);
    const int64_t m21 = (a[4] + a[7]) * (b[0] + b[2] - b[5] - b[7]);
    const int64_t m22 = (a[1] + a[3] + a[4] - a[5] - a[6]) * (-b[3]);
    const int64_t m23 = (a[2] - a[7]) * (b[0] + b[3] + b[4] + b[7]);
    const int64_t m24 = (a[0] + a[1] - a[2] + a[3] + a[4] - a[5] - a[6] + a[7]) * (b[3] + b[6]);
    const int64_t m25 = (a[4] - a[5]) * (-b[4] + b[5] - b[6] + b[7]);
    const int64_t m26 = (a[4] - a[5]) * (-b[0] - b[1] - b[2] - b[3]);

    out[0] = m01 + m07 - m09 - m10 - m11 + m13 + m14 - m15 + m18 - m20 + m22 + m24 + m25;
    out[1] = m00 + m01 - m04 + m05 + m07 + m10 - m11 + m13 - m14 + m15 + m18 - m22;
    out[2] = -m00 + m02 - m07 + m10 - m11 + m12 + m13 + m15 + m17 - m18 + m22 + m23 + m24;
    out[3] = -m05 - m07 + m09 + m10 - m11 - m12 - m13 - m15 + m16 + m18 + m22 + m23;
    out[4] = m06 - m07 + m08 + m09 - m10 + m11 + m13 + m15 - m17 + m18 + m20 + m21 + m22;
    out[5] = -m07 - m08 + m09 - m10 - m11 + m13 - m15 - m18 + m21 - m22 + m26;
    out[6] = -m00 + m03 + m04 - m07 + m10 + m11 + m13 - m15 - m16 + m18 + m19 - m22 + m26;
    out[7] = m00 - m03 + m07 + m10 + m11 + m13 - m15 - m18 + m22;
}

/* Reference 64-multiplication Cayley-Graves octonion product (exact target T) */
static const int8_t OCT_T[512] = {
     1,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,
     0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,
     0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,
     0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0, -1,
     0,  1,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,
     0,  0,  0,  1,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,
     0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,
     0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  1,  0,
     0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,
     1,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,
     0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  1,
     0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,
     0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,
     0, -1,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,
     0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0, -1,  0,
     0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,
     0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,
     0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0, -1,
     1,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,
     0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,
     0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,
     0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  1,  0,
     0, -1,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,
     0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,
     0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  1,
     0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,
     0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,
     1,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,
     0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0, -1,  0,
     0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,
     0,  0,  0, -1,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,
     0,  1,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,
};

static void octonion_mul_ref64(const int64_t a[8], const int64_t b[8], int64_t out[8]) {
    for (int k = 0; k < 8; k++) {
        int64_t acc = 0;
        for (int i = 0; i < 8; i++)
            for (int j = 0; j < 8; j++)
                acc += (int64_t)OCT_T[(k * 8 + i) * 8 + j] * a[i] * b[j];
        out[k] = acc;
    }
}

int main(void) {
    int64_t a[8], b[8], got[8], ref[8];
    /* 1. Exhaustive 8x8 basis table check (all 512 tensor entries) */
    for (int i = 0; i < 8; i++) {
        for (int j = 0; j < 8; j++) {
            for (int t = 0; t < 8; t++) { a[t] = (t == i); b[t] = (t == j); }
            octonion_mul_27(a, b, got);
            octonion_mul_ref64(a, b, ref);
            for (int k = 0; k < 8; k++) {
                if (got[k] != ref[k]) { fprintf(stderr, "FAIL basis (%d,%d,%d)\n", i, j, k); return 1; }
            }
        }
    }
    /* 2. Deterministic pseudo-random large integer trials */
    uint64_t rng = 0x271023ca11e7ULL;
    for (int trial = 0; trial < 2000; trial++) {
        for (int t = 0; t < 8; t++) {
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            a[t] = (int64_t)(rng % 20001ULL) - 10000;
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            b[t] = (int64_t)(rng % 20001ULL) - 10000;
        }
        octonion_mul_27(a, b, got);
        octonion_mul_ref64(a, b, ref);
        for (int k = 0; k < 8; k++) {
            if (got[k] != ref[k]) { fprintf(stderr, "FAIL trial %d\n", trial); return 1; }
        }
    }
    printf("OCTONION_27_C99_EXACT_OK (512/512 tensor entries + 2000 integer trials)\n");
    return 0;
}
