/*
 * RANKRING Gift #004 — Pure-Ternary 4D Hamilton Quaternion Multiplier (8 Multiplications, s = 1)
 * File: GIFT/004_quaternions_8_ternary_and_sedenions_107_anatomy/quaternion_mul_8_ternary.c
 * License: Apache-2.0 (Code) / CC0-1.0 (Mathematical Identity)
 *
 * Classical 8-multiplication quaternion algorithms (Howell & Lafon, 1975) require
 * dividing by 2 (`scale = 2`), failing in characteristic 2. Extracted from the
 * (0,0) block (`r = 0..7`) of RANKRING's pure-ternary 16D M_2(H) R = 56 witness,
 * this 8-multiplication identity uses ONLY {-1, 0, +1} with ZERO division (`scale = 1`),
 * holding over every unital ring (including int64_t, GF(2), and noncommutative matrices).
 */

#include <stdint.h>
#include <stdio.h>

void quaternion_mul_8(const int64_t a[4], const int64_t b[4], int64_t out[4]) {
    const int64_t m0 = (a[1] - a[3]) * (b[0] + b[1] + b[2] + b[3]);
    const int64_t m1 = (a[0] + a[1] + a[2] + a[3]) * (b[1]);
    const int64_t m2 = (a[1] - a[2]) * (b[2] - b[3]);
    const int64_t m3 = (a[1]) * (-b[1] - b[2]);
    const int64_t m4 = (-a[0] - a[3]) * (-b[0] - b[1]);
    const int64_t m5 = (a[0]) * (b[0] - b[3]);
    const int64_t m6 = (a[0] + a[2]) * (b[0] - b[1] + b[2] - b[3]);
    const int64_t m7 = (a[0] + a[1] - a[2] - a[3]) * (b[3]);

    out[0] = m2 + m3 + m5 + m7;
    out[1] = m0 + m3 + m4 - m5 - m7;
    out[2] = m1 + m2 + m3 - m5 + m6;
    out[3] = -m1 - m3 + m4 - m5;
}

static void quaternion_mul_ref16(const int64_t a[4], const int64_t b[4], int64_t out[4]) {
    out[0] = a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3];
    out[1] = a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2];
    out[2] = a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1];
    out[3] = a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0];
}

int main(void) {
    int64_t a[4], b[4], got[4], ref[4];
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) {
            for (int t = 0; t < 4; t++) { a[t] = (t == i); b[t] = (t == j); }
            quaternion_mul_8(a, b, got);
            quaternion_mul_ref16(a, b, ref);
            for (int k = 0; k < 4; k++) if (got[k] != ref[k]) return 1;
        }
    }
    uint64_t rng = 0x5608ca11ULL;
    for (int tr = 0; tr < 2000; tr++) {
        for (int t = 0; t < 4; t++) {
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            a[t] = (int64_t)(rng % 20001ULL) - 10000;
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            b[t] = (int64_t)(rng % 20001ULL) - 10000;
        }
        quaternion_mul_8(a, b, got);
        quaternion_mul_ref16(a, b, ref);
        for (int k = 0; k < 4; k++) if (got[k] != ref[k]) return 1;
    }
    printf("QUATERNION_8_TERNARY_C99_OK (64/64 tensor entries + 2000 integer trials)\n");
    return 0;
}
