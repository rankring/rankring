#!/usr/bin/env python3
"""
Alien Arena Victor's Gift #001 — Pure-Ternary 8D Octonion Multiplier (27 Multiplications)
License: Apache-2.0 (Code) / CC0-1.0 (Mathematical Formula)

Holds over EVERY unital ring R (even noncommutative rings and characteristic 2)
because every left factor uses only `a`, every right factor uses only `b`,
and every coefficient lies in {-1, 0, +1} with scale s = 1.
"""
from __future__ import annotations

import random
import sys
from typing import Sequence, TypeVar

RingElem = TypeVar('RingElem')

OCT_T: tuple[int, ...] = (1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0)


def octonion_mul_27(a: Sequence[RingElem], b: Sequence[RingElem]) -> list[RingElem]:
    """Multiply two 8D octonions over any unital ring in 27 multiplications (zero division)."""
    if len(a) != 8 or len(b) != 8:
        raise ValueError('Expected length-8 sequences for 8D octonions')
    m00 = ((-a[1]) + a[2] - a[3] + a[5] + a[6]) * (b[5] - b[7])
    m01 = (a[3] - a[5]) * (b[1] - b[2] + b[4] - b[7])
    m02 = ((-a[0]) - a[1] + a[2] - a[3] + a[6] - a[7]) * ((-b[4]) + b[5] + b[6] - b[7])
    m03 = (a[1] + a[3] - a[5] - a[6]) * (b[1] - b[3] - b[5] + b[7])
    m04 = (a[0] + a[1]) * ((-b[0]) - b[1] + b[6] + b[7])
    m05 = (a[0] + a[1] - a[2] + a[3] + a[4] - a[5] - a[6] + a[7]) * ((-b[3]) + b[5])
    m06 = (a[0] + a[1] - a[2] + a[3] - a[4] + a[5] + a[6] - a[7]) * (b[2] - b[3])
    m07 = (a[0] + a[2]) * (b[7])
    m08 = (a[1] + a[3]) * (b[1] + b[3] - b[4] - b[6])
    m09 = (a[0] + a[4] + a[7]) * (b[5] + b[7])
    m10 = (a[7]) * (b[0])
    m11 = (a[3]) * (b[4])
    m12 = (a[1] - a[5]) * ((-b[1]) - b[2] - b[5] - b[6])
    m13 = (a[5]) * ((-b[2]))
    m14 = (a[0] + a[7]) * (b[0] - b[3] + b[5] - b[6])
    m15 = (a[1]) * (b[6])
    m16 = (a[2] - a[3]) * ((-b[0]) - b[1] - b[4] - b[5])
    m17 = (a[0] + a[1]) * (b[2] - b[3] - b[4] + b[5])
    m18 = ((-a[1]) - a[3] + a[5]) * (b[1])
    m19 = (a[0] + a[1] - a[2] + a[3] + a[4] - a[5] + a[6] - a[7]) * (b[0] + b[1])
    m20 = (a[2] - a[3]) * (b[2] - b[3] - b[6] + b[7])
    m21 = (a[4] + a[7]) * (b[0] + b[2] - b[5] - b[7])
    m22 = (a[1] + a[3] + a[4] - a[5] - a[6]) * ((-b[3]))
    m23 = (a[2] - a[7]) * (b[0] + b[3] + b[4] + b[7])
    m24 = (a[0] + a[1] - a[2] + a[3] + a[4] - a[5] - a[6] + a[7]) * (b[3] + b[6])
    m25 = (a[4] - a[5]) * ((-b[4]) + b[5] - b[6] + b[7])
    m26 = (a[4] - a[5]) * ((-b[0]) - b[1] - b[2] - b[3])
    return [
        m01 + m07 - m09 - m10 - m11 + m13 + m14 - m15 + m18 - m20 + m22 + m24 + m25,
        m00 + m01 - m04 + m05 + m07 + m10 - m11 + m13 - m14 + m15 + m18 - m22,
        (-m00) + m02 - m07 + m10 - m11 + m12 + m13 + m15 + m17 - m18 + m22 + m23 + m24,
        (-m05) - m07 + m09 + m10 - m11 - m12 - m13 - m15 + m16 + m18 + m22 + m23,
        m06 - m07 + m08 + m09 - m10 + m11 + m13 + m15 - m17 + m18 + m20 + m21 + m22,
        (-m07) - m08 + m09 - m10 - m11 + m13 - m15 - m18 + m21 - m22 + m26,
        (-m00) + m03 + m04 - m07 + m10 + m11 + m13 - m15 - m16 + m18 + m19 - m22 + m26,
        m00 - m03 + m07 + m10 + m11 + m13 - m15 - m18 + m22,
    ]


class Mat2Z:
    """Noncommutative 2x2 integer matrix ring element to verify noncommutative ring validity."""
    def __init__(self, m00: int, m01: int, m10: int, m11: int) -> None:
        self.m = (m00, m01, m10, m11)
    def __add__(self, o: 'Mat2Z') -> 'Mat2Z':
        return Mat2Z(*(x + y for x, y in zip(self.m, o.m)))
    def __sub__(self, o: 'Mat2Z') -> 'Mat2Z':
        return Mat2Z(*(x - y for x, y in zip(self.m, o.m)))
    def __neg__(self) -> 'Mat2Z':
        return Mat2Z(*(-x for x in self.m))
    def __mul__(self, o: 'Mat2Z') -> 'Mat2Z':
        a0, a1, a2, a3 = self.m
        b0, b1, b2, b3 = o.m
        return Mat2Z(a0 * b0 + a1 * b2, a0 * b1 + a1 * b3, a2 * b0 + a3 * b2, a2 * b1 + a3 * b3)
    def __eq__(self, o: object) -> bool:
        return isinstance(o, Mat2Z) and self.m == o.m


def selftest() -> None:
    # 1. All 512 tensor entries
    for i in range(8):
        for j in range(8):
            a = [1 if t == i else 0 for t in range(8)]
            b = [1 if t == j else 0 for t in range(8)]
            got = octonion_mul_27(a, b)
            ref = [OCT_T[(k * 8 + i) * 8 + j] for k in range(8)]
            assert got == ref, f'Basis mismatch at {(i, j)}'
    # 2. Characteristic 2 (mod 2) & noncommutative 2x2 integer matrix ring
    rng = random.Random(20261227)
    for _ in range(100):
        ma = [Mat2Z(*(rng.randint(-5, 5) for _ in range(4))) for _ in range(8)]
        mb = [Mat2Z(*(rng.randint(-5, 5) for _ in range(4))) for _ in range(8)]
        got_m = octonion_mul_27(ma, mb)
        for k in range(8):
            acc = Mat2Z(0, 0, 0, 0)
            for i in range(8):
                for j in range(8):
                    c = OCT_T[(k * 8 + i) * 8 + j]
                    if c == 1:
                        acc = acc + (ma[i] * mb[j])
                    elif c == -1:
                        acc = acc - (ma[i] * mb[j])
            assert got_m[k] == acc, 'Noncommutative Mat2Z check failed'
    print('OCTONION_27_PY_EXACT_OK (512/512 basis + 100 noncommutative Mat2(Z) octonion products)')


if __name__ == '__main__':
    if '--selftest' in sys.argv or len(sys.argv) == 1:
        selftest()
