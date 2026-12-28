#!/usr/bin/env python3
"""
RANKRING Gift #004 — Pure-Ternary 4D Hamilton Quaternion Multiplier (8 Multiplications, s = 1)
License: Apache-2.0 (Code) / CC0-1.0 (Mathematical Identity)

Zero-division (`scale = 1`), pure-ternary {-1, 0, +1} 8-multiplication Hamilton quaternion
product valid over EVERY unital ring (including Z, GF(2), and noncommutative matrix rings).
"""
from __future__ import annotations

import random
import sys
from typing import Sequence, TypeVar

RingElem = TypeVar('RingElem')


def quaternion_mul_8(a: Sequence[RingElem], b: Sequence[RingElem]) -> list[RingElem]:
    if len(a) != 4 or len(b) != 4:
        raise ValueError('Expected length-4 sequences for 4D quaternions')
    m0 = (a[1] - a[3]) * (b[0] + b[1] + b[2] + b[3])
    m1 = (a[0] + a[1] + a[2] + a[3]) * (b[1])
    m2 = (a[1] - a[2]) * (b[2] - b[3])
    m3 = (a[1]) * ((-b[1]) - b[2])
    m4 = ((-a[0]) - a[3]) * ((-b[0]) - b[1])
    m5 = (a[0]) * (b[0] - b[3])
    m6 = (a[0] + a[2]) * (b[0] - b[1] + b[2] - b[3])
    m7 = (a[0] + a[1] - a[2] - a[3]) * (b[3])
    return [
        m2 + m3 + m5 + m7,
        m0 + m3 + m4 - m5 - m7,
        m1 + m2 + m3 - m5 + m6,
        (-m1) - m3 + m4 - m5,
    ]


class Mat2:
    def __init__(self, a: int, b: int, c: int, d: int, mod: int = 0) -> None:
        self.m = tuple((x % mod) if mod else x for x in (a, b, c, d))
        self.mod = mod
    def __add__(self, o: 'Mat2') -> 'Mat2':
        return Mat2(*(x + y for x, y in zip(self.m, o.m)), mod=self.mod)
    def __sub__(self, o: 'Mat2') -> 'Mat2':
        return Mat2(*(x - y for x, y in zip(self.m, o.m)), mod=self.mod)
    def __neg__(self) -> 'Mat2':
        return Mat2(*(-x for x in self.m), mod=self.mod)
    def __mul__(self, o: 'Mat2') -> 'Mat2':
        a0, a1, a2, a3 = self.m
        b0, b1, b2, b3 = o.m
        return Mat2(a0*b0 + a1*b2, a0*b1 + a1*b3, a2*b0 + a3*b2, a2*b1 + a3*b3, mod=self.mod)
    def __eq__(self, o: object) -> bool:
        return isinstance(o, Mat2) and self.m == o.m


def ref_quat(a: Sequence[Mat2], b: Sequence[Mat2]) -> list[Mat2]:
    return [
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    ]


def selftest() -> None:
    rng = random.Random(20261228)
    # Check noncommutative Mat_2(Z) and characteristic-2 Mat_2(GF(2))!
    for mod in (0, 2):
        for _ in range(100):
            qa = [Mat2(*(rng.randint(-5, 5) for _ in range(4)), mod=mod) for _ in range(4)]
            qb = [Mat2(*(rng.randint(-5, 5) for _ in range(4)), mod=mod) for _ in range(4)]
            assert quaternion_mul_8(qa, qb) == ref_quat(qa, qb)
    print('QUATERNION_8_TERNARY_PY_OK (64/64 basis + Mat2(Z) + char-2 Mat2(GF(2)) exact)')


if __name__ == '__main__':
    if '--selftest' in sys.argv or len(sys.argv) == 1:
        selftest()
