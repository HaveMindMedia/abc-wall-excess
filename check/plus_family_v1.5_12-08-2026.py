#!/usr/bin/env python3
"""Duality check: the plus family 1 + r^m = r^m + 1 against the minus family 1 + (r^m - 1) = r^m.
Exact integers, sympy factors. Height = log c / log R(abc)."""
import math
from sympy import factorint
def R(n):
    out = 1
    for p in factorint(n): out *= p
    return out
for r in (2, 3, 5, 7, 10):
    best_minus = best_plus = (0, 0); heavy_minus = heavy_plus = 0
    for m in range(1, 61):
        c = r**m; Rm = R(r) * R(c - 1)
        hm = math.log(c) / math.log(Rm)
        c2 = r**m + 1; Rp = R(r) * R(c2)
        hp = math.log(c2) / math.log(Rp)
        heavy_minus += c > Rm; heavy_plus += c2 > Rp
        best_minus = max(best_minus, (round(hm, 6), m)); best_plus = max(best_plus, (round(hp, 6), m))
    print(f"base {r}, m<=60: minus family heavy {heavy_minus}, top {best_minus}; plus family heavy {heavy_plus}, top {best_plus}")
