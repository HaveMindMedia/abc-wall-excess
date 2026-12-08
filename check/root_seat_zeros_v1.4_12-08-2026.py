#!/usr/bin/env python3
"""Root seats with zero runs, edition v1.4. Exact integers.
1. For every block found by root_seat_zeros_v1.4_12-08-2026.c (p < 10^9, bases 2..12): the depth,
   i.e. how many base-p digits r shares with its root seat; is any depth 3 or more (two zeros)?
2. Product law dep_p(r1 r2) >= min, = min when the depths differ: every r1, r2 in 2..40, odd block p < 1500."""
import sys
def dep(r, p):
    s, M = 0, p
    while pow(r, p - 1, M) == 1:
        s += 1; M *= p
    return s
lines = open(sys.argv[1]).read().split("\n")
top = 0
for ln in lines:
    if not ln.startswith("base"): continue
    head, _, rest = ln.partition(":")
    r = int(head.split()[1]); ps = [int(x) for x in rest.split()]
    ds = [(p, dep(r, p)) for p in ps]
    top = max([top] + [d for _, d in ds])
    print(f"base {r}: " + ", ".join(f"{p} (depth {d})" for p, d in ds))
print(f"deepest block below 10^9 in bases 2..12: depth {top}")
from sympy import primerange
bad = cases = 0
for p in primerange(3, 1500):
    D = {r: dep(r, p) for r in range(2, 41) if r % p}
    for r1 in range(2, 41):
        for r2 in range(r1, 41):
            if r1 % p == 0 or r2 % p == 0: continue
            a, b, c = D[r1], D[r2], dep(r1 * r2, p)
            cases += 1
            if c < min(a, b) or (a != b and c != min(a, b)): bad += 1
print(f"product law: {cases} cases, failures {bad}")
