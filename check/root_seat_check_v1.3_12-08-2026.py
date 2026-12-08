#!/usr/bin/env python3
"""Round 5: root seats. Block p (odd), base r open at p, scale s >= 1.
(A) p^s | r^(p-1) - 1  <=>  r^(p^(s-1)) = r (mod p^s)            [self-landing at scale p^s]
(B) of the p^(s-1)(p-1) open bases mod p^s, exactly p-1 satisfy it, one over each seat mod p
(C) depth of p in base r on its first landing d equals depth on p-1: v_p(r^d - 1) = v_p(r^(p-1) - 1)
Exhaustive, exact integers."""
from sympy import primerange, n_order
def v(p, n):
    t = 0
    while n % p == 0: n //= p; t += 1
    return t
bad = 0; cases = 0
for p in primerange(3, 200):
    for s in range(1, 5 if p < 30 else 3):
        M = p**s
        deep = [r for r in range(1, M) if r % p and pow(r, p - 1, M) == 1]
        self_land = [r for r in range(1, M) if r % p and pow(r, p**(s - 1), M) == r]
        if deep != self_land: bad += 1
        if len(deep) != p - 1 or sorted(r % p for r in deep) != list(range(1, p)): bad += 1
        cases += 1
for r in range(2, 60):
    for p in primerange(3, 400):
        if r % p == 0: continue
        d = n_order(r, p)
        if v(p, r**d - 1) != v(p, r**(p - 1) - 1): bad += 1
        cases += 1
print(f"cases {cases}, failures {bad}")
# root seat of each seat mod p at scale p^4, and base digits shared: base 3, block 11; base 2, block 1093
for r, p in ((3, 11), (2, 1093), (10, 487), (7, 5)):
    s = v(p, pow(r, p - 1, p**6) - 1 if pow(r, p-1, p**6) != 1 else p**6)
    w = pow(r, p**5, p**6)  # root seat of r mod p at scale p^6
    dig = lambda x: [(x // p**i) % p for i in range(6)]
    print(f"base {r} block {p}: depth {s}; base-{p} digits of r {dig(r)} root seat {dig(w)}")
