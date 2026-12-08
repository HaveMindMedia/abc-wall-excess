#!/usr/bin/env python3
"""Clock layers and second landings for 'The Wall Excess' v1.1. Exact integers; sympy factors.
Family 1 + (r^m - 1) = r^m. Layer d of base r: blocks whose first landing on r^n - 1 is at n = d."""
import math
from sympy import factorint, primerange, n_order, isprime

def v(p, n):
    t = 0
    while n % p == 0:
        n //= p; t += 1
    return t

def R(n):
    r = 1
    for p in factorint(n): r *= p
    return r

BASES = (2, 3, 5, 6, 7, 10)

# 1. heavy sums to 10^5: which seats are closed twice (a <= b)
N = 10**5
rad = [1] * (N + 1)
for p in primerange(2, N + 1):
    for m in range(p, N + 1, p):
        rad[m] *= p
pat = {}
two = {"a": 0, "b": 0, "c": 0}
heavy = 0
for c in range(3, N + 1):
    rc = rad[c]
    for a in range(1, c // 2 + 1):
        if rad[a] * rc >= c: continue
        b = c - a
        if rad[a] * rad[b] * rc >= c or math.gcd(a, b) != 1: continue
        heavy += 1
        key = "".join(s for s, n in (("a", a), ("b", b), ("c", c)) if n > rad[n])
        pat[key] = pat.get(key, 0) + 1
        for s, n in (("a", a), ("b", b), ("c", c)):
            if n % 2 == 0: two[s] += 1
        assert c > rad[c] and b > rad[b]   # c and the larger lower seat closed twice
print(f"heavy sums c<={N}: {heavy}; closed twice by seat: {dict(sorted(pat.items()))}; block 2 closes: {two}")

# 2. twice-closing blocks (second landing on the own first landing) below 2*10^6, exhaustive
LIM = 2 * 10**6
for r in BASES:
    found = [p for p in primerange(2, LIM) if r % p and pow(r, p - 1, p * p) == 1]
    print(f"base {r}: twice-closing blocks below {LIM}: " +
          ", ".join(f"{p} (layer {n_order(r, p)})" for p in found))
# spot checks above 2*10^6
for r, p in ((5, 53471161), (6, 3152573), (10, 56598313)):
    print(f"spot base {r}: {p} block {isprime(p)} closes r^(p-1)-1 twice {pow(r, p - 1, p * p) == 1} layer {n_order(r, p)}")

# 3. layer facts on the family, r in BASES, m <= 24: layer divides m, p = 1 mod lcm(d,2) for odd p, +1 wing when 3 | d
bad = 0
for r in BASES:
    for m in range(1, 25):
        for p, t in factorint(r**m - 1).items():
            d = n_order(r, p)
            if m % d: bad += 1
            if p % 2 and (p - 1) % math.lcm(d, 2): bad += 1
            if p >= 5 and d % 3 == 0 and p % 6 != 1: bad += 1
print(f"layer facts, bases {BASES}, m<=24: failures {bad}")
print(f"base 2 layer 29 blocks and wings: " + ", ".join(f"{p} ({'+1' if p % 6 == 1 else '-1'})" for p in sorted(factorint(2**29 - 1))))

# 4. family heights
for r, m in ((7, 4), (3, 10), (3, 5), (2, 18)):
    c = r**m
    h = math.log(c) / math.log(R(r) * R(c - 1))
    print(f"family 1 + ({r}^{m} - 1): R(abc)={R(r) * R(c - 1)} height {h:.6f}")
