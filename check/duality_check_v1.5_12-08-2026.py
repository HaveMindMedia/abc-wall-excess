#!/usr/bin/env python3
"""Duality and balance checks for edition v1.5. Exact integers."""
import math
from sympy import primerange, n_order
N = 10**5
rad = [1]*(N+1)
for p in primerange(2, N+1):
    for m in range(p, N+1, p): rad[m] *= p
wing = {"a": [0, 0], "b": [0, 0], "c": [0, 0]}   # [+1, -1]
b3 = {"a": 0, "b": 0, "c": 0, "none": 0}
pairside = cbig = H = 0
X = lambda n: n // rad[n]
for c in range(3, N+1):
    for a in range(1, c//2 + 1):
        if rad[a]*rad[c] >= c: continue
        b = c - a
        if rad[a]*rad[b]*rad[c] >= c or math.gcd(a, b) != 1: continue
        H += 1
        for s, n in (("a", a), ("b", b), ("c", c)):
            if n % 6 == 1: wing[s][0] += 1
            elif n % 6 == 5: wing[s][1] += 1
        k = [s for s, n in (("a", a), ("b", b), ("c", c)) if n % 3 == 0]
        b3[k[0] if k else "none"] += 1
        pairside += X(a)*X(b) >= rad[c]
        cbig += X(c) > X(a)*X(b)
tp = sum(w[0] for w in wing.values()); tm = sum(w[1] for w in wing.values())
print(f"heavy {H}; wing seats on 6k+1 {tp}, on 6k-1 {tm}; by seat {wing}")
print(f"block 3 closes {b3}")
print(f"X(a)X(b) >= R(c) in {pairside} of {H}; X(c) > X(a)X(b) in {cbig}")
# plus family: odd p closes r^m+1 iff layer d | 2m and d does not divide m
bad = cases = 0
for r in range(2, 30):
    for p in primerange(3, 200):
        if r % p == 0: continue
        d = n_order(r, p)
        for m in range(1, 40):
            cases += 1
            if ((pow(r, m, p) + 1) % p == 0) != (((2*m) % d == 0) and (m % d != 0)): bad += 1
print(f"plus family landing: {cases} cases, failures {bad}")
# mirror root seat: root seat over p-x = p^s - root seat over x
bad = cases = 0
for p in primerange(3, 100):
    for s in (1, 2, 3):
        M = p**s
        w = {x: pow(x, p**(s-1), M) for x in range(1, p)}   # root seat over x (self-landing power)
        for x in range(1, p):
            cases += 1
            if (w[p-x] + w[x]) % M: bad += 1
print(f"mirror root seats: {cases} cases, failures {bad}")
# plus partner of 1+(3^(2^k)-1): 1 + 3^(2^k)
from sympy import factorint
for k in range(1, 6):
    c = 3**(2**k) + 1; Rr = 3
    for q in factorint(c): Rr *= q
    print(f"1 + 3^{2**k} = {c}: R(abc) = {Rr}, heavy {c > Rr}")
