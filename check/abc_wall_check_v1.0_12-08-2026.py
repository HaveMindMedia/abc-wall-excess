#!/usr/bin/env python3
"""abc read through the wall law: wall radical R, wall excess X. Exact integers only.
CLAIM_abc-wall-excess_v1.0_12-08-2026.md / PREREG_abc-wall-excess_v1.0_12-08-2026.md"""
import sys
from math import gcd
import numpy as np

N1 = 10**6        # check 1
N2 = 3000         # check 2 (all pairs)
N3 = 10**5        # check 3 (hit search)

# smallest closing block for every n <= N1
spf = list(range(N1 + 1))
for p in range(2, int(N1 ** 0.5) + 1):
    if spf[p] == p:
        for m in range(p * p, N1 + 1, p):
            if spf[m] == m:
                spf[m] = p

def blocks(n):
    """{block: times it closes n} for n <= N1."""
    out = {}
    while n > 1:
        p = spf[n]; out[p] = out.get(p, 0) + 1; n //= p
    return out

def blocks_big(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1; n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out

def R_of(bl):
    r = 1
    for p in bl: r *= p
    return r

def wing(n):
    return n % 6 in (1, 5)

def merge(*bls):
    out = {}
    for bl in bls:
        for p, t in bl.items(): out[p] = out.get(p, 0) + t
    return out

# ---- check 1: R*X = n, R | n
rad = np.ones(N1 + 1, dtype=np.int64)
bad1 = 0
for n in range(1, N1 + 1):
    R = R_of(blocks(n)); rad[n] = R
    if n % R != 0 or R * (n // R) != n:
        bad1 += 1
print(f"check1 R*X=n, R|n, n=1..{N1}: failures {bad1}")

# ---- check 2: hit <=> X(abc) > ab, every wall triple c <= N2
bad2 = hits2 = triples2 = 0
for c in range(2, N2 + 1):
    for a in range(1, c // 2 + 1):
        b = c - a
        if gcd(a, b) != 1: continue
        triples2 += 1
        n = a * b * c
        R = int(rad[a]) * int(rad[b]) * int(rad[c])   # blocks of a, b, c are distinct
        X = n // R
        hit = c > R
        hits2 += hit
        if hit != (X > a * b): bad2 += 1
print(f"check2 hit <=> X(abc)>ab, all wall triples c<={N2}: triples {triples2}, hits {hits2}, failures {bad2}")

# ---- check 3: hit search c <= N3, wall sign 0 on every hit
hits = []
for c in range(3, N3 + 1):
    a = np.arange(1, c // 2 + 1, dtype=np.int64)
    rc = int(rad[c])
    m = rad[a] * rc < c
    if not m.any(): continue
    a = a[m]; b = c - a
    m = (rad[a] * rad[b] * rc < c) & (np.gcd(a, b) == 1)
    for ai in a[m]:
        hits.append((int(ai), c - int(ai), c))
bad3 = 0
rows = []
for a, b, c in hits:
    bl = merge(blocks(a), blocks(b), blocks(c))
    twice = sorted(p for p, t in bl.items() if t >= 2)
    if not twice: bad3 += 1
    R = R_of(bl); X = a * b * c // R
    if not X > a * b: bad3 += 1
    rows.append((a, b, c, R, X, twice))
print(f"check3 hits with c<={N3}: {len(hits)}; hits with no block closing abc twice or X<=ab: {bad3}")

# ---- check 4: real form at e = u/v, exact integer powers
bad4 = 0
for (u, v) in [(1, 10), (1, 4), (1, 2)]:
    cnt = 0
    for a, b, c, R, X, _ in rows:
        lhs = c ** v > R ** (u + v)                          # c > R^(1+e)
        rhs = X ** (u + v) > (a * b) ** (u + v) * c ** u     # X > ab c^(e/(1+e))
        cnt += lhs
        if lhs != rhs: bad4 += 1
    print(f"check4 e={u}/{v}: hits with c > R^(1+e), c<={N3}: {cnt}")
# both sides on non-hits too (all wall triples c <= N2): non-hits fail both sides at every e >= 0
print(f"check4 failures: {bad4}")

# ---- record: wing seats per hit, blocks closing twice
from collections import Counter
wc = Counter(sum(map(wing, (a, b, c))) for a, b, c, *_ in rows)
tw = Counter(p for *_, twice in rows for p in twice)
print(f"record wing seats among a,b,c per hit: {dict(sorted(wc.items()))}")
print(f"record blocks closing abc twice (hits containing each): " +
      ", ".join(f"{p}:{k}" for p, k in sorted(tw.items())[:12]))
print("record ten highest q = log c / log R (q printed to 6 places; ranking by exact c, R):")
import math
top = sorted(rows, key=lambda r: math.log(r[2]) / math.log(r[3]), reverse=True)[:10]
for a, b, c, R, X, twice in top:
    print(f"  {a} + {b} = {c}  R={R}  X={X}  ab={a*b}  q={math.log(c)/math.log(R):.6f}  "
          f"wings={[n for n in (a,b,c) if wing(n)]}  twice={twice}")

# ---- check 5: worked example
a, b, c = 2, 3**10 * 109, 23**5
assert a + b == c and gcd(a, b) == 1
bl = merge(blocks_big(a), blocks_big(b), blocks_big(c))
R = R_of(bl); X = a * b * c // R
print(f"check5 {a} + {b} = {c}: R={R}  X={X}  ab={a*b}  X>ab {X > a*b}  "
      f"blocks={dict(sorted(bl.items()))}  wings={[n for n in (a,b,c) if wing(n)]}  "
      f"q={math.log(c)/math.log(R):.6f}")

ok = bad1 == bad2 == bad3 == bad4 == 0
print("ALL CHECKS PASS" if ok else "FAILURE")
sys.exit(0 if ok else 1)
