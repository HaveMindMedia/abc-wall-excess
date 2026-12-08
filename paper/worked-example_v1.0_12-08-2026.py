#!/usr/bin/env python3
"""Worked examples for 'The Wall Excess'. Exact integers; sympy factors the large seats."""
from math import gcd
from sympy import factorint

def blocks(n):
    return {int(p): int(t) for p, t in factorint(n).items()}

def R(n):
    r = 1
    for p in blocks(n): r *= p
    return r

def X(n): return n // R(n)
def wing(n): return n % 6 in (1, 5)

for a, b in [(1, 8), (1, 4374), (2, 3**10 * 109)]:
    c = a + b
    assert gcd(a, b) == 1
    Rabc = R(a) * R(b) * R(c)
    print(f"{a} + {b} = {c}")
    for name, n in (("a", a), ("b", b), ("c", c)):
        print(f"  {name}={n} blocks={dict(sorted(blocks(n).items()))} R={R(n)} X={X(n)} wing={'yes' if wing(n) else 'no'}")
    print(f"  R(abc)={Rabc} c>R {c > Rabc}  X(abc)={X(a)*X(b)*X(c)} ab={a*b}  X(c)={X(c)} R(a)R(b)={R(a)*R(b)}")
    print(f"  pair excess ab={X(a)*X(b)} ac={X(a)*X(c)} bc={X(b)*X(c)}")

print("family 1 + (3^(2^k) - 1) = 3^(2^k):")
for k in range(1, 7):
    c = 3 ** (2 ** k); b = c - 1
    assert b % 2 ** (k + 2) == 0
    Rabc = R(b) * 3
    print(f"  k={k} 2^(k+2) closes b: yes  R(abc)={Rabc}  c>R {c > Rabc}  c//R={c // Rabc}  bound 2^(k+1)/3 <= c/R: {3 * c >= 2 ** (k + 1) * Rabc}")
