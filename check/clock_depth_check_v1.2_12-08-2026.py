#!/usr/bin/env python3
"""Digit clocks, depth against size, ceiling by depth: checks for The Wall Excess v1.2. Exact integers; sympy factors."""
from sympy import n_order, primerange, cyclotomic_poly, totient, factorint, Symbol
from math import log, gcd, prod
x=Symbol('x')
def v(p,n):
    k=0
    while n%p==0: n//=p;k+=1
    return k
# T1
bad=0
for r in range(2,60):
  for p in primerange(2,200):
    if r%p==0: continue
    d=n_order(r,p); s=v(p,r**d-1)
    cs=[n_order(r,p**k) for k in range(1,s+2)]
    if cs[:s]!=[d]*s or cs[s]!=p*d: bad+=1;print("T1 bad",r,p)
    # period of 1/N by long division for N=p^(s+1)
    N=p**(s+1); rem=1; seen={}
    i=0
    while rem not in seen: seen[rem]=i; rem=rem*r%N; i+=1
    if i-seen[rem]!=cs[s] or seen[rem]!=0: bad+=1;print("period bad",r,p)
print("T1 bad",bad)
# T2a
C={d:cyclotomic_poly(d,x) for d in range(1,61)}
mx=0;bad=0
for d in range(1,61):
  f=C[d]; ph=int(totient(d))
  for r in range(2,51):
    val=int(f.subs(x,r))
    if not val<4*r**ph: bad+=1
    mx=max(mx,val/r**ph)
print("T2a bound fails",bad,"max ratio",mx)
# P_d | Phi_d and U bound, via primes p<2000
bad=0
for r in range(2,30):
  for d in range(1,25):
    val=int(C[d].subs(x,r)); f=factorint(val)
    Pd=1;U=1;S=0
    for p,e in f.items():
      if r%p and n_order(r,p)==d:
        s=v(p,r**d-1); Pd*=p**s; U*=p**(s-1); S=max(S,s)
        if e!=s: bad+=1
    if val%Pd: bad+=1
    if S and U>1 and not (U**S<=Pd**(S-1) and U*(d+1)<4*r**int(totient(d))): bad+=1;print("T2b",r,d)
print("T2a/b bad",bad)
# T2c
print(239**2+1==2*13**4, n_order(239,13), 18**2+18+1==7**3, n_order(18,7), 19**2-19+1==7**3, n_order(19,7))
print(log(13**3)/(2*log(239)), log(7**2)/(2*log(18)), log(7**2)/(2*log(19)))
R=lambda n: prod(factorint(n))
print(log(239**4)/log(R(239)*R(239**4-1)), factorint(239**4-1))

from sympy import factorint, n_order

def v2_unused(p,n):
    k=0
    while n%p==0: n//=p;k+=1
    return k
def C(r): return 2**(v(2,r+1)-1) if r%2 else 1
cache={}
def F(n):
    if n not in cache: cache[n]=factorint(n)
    return cache[n]
bad=0
for r in (2,3,5,7,10):
  Rr=prod(F(r))
  for m in range(1,41):
    N=r**m-1
    if N<2: continue
    f=F(N); R=prod(f)
    ss={p:v(p,r**n_order(r,p)-1) for p in f}
    S=max(ss.values())
    # B = excess <= C_r m
    B=prod(p**(e-ss[p]) for p,e in f.items())
    if B>C(r)*m or R**S*C(r)*m<N: bad+=1;print("ineq",r,m)
    den=1-log(2*C(r)*m)/(m*log(r)); h=m*log(r)/log(Rr*R)
    if den>0 and not h<S/den: bad+=1;print("height",r,m)
print("T3a bad",bad)
for r,M in ((2,120),(3,120)):
  best=(0,0); Ud=[]
  for m in range(1,M+1):
    f=F(r**m-1); R=prod(f); h=m*log(r)/log(r*R) if r==2 or r==3 else None
    best=max(best,(h,m))
    for p,e in f.items():
      if n_order(r,p)==m and v(p,r**m-1)>=2: Ud.append((m,p))
  print("base",r,"m<=",M,"max height %.6f at m=%d"%best,"U>1 layers",Ud)
