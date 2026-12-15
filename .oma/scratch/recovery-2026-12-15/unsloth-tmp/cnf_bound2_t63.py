#!/usr/bin/env python3
"""T63d: FIXED multi-clause case-analysis lower bound on boost(O').
Fix vs cnf_bound_t63.py: option-a factor q/(q-1) applied ONLY if q not already in f
(q can already be forced in via an earlier W(q') union: 29 in W(7), 23 in W(11), ...).
Invariant check: provenB(C) <= boost(O'_BnB) = 1.4245 for every C (O' satisfies all clauses).
Purpose: strongest PROVEN density bound for omega>=98 / delete-when E submission filed."""
import json, sys, time
from fractions import Fraction
from functools import reduce
sys.setrecursionlimit(100000)
def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
small97 = [p for p in sieve(541) if 7 <= p <= 541]
prod = lambda fs: reduce(lambda a,b:a*b, fs, Fraction(1))
boost = lambda ps: prod([Fraction(p,p-1) for p in ps])
W = {q:frozenset(w for w in small97 if w!=q and w%q==1) for q in small97}
clauses = sorted(q for q in small97 if W[q])
OB = json.load(open("bstar_t63.json")); UB = Fraction(OB["Bstar"])  # 1.4245... feasible O'
def proven_bound(C):
    states = [(frozenset(), Fraction(1))]
    for q in C:
        nxt = []
        for f, b in states:
            assert b == boost(f) or len(states)==1, "invariant broken"
            # option a: q in O'
            fa = f | {q}
            ba = b * Fraction(q,q-1) if q not in f else b
            nxt.append((fa, ba))
            # option b: W(q) subset O'
            new = W[q] - f
            fb = f | set(W[q]); bb2 = b * (boost(new) if new else Fraction(1))
            nxt.append((fb, bb2))
        states = nxt
    return min(b for _, b in states), min(states, key=lambda x:x[1])[0]
# consistency: O'_BnB satisfies all 29 clauses => provenB(any C) <= boost(O') 
assert all(q in set(OB["Oset"]) or W[q] <= set(OB["Oset"]) for q in clauses)
C = []; bestB = Fraction(1); t0=time.time()
for step in range(14):
    cands = []
    for q in clauses:
        if q in C: continue
        b,_ = proven_bound(C + [q])
        cands.append((b, q))
    b, q = max(cands, key=lambda x: x[0])
    assert b <= UB + Fraction(1,10**6), "consistency violated: %s > %s"%(b,UB)
    if b <= bestB:
        print("no further improvement (best add q=%d -> %.8f <= %.8f); stop"%(q,float(b),float(bestB)))
        break
    C.append(q); bestB = b
    f = proven_bound(C)[1]
    print("step %d: add q=%d -> provenB = %.10f (|chosen|=%d) [%.1fs]"%(step,q,float(b),len(f),time.time()-t0))
print("FINAL provenB = %.12f"%float(bestB), " C =", C)
print("feasible upper bound (B&B O') = %.12f"%float(UB), " => B* in [provenB, UB]")
# recompute k* with the fixed proven bound
PRIMES = sieve(2_000_000); largeU = [p for p in PRIMES if p > 541]
m97 = prod([Fraction(p-1,p) for p in small97])
R97 = reduce(lambda a,p:a*p, small97, 1)
PminU = lambda k: prod([Fraction(p-1,p) for p in largeU[:k]])
nmin98 = R97*547
cap = (Fraction(1,3) + Fraction(1,3*nmin98)) / (m97*bestB)
kstar = next(k for k in range(1,4000) if PminU(k) <= cap)
print("with provenB: cap(P(L)) = %.10f  k* = %d  => omega(n) >= %d, |L| >= %d"%(float(cap),kstar,kstar,kstar))
# also k* with the UB (informational: if B* = UB exactly)
cap2 = (Fraction(1,3) + Fraction(1,3*nmin98)) / (m97*UB)
k2 = next(k for k in range(1,20000) if PminU(k) <= cap2)
print("(if B*=UB: cap=%.10f k*=%d)"%(float(cap2),k2))
json.dump({"provenB":str(bestB),"C":C,"UB":str(UB),"kstar_proven":kstar,"kstar_if_UB":k2},
          open("cnf_bound2_t63_results.json","w"), indent=1)
