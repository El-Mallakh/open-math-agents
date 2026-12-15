#!/usr/bin/env python3
"""T63: (1) EXACT one-line kill of the omega=97 branch; (2) omega>=98 large-factor bound
|L| >= k*; (3) branch&bound for the true min-boost CNF bound B* (refines k*).
Chain (omega=97): S=primeFactors(n), A=S cap [7,541], L=S cap (541,inf), O'=small97\A.
 pairwise rigidity => A independent => O' vertex cover => boost(O') >= B (pair-branch min).
 P(A)=m97*boost(O') >= m97*B.  P(L) >= PminU(|L|) >= PminU(97) (|L|<=97, PminU decreasing).
 P(S)=1/3+1/(3n) >= m97*B*PminU(97) > 1/3+1/(3*R97) >= 1/3+1/(3n)  => False.
omega>=98: P(L) <= (1/3+1/(3*R97*547))/(m97*B) =: cap; P(L) >= PminU(|L|) => |L| >= k*
 = min{k : PminU(k) <= cap}.  B* = min over O' satisfying per-q clauses (q in O' or W(q) subset O')
 of boost(O')=prod q/(q-1); B&B with greedy seed, exact if completed.
Purpose: omega=97 kill + omega>=98 structural bound / delete-when E submission filed."""
import json, sys, time
from fractions import Fraction
sys.setrecursionlimit(100000)

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

small97 = [p for p in sieve(541) if 7 <= p <= 541]
PRIMES  = sieve(2_000_000)
largeU  = [p for p in PRIMES if p > 541]   # unbounded universe for omega>=98
assert len(small97)==97
print("small97=%d  primes>541 available=%d (up to 2e6)"%(len(small97),len(largeU)))

prod = lambda fs: __import__("functools").reduce(lambda a,b:a*b, fs, Fraction(1))
one_minus = lambda ps: [Fraction(p-1,p) for p in ps]
boost = lambda ps: prod([Fraction(p,p-1) for p in ps])
m97 = prod(one_minus(small97))
R97 = 1
for p in small97: R97 *= p
print("m97 = %.16f   (R97 has %d digits)"%(float(m97), len(str(R97))))

W = {q:[w for w in small97 if w!=q and w%q==1] for q in small97}
# --- B: pair-branch bound (7,11) as before
q1,q2 = 7,11
b1,b2 = Fraction(q1,q1-1), Fraction(q2,q2-1)
w1,w2 = boost(W[q1]), boost(W[q2])
u12   = boost(sorted(set(W[q1])|set(W[q2])))
B = min(b1*b2, b1*w2, w1*b2, u12)
print("B (pair (7,11) bound) = %.10f  branch=u12:%s"%(float(B), B==u12))

# --- PminU(k): product over k smallest primes > 541
def PminU(k): return prod(one_minus(largeU[:k]))
# --- (1) one-line kill of omega=97
PminU97 = PminU(97)
lhs = m97 * B * PminU97
rhs = Fraction(1,3) + Fraction(1,3*R97)
print("\n[omega=97 ONE-LINER]")
print(" m97*B        = %.10f"%float(m97*B))
print(" PminU(97)    = %.10f"%float(PminU97))
print(" LB = m97*B*PminU(97) = %.10f"%float(lhs))
print(" 1/3 + 1/(3*R97)      = %.12f"%float(rhs))
kill97 = lhs > rhs
print(" KILL holds (exact Fraction):", kill97, " margin = %.3e"%float(lhs-rhs))
# integer certificate: lhs > rhs  <=>  3*R97*num(lhs) ... cross-multiply exactly
# lhs = N/D ; rhs = (R97+1)/(3*R97):  kill <=> 3*R97*N > D*(R97+1)
N,D = lhs.numerator, lhs.denominator
cert97 = 3*R97*N > D*(R97+1)
print(" integer cert 3*R97*num > den*(R97+1):", cert97,
      " digits: num=%d den=%d R97=%d"%(len(str(N)),len(str(D)),len(str(R97))))

# --- (2) omega>=98 bound
nmin98 = R97*547   # n >= product of 98 smallest primes >= 7
cap = (Fraction(1,3) + Fraction(1,3*nmin98)) / (m97*B)
print("\n[omega>=98 LARGE-FACTOR BOUND]")
print(" cap for P(L) = %.10f"%float(cap))
kstar = None
for k in range(1, 4000):
    if PminU(k) <= cap: kstar = k; break
print(" k* = min{k: PminU(k) <= cap} =", kstar, " (=> omega(n) >= %d, |L| >= %d)"%(kstar,kstar))
print(" PminU(k*-1) = %.10f  PminU(k*) = %.10f"%(float(PminU(kstar-1)),float(PminU(kstar))))

# --- (3) B&B for B* (min boost over clause-satisfying O')
clauses = {q: frozenset(W[q]) for q in small97 if W[q]}
print("\n[B* B&B] clauses (q with W(q)!=empty):", len(clauses))
best = [None, Fraction(10**6)]   # (set, boost)
t0=time.time(); TCAP=240; nodes=[0]
def satisfied(f, q):  # clause q satisfied by forced set f
    return q in f or W[q] and set(W[q]) <= f
def bb(f, prod, qidx_list):
    nodes[0]+=1
    if time.time()-t0 > TCAP or nodes[0] > 4_000_000: return
    # find first unsatisfied clause
    q = None
    for qq in qidx_list:
        if not satisfied(f, qq): q = qq; break
    if q is None:
        if prod < best[1]: best[0], best[1] = set(f), prod
        return
    if prod >= best[1]: return
    # branch a: q in O'
    fa = f | {q}; pa = prod * Fraction(q,q-1)
    if pa < best[1]: bb(fa, pa, qidx_list)
    # branch b: W(q) subset O'
    fb = f | set(W[q]); pb = prod * (boost(W[q]) / (boost(W[q] & f) if (boost(W[q]) and (set(W[q])&f)) else 1))
    # simpler: recompute boost of union incrementally
    new = set(W[q]) - f
    if new: pb = prod * boost(new)
    else:   pb = prod
    if pb < best[1]: bb(fb, pb, qidx_list)
order = sorted(clauses, key=lambda q: min(Fraction(q,q-1), boost(W[q])))
bb(set(), Fraction(1), order)
print(" B&B done in %.1fs nodes=%d"%(time.time()-t0, nodes[0]))
if best[0] is not None:
    Bstar = best[1]
    print(" B* found = %.10f  (|O'|=%d)  completed=%s"%(float(Bstar), len(best[0]), time.time()-t0 < TCAP and nodes[0] < 4_000_000))
    if Bstar > B:
        cap2 = (Fraction(1,3) + Fraction(1,3*nmin98)) / (m97*Bstar)
        k2 = next(k for k in range(1,20000) if PminU(k) <= cap2)
        print(" with B*: cap=%.10f  k*=%d"%(float(cap2), k2))
    json.dump({"Bstar":str(Bstar),"Oset":sorted(best[0])}, open("bstar_t63.json","w"))
else:
    print(" B&B found nothing (check)")
json.dump({"B":str(B),"kill97":kill97,"cert97":cert97,"kstar":kstar,
           "m97":str(m97),"PminU97":str(PminU97)}, open("oneliner_t63_results.json","w"), indent=1)
