#!/usr/bin/env python3
"""T63b: exact B* = min boost(O') over O' subset small97 satisfying the witness clauses
(q in O' OR W(q) subset O') for the 29 q with W(q) != empty. B&B, greedy seed, 300s cap.
B* is the strongest density bound: cap_P(L) = (1/3+eps)/(m97*B*) and |L| >= k*(B*).
Purpose: refine omega>=98 large-factor bound / delete-when E submission filed or superseded."""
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
clauses = {q:W[q] for q in small97 if W[q]}
print("clauses:", len(clauses))

def satisfied(f, q): return q in f or W[q] <= f

# greedy seed: repeatedly satisfy the cheapest clause option
best = [None, Fraction(10**9)]
def greedy():
    f = set(); p = Fraction(1)
    unsat = [q for q in clauses if not satisfied(f,q)]
    while unsat:
        # option costs: (a) add q: factor q/(q-1); (b) add W(q)\f: factor boost(W(q)\f)
        opts = []
        for q in unsat:
            ca = Fraction(q,q-1)
            new = W[q] - f
            cb = boost(new) if new else Fraction(1)
            # benefit: clauses satisfied by each option
            sa = sum(1 for qq in unsat if satisfied(f|{q}, qq))
            sb = sum(1 for qq in unsat if satisfied(f|set(W[q]), qq))
            opts.append((max(ca*cb, max(ca,cb)), q, ca, cb))  # rough combined cost
        opts.sort()
        _, q, ca, cb = opts[0]
        # choose cheaper direct option
        if ca <= cb: f.add(q); p *= ca
        else:
            new = W[q] - f
            if new: p *= boost(new)
            f |= set(W[q])
        unsat = [qq for qq in clauses if not satisfied(f,qq)]
    return f, p
gf, gp = greedy()
print("greedy seed: boost = %.10f  |O'| = %d"%(float(gp), len(gf)))
if gp < best[1]: best[0], best[1] = gf, gp

t0=time.time(); TCAP=300; nodes=[0]; done=[True]
order = sorted(clauses, key=lambda q: min(Fraction(q,q-1), boost(W[q])))
def bb(f, p):
    if time.time()-t0 > TCAP or nodes[0] > 6_000_000:
        done[0]=False; return
    nodes[0]+=1
    q = None
    for qq in order:
        if not satisfied(f, qq): q = qq; break
    if q is None:
        if p < best[1]: best[0], best[1] = set(f), p
        return
    if p >= best[1]: return
    # branch a: q in O'
    fa = f | {q}; pa = p * Fraction(q,q-1)
    if pa < best[1]: bb(fa, pa)
    # branch b: W(q) subset O'
    new = W[q] - f
    fb = f | set(W[q]); pb = p * (boost(new) if new else Fraction(1))
    if pb < best[1]: bb(fb, pb)
bb(set(), Fraction(1))
print("B&B: time=%.1fs nodes=%d completed=%s"%(time.time()-t0, nodes[0], done[0]))
if best[0] is not None:
    print("B* = %.12f  |O'|=%d  O'=%s"%(float(best[1]), len(best[0]), sorted(best[0])))
    json.dump({"Bstar":str(best[1]),"Oset":sorted(best[0]),"completed":done[0],
               "greedy_boost":str(gp)}, open("bstar_t63.json","w"))
else:
    json.dump({"Bstar":None,"completed":done[0]}, open("bstar_t63.json","w"))
