#!/usr/bin/env python3
"""T86 addendum: EXACT N_D4 (feasible D-4-tuples at shell 845) -- same machinery as
swapbudget3_t86.py Part B, one rung up the census ladder (k=3 -> k=4).
D-feasibility(k=4): S(D)*Tmin(4) <= R (bottom-4 E-triple {7477,7481,7487,7489} satisfies (B'4)
with the same margin => D-feasibility <=> some E4 works). Exact integer cross-multiplied.
Also r_lo(4) = min member over feasible D-4-tuples (k=4 frozen-core expansion) and per-r1 counts.
KEPT as equation-core child evidence (t86); delete when the child resolves (PR filed/merged or
lease released). Companion results: k4census_t86_results.json.
"""
import json, time
from fractions import Fraction

T0 = time.time()
def log(msg): print("[%6.1fs] %s" % (time.time()-T0, msg), flush=True)

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

res63 = json.load(open("cnf_bound2_t63_results.json"))
B = Fraction(res63["provenB"])
small97 = [p for p in sieve(541) if 7 <= p <= 541]
m97 = Fraction(1)
for p in small97: m97 *= Fraction(p-1,p)
PRIMES = sieve(200000)
largeU = [p for p in PRIMES if p > 541]
Fmin = largeU[:845]; p845 = Fmin[-1]; CROWN = 14593
def PminU(k):
    r = Fraction(1)
    for p in largeU[:k]: r *= Fraction(p-1,p)
    return r
def M_of(k):
    r = 1
    for p in largeU[:k]: r *= p
    return r
num845 = Fraction(1,3) + Fraction(1, 3*M_of(845))
P0 = PminU(845); C = num845/(m97*B); R = C/P0
pool_hi = [p for p in largeU if p845 < p <= CROWN]
r_sw = 5021
swapp = [r for r in Fmin if r >= r_sw]
bottom4 = pool_hi[:4]

Pconst = 1
for q in bottom4: Pconst *= (q-1)
Pconst *= R.denominator
Qconst = 1
for q in bottom4: Qconst *= q
Qconst *= R.numerator

def quad_ok(r1,r2,r3,r4):
    return (r1*r2*r3*r4)*Pconst <= ((r1-1)*(r2-1)*(r3-1)*(r4-1))*Qconst

n = len(swapp)
N_D4 = 0
feas_r1 = set()
per_r1 = {}
t = time.time()
for i1 in range(n):
    r1 = swapp[i1]
    rest = [x for j,x in enumerate(swapp) if j != i1]
    top3 = rest[-3:]
    if not quad_ok(r1, top3[0], top3[1], top3[2]): continue
    feas_r1.add(r1); tot = 0
    for i2 in range(i1+1, n):
        r2 = swapp[i2]
        rest2 = [x for j,x in enumerate(swapp) if j not in (i1,i2)]
        top2 = rest2[-2:]
        if not quad_ok(r1, r2, top2[0], top2[1]): continue
        for i3 in range(i2+1, n-1):
            r3 = swapp[i3]
            rest3 = [x for j,x in enumerate(swapp) if j not in (i1,i2,i3)]
            if not quad_ok(r1, r2, r3, rest3[-1]): continue
            lo, hi = i3+1, n-1; found = None
            while lo <= hi:
                mid = (lo+hi)//2
                if quad_ok(r1, r2, r3, swapp[mid]): found = mid; hi = mid-1
                else: lo = mid+1
            if found is None: continue
            tot += n - found
    per_r1[r1] = tot
    N_D4 += tot
    if time.time()-t > 900:
        log("  !! time guard 900s hit at r1=%d (incomplete)" % r1); break
log("N_D4 = %d exact feasible D-4-tuples in %.1fs; distinct feasible r1: %d; r_lo(4) = %s" %
    (N_D4, time.time()-t, len(feas_r1), min(feas_r1) if feas_r1 else None))
infeas = [r for r in swapp if r not in feas_r1]
log("members never in any feasible D4: %s (k=3 frozen: %s)" % (infeas[:10], [5021,5023,5039]))
out = {"N_D4": N_D4, "r_lo_4": (min(feas_r1) if feas_r1 else None),
       "infeasible_members_k4": infeas, "distinct_feasible_r1": len(feas_r1),
       "per_r1_counts_sample": {str(k): v for k, v in list(per_r1.items())[:5]},
       "elapsed_s": round(time.time()-t,1)}
json.dump(out, open("k4census_t86_results.json","w"), indent=1)
log("DONE -> k4census_t86_results.json")
