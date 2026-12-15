#!/usr/bin/env python3
"""T88 addendum: EXACT N_D5 (feasible D-5-tuples at shell 845) -- ladder rung k=4 -> k=5,
same machinery as k4census_t86.py (cell prefilter + binary search on the last member,
exact integer cross-multiplication, 1200s guard like k4's 900s).
D-feasibility(k=5): S(D)*Tmin(5) <= R (bottom-5 E-5-tuple {7477,7481,7487,7489,7491} satisfies
(B'5) with margin => D-feasibility <=> some E5 works). Also r_lo(5) (frozen-core expansion at k=5),
members never in any feasible D5, distinct feasible r1, per-r1 sample counts.
Context: k_max_set = 19 (t86 set-level K-CAP theorem); N_D3=860,277 / N_D4=17,914,122 banked.
KEPT as equation-core child evidence (t88 k5 ladder); delete when the child resolves
(PR filed/merged or lease released). Companion results: k5census_t88_results.json.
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
assert len(small97) == 97
m97 = Fraction(1)
for p in small97: m97 *= Fraction(p-1,p)
PRIMES = sieve(200000)
largeU = [p for p in PRIMES if p > 541]
Fmin = largeU[:845]; p845 = Fmin[-1]; assert p845 == 7459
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
pool_hi = [p for p in largeU if p845 < p <= 14593]
assert len(pool_hi) == 765
swapp = [r for r in Fmin if r >= 5021]
assert len(swapp) == 273
bottom5 = pool_hi[:5]

Pconst = 1
for q in bottom5: Pconst *= (q-1)
Pconst *= R.denominator
Qconst = 1
for q in bottom5: Qconst *= q
Qconst *= R.numerator
log("consts ready (P,Q ~ %d digits)" % len(str(Qconst)))

def penta_ok(r1,r2,r3,r4,r5):
    return (r1*r2*r3*r4*r5)*Pconst <= ((r1-1)*(r2-1)*(r3-1)*(r4-1)*(r5-1))*Qconst

# regression: k=5 feasibility of the k=4-best corner must imply k=4-style structure;
# sanity: bestD5 corner (top-5 swapp) feasible? (Smin(5)*Tmin(5) <= R since kcap_set=19)
top5 = swapp[-5:]
assert penta_ok(*top5), "top-5 swapp corner infeasible?!"
bot5 = bottom5
def Smin(k):
    r = Fraction(1)
    for x in swapp[::-1][:k]: r *= Fraction(x, x-1)
    return r
def Tmin(k):
    r = Fraction(1)
    for q in pool_hi[:k]: r *= Fraction(q-1,q)
    return r
assert Smin(5)*Tmin(5) <= R < Smin(20)*Tmin(20)
log("sanity: Smin(5)*Tmin(5) <= R < Smin(20)*Tmin(20) OK (kcap_set=19 context)")

n = len(swapp)
N_D5 = 0
feas_r1 = set()
per_r1 = {}
t = time.time()
guard_hit = False
for i1 in range(n):
    r1 = swapp[i1]
    rest = [x for j,x in enumerate(swapp) if j != i1]
    top4 = rest[-4:]
    if not penta_ok(r1, *top4): continue
    feas_r1.add(r1); tot = 0
    for i2 in range(i1+1, n):
        r2 = swapp[i2]
        rest2 = [x for j,x in enumerate(swapp) if j not in (i1,i2)]
        top3 = rest2[-3:]
        if not penta_ok(r1, r2, *top3): continue
        for i3 in range(i2+1, n-1):
            r3 = swapp[i3]
            if not penta_ok(r1, r2, r3, swapp[-2], swapp[-1]): continue
            for i4 in range(i3+1, n-1):
                r4 = swapp[i4]
                if not penta_ok(r1, r2, r3, r4, swapp[-1]): continue
                lo, hi = i4+1, n-1; found = None
                while lo <= hi:
                    mid = (lo+hi)//2
                    if penta_ok(r1, r2, r3, r4, swapp[mid]): found = mid; hi = mid-1
                    else: lo = mid+1
                if found is None: continue
                tot += n - found
    per_r1[r1] = tot
    N_D5 += tot
    if time.time()-t > 1200:
        log("  !! time guard 1200s hit at r1=%d (incomplete)" % r1); guard_hit = True; break
log("N_D5 = %d exact feasible D-5-tuples in %.1fs%s; distinct feasible r1: %d; r_lo(5) = %s" %
    (N_D5, time.time()-t, " [GUARD-HIT: INCOMPLETE]" if guard_hit else "",
     len(feas_r1), min(feas_r1) if feas_r1 else None))
infeas = [r for r in swapp if r not in feas_r1]
log("members never in any feasible D5: %s (k=3 frozen: [5021,5023,5039]; k=4 adds 5051)" % infeas[:12])
log("per-r1 first5: %s" % {k: per_r1[k] for k in list(per_r1)[:5]})
out = {"N_D5": N_D5, "complete": not guard_hit,
       "r_lo_5": (min(feas_r1) if feas_r1 else None),
       "infeasible_members_k5": infeas, "distinct_feasible_r1": len(feas_r1),
       "per_r1_counts_sample": {str(k): per_r1[k] for k in list(per_r1)[:5]},
       "elapsed_s": round(time.time()-t,1)}
json.dump(out, open("k5census_t88_results.json","w"), indent=1)
log("DONE -> k5census_t88_results.json")
