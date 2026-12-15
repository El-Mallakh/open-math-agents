#!/usr/bin/env python3
"""T91: k=6 CENSUS RUNG -- a254576 equation-core child (lease 86582f51), vector (a5) phase 1.

Phase A: N_D6 = # feasible D-6-tuples (hexa_ok over swapp; k5census_t88 gate pattern + one level:
  i1 top5 / i2 top4 / i3 (swapp[-3],swapp[-2],swapp[-1]) / i4 (swapp[-2],swapp[-1]) /
  i5 swapp[-1] constant / i6 binary search monotone). Also r_lo(6), infeasible members (frozen
  core), per-r1 sample, N_D6 growth ratio vs N_D5 = 227,651,584.
Phase A0 (BEFORE A, instant): bestD6 = lexicographic-greedy argmin S (S separates per coordinate,
  monotone decreasing in each r -> greedy top-down is the true argmin): take swapp[-1], then
  largest next with a feasible completion, etc. Robust if Phase A hits its guard late.
Phase B: N_E6(bestD6) MEASUREMENT (count-only, no storage): E6 = (q1..q6) pool_hi ascending,
  (B'6) = top-2 = (q5,q6): (1-1/q5)(1-1/q6) <= T2 [Q_B fn; self-cap q5 <= 9859 assert], and
  T(E6) <= cap_bestD6 := R/S_bestD6. Monotone float pre-gates (min-T6 configs) + exact bignum
  q6-windows per cell (un = cn*t5d, ud = cd*t5n, thr = ud//(ud-un)).
Phase C: N6 bracket: N6 >= max(N_D6 (each feasible D6 has >=1 E6: bottom6 satisfies (B'6) with
  margin), N_E6(bestD6)); N6 <= N_D6 * N_E6. Plus dual-sum FEASIBILITY data for t92: bytes
  estimate N_D6*16*2.5 vs RAM (structured-array in-place-sort plan if tight).
GUARD 7200s (Phase A est 30-60min; Phase B est 1-10min); partial checkpoints.
Regressions: b2cap 9859, b2cap6 self-cap 9859; constants mirror t88/t89/t90 byte-for-byte.

KEPT as equation-core child evidence (t91 k6 rung); delete when the child resolves
(PR filed/merged or lease released). Companion results: k6census_t91_results.json.
"""
import json, time, bisect
import numpy as np
from fractions import Fraction

T0 = time.time()
GUARD = 7200.0
CHECKPOINT = "k6census_t91_ckpt.json"
RESULTS = "k6census_t91_results.json"

def log(msg): print("[%6.1fs] %s" % (time.time()-T0, msg), flush=True)
def elapsed(): return time.time()-T0
def save(obj, path):
    with open(path, "w") as f: json.dump(obj, f, indent=1, default=str)

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

# ---------------- constants (exact; mirrors t88/t89/t90) ----------------
res63 = json.load(open("cnf_bound2_t63_results.json"))
B = Fraction(res63["provenB"])
small97 = [p for p in sieve(541) if 7 <= p <= 541]
assert len(small97) == 97
m97 = Fraction(1)
for p in small97: m97 *= Fraction(p-1,p)

PRIMES = sieve(200000)
largeU = [p for p in PRIMES if p > 541]
Fmin = largeU[:845]
p845 = Fmin[-1]
CROWN = 14593
assert p845 == 7459

def PminU(k):
    r = Fraction(1)
    for p in largeU[:k]: r *= Fraction(p-1,p)
    return r
def M_of(k):
    r = 1
    for p in largeU[:k]: r *= p
    return r

num845 = Fraction(1,3) + Fraction(1, 3*M_of(845))
P0  = PminU(845)
C   = num845/(m97*B)
R   = C/P0
T2  = num845/(m97*B*PminU(843))

pool_hi = [p for p in largeU if p845 < p <= CROWN]
assert len(pool_hi) == 765
r_sw = 5021
swapp = [r for r in Fmin if r >= r_sw]
assert len(swapp) == 273
bottom6 = pool_hi[:6]
bottom5 = pool_hi[:5]
n_sw = len(swapp)
m = len(pool_hi)

PI = [0]*200001
_c = 0
_isp = bytearray(200001)
for p in PRIMES: _isp[p] = 1
for _x in range(200001):
    _c += _isp[_x]; PI[_x] = _c

RN, RD = R.numerator, R.denominator
R_f = float(R)
log("consts: R_f = %.17g ; RN digits = %d" % (R_f, len(str(RN))))

Pconst6 = 1
for q in bottom6: Pconst6 *= (q-1)
Pconst6 *= R.denominator
Qconst6 = 1
for q in bottom6: Qconst6 *= q
Qconst6 *= R.numerator
def hexa_ok(r1,r2,r3,r4,r5,r6):
    return (r1*r2*r3*r4*r5*r6) * Pconst6 <= ((r1-1)*(r2-1)*(r3-1)*(r4-1)*(r5-1)*(r6-1)) * Qconst6

Q_B_cache = {}
def Q_B(q2):
    if q2 in Q_B_cache: return Q_B_cache[q2]
    tn = T2.numerator * q2
    dn = T2.denominator * (q2-1)
    d = dn - tn
    if d <= 0: Q_B_cache[q2] = CROWN
    else:      Q_B_cache[q2] = min(dn // d, CROWN)
    return Q_B_cache[q2]

b2cap = None
for q2 in pool_hi:
    i = bisect.bisect_right(largeU, q2)
    if i >= len(largeU) or largeU[i] > CROWN: break
    q3 = largeU[i]
    if Fraction(q2-1,q2)*Fraction(q3-1,q3) <= T2: b2cap = q2
    else: break
assert b2cap == 9859, "b2cap regression failed: %s" % b2cap
b2cap6 = None
for q5 in pool_hi:
    i = bisect.bisect_right(largeU, q5)
    if i >= len(largeU) or largeU[i] > CROWN: break
    q6 = largeU[i]
    if Fraction(q5-1,q5)*Fraction(q6-1,q6) <= T2: b2cap6 = q5
    else: break
assert b2cap6 == 9859, "b2cap6 consistency failed: %s" % b2cap6
log("Phase R0: b2cap == b2cap6 == 9859 (regressions OK)")

# ---------------- Phase A0: bestD6 via lexicographic greedy (instant, robust) ----------------
# S(D6) = prod r/(r-1) separates per coordinate, strictly decreasing in each r ->
# argmin S = greedily largest feasible tuple (coordinate-wise monotone feasibility).
chosen = []
for pos in range(6):                     # fill from the TOP down
    for cand_i in range(n_sw-1, -1, -1):
        cand = swapp[cand_i]
        if cand in chosen: continue
        # need a completion: fill remaining positions with the largest unused swapp >= ? -
        # feasibility check with best possible partners (largest unused primes)
        trial = sorted(chosen + [cand])
        if len(trial) < 6:
            # complete with the largest unused primes above the current max? partners must be
            # distinct; use largest unused swapp values (S-minimizing completion)
            unused = [x for x in swapp if x not in trial]
            unused.sort(reverse=True)
            comp = trial + unused[:6-len(trial)]
            comp = sorted(comp)
        else:
            comp = trial
        if hexa_ok(*comp):
            chosen.append(cand)
            break
    else:
        chosen = None
        break
if chosen is None:
    # fallback: brute-force top-12 swapp region, S-ordered, first feasible = argmin there
    import itertools
    top12 = sorted(swapp[-12:], reverse=True)
    bestc = None; bestS = None
    for comb in itertools.combinations(top12, 6):
        Sx = Fraction(1)
        for r in comb: Sx *= Fraction(r, r-1)
        if bestS is not None and Sx >= bestS: continue
        if hexa_ok(*sorted(comb)):
            bestS = Sx; bestc = comb
    assert bestc is not None, "bestD6 fallback failed too"
    chosen = list(bestc)
bestD6 = tuple(sorted(chosen))
assert hexa_ok(*bestD6), "bestD6 hexa_ok failed"
S_bestD6 = Fraction(1)
for r in bestD6: S_bestD6 *= Fraction(r, r-1)
cap_bestD6 = R / S_bestD6
cn, cd = cap_bestD6.numerator, cap_bestD6.denominator
capf_bestD6 = R_f / float(S_bestD6)
log("Phase A0: bestD6 = %s ; S_bestD6 = %.17g ; cap_bestD6_f = %.17g"
    % (bestD6, float(S_bestD6), capf_bestD6))
save({"phase":"A0 done","bestD6":list(bestD6),"S_bestD6_f":float(S_bestD6),
      "cap_bestD6_f":capf_bestD6,"t":elapsed()}, CHECKPOINT)

# ---------------- Phase A: N_D6 census (k5census pattern + 1 level) ----------------
Sf1 = [float(Fraction(r, r-1)) for r in swapp]
N_D6 = 0
feas_r1 = set()
per_r1 = {}
t = time.time()
guard_hit = False
s2, s3, s4, s5 = swapp[-2], swapp[-3], swapp[-4], swapp[-5]
top_last = swapp[-1]
for i1 in range(n_sw):
    r1 = swapp[i1]
    rest = [x for j,x in enumerate(swapp) if j != i1]
    top5 = rest[-5:]
    if not hexa_ok(r1, *top5): continue
    feas_r1.add(r1); tot = 0
    for i2 in range(i1+1, n_sw):
        r2 = swapp[i2]
        rest2 = [x for j,x in enumerate(swapp) if j not in (i1,i2)]
        top4 = rest2[-4:]
        if not hexa_ok(r1, r2, *top4): continue
        for i3 in range(i2+1, n_sw-1):
            r3 = swapp[i3]
            if not hexa_ok(r1, r2, r3, s3, s2, top_last): continue
            for i4 in range(i3+1, n_sw-1):
                r4 = swapp[i4]
                if not hexa_ok(r1, r2, r3, r4, s2, top_last): continue
                for i5 in range(i4+1, n_sw-1):
                    r5 = swapp[i5]
                    if not hexa_ok(r1, r2, r3, r4, r5, top_last): continue
                    lo, hi = i5+1, n_sw-1; found = None
                    while lo <= hi:
                        mid = (lo+hi)//2
                        if hexa_ok(r1, r2, r3, r4, r5, swapp[mid]): found = mid; hi = mid-1
                        else: lo = mid+1
                    if found is None: continue
                    tot += n_sw - found
            if elapsed() > GUARD:
                log("Phase A GUARD hit at (i1=%d,i2=%d) r1=%d (N_D6 so far %d); partial" % (i1, i2, r1, N_D6+tot))
                guard_hit = True; break
        if guard_hit: break
    if guard_hit:
        N_D6 += tot; per_r1[r1] = tot; break
    per_r1[r1] = tot
    N_D6 += tot
    if i1 % 40 == 0:
        log("Phase A progress: i1=%d (r1=%d) N_D6=%d distinct_r1=%d elapsed=%.0fs"
            % (i1, r1, N_D6, len(feas_r1), elapsed()))
log("Phase A: N_D6 = %d%s in %.1fs; distinct feasible r1: %d; r_lo(6) = %s"
    % (N_D6, " [GUARD: INCOMPLETE]" if guard_hit else "", time.time()-t,
       len(feas_r1), min(feas_r1) if feas_r1 else None))
infeas = [r for r in swapp if r not in feas_r1]
log("members never in any feasible D6: %s (k5 frozen: [5021,5023,5039,5051,5059,5077,5081,5087])" % infeas[:14])
log("N_D6/N_D5 growth = %.2f (k4->k5 was 12.71)" % (N_D6/227651584 if N_D6 else 0))

# ---------------- Phase B: N_E6(bestD6) measurement (count-only) ----------------
Fq = [float(Fraction(q-1,q)) for q in pool_hi]
QBs = [Q_B(q5) for q5 in pool_hi]
GATE6 = capf_bestD6 * (1.0 + 1e-12)
N_E6 = 0
cells_pos = 0
t = time.time()
guardB = False
for i5 in range(4, m):
    q5 = pool_hi[i5]
    if q5 > b2cap6: break
    if i5+1 >= m: continue
    fq6min = Fq[i5+1]
    qb5 = QBs[i5]
    if qb5 <= q5: continue
    # monotone break over q5: min-T6 (pool0..3, q5, q6min) over cap -> break
    if Fq[0]*Fq[1]*Fq[2]*Fq[3]*Fq[i5]*fq6min > GATE6:
        log("Phase B: q5 monotone break at q5=%d (min-T6 over cap)" % q5)
        break
    for i4 in range(3, i5):
        if Fq[0]*Fq[1]*Fq[2]*Fq[i4]*Fq[i5]*fq6min > GATE6: break
        for i3 in range(2, i4):
            if Fq[0]*Fq[1]*Fq[i3]*Fq[i4]*Fq[i5]*fq6min > GATE6: break
            for i2 in range(1, i3):
                if Fq[0]*Fq[i2]*Fq[i3]*Fq[i4]*Fq[i5]*fq6min > GATE6: break
                f2345 = Fq[i2]*Fq[i3]*Fq[i4]*Fq[i5]
                for i1 in range(0, i2):
                    if Fq[i1]*f2345*fq6min > GATE6: break
                    q1 = pool_hi[i1]; q2 = pool_hi[i2]; q3 = pool_hi[i3]; q4 = pool_hi[i4]
                    # exact q6 window for (q1..q5)
                    t5n = (q1-1)*(q2-1)*(q3-1)*(q4-1)*(q5-1)
                    t5d = q1*q2*q3*q4*q5
                    un = cn * t5d
                    ud = cd * t5n
                    if un >= ud:
                        hi6 = qb5 if qb5 < CROWN else CROWN
                    else:
                        thr = ud // (ud - un)
                        hi6 = thr if thr < qb5 else qb5
                        if hi6 > CROWN: hi6 = CROWN
                    if hi6 <= q5: continue
                    j1 = i5+1
                    j2 = bisect.bisect_right(pool_hi, hi6)
                    cnt = j2 - j1
                    if cnt > 0:
                        cells_pos += 1
                        N_E6 += cnt
        if elapsed() > GUARD:
            guardB = True; log("Phase B GUARD at (i5=%d,i4=%d): N_E6 so far %d" % (i5, i4, N_E6)); break
    if guardB: break
    if i5 % 25 == 4:
        log("Phase B progress: i5=%d (q5=%d) N_E6=%d cells+=%d elapsed=%.0fs" % (i5, q5, N_E6, cells_pos, elapsed()))
log("Phase B: N_E6(bestD6=%s) = %d (%s) in %.1fs; cells+ = %d"
    % (bestD6, N_E6, "GUARD: INCOMPLETE" if guardB else "complete", time.time()-t, cells_pos))

# ---------------- Phase C: bracket + dual-sum feasibility data ----------------
lb_single = max(N_E6, N_D6)          # bottom6 satisfies (B'6) with margin -> every D6 has >=1 E6
ub = N_D6 * N_E6
bytes_peak_est = int(N_D6 * 16 * 2.5)
log("Phase C: N6 bracket [%d, %d] ; dual-sum bytes peak est = %.1f GB (RAM avail was 68.6 GB @19:39Z)"
    % (lb_single, ub, bytes_peak_est/1e9))

out = {
 "meta": {"t": elapsed(), "lease": "86582f51-a63f-45f6-b55a-1c4aad0ed13d",
          "builds_on": "t88 N_D5=227651584; t90 N5=1635595374886997",
          "purpose": "k6 rung: N_D6 census + bestD6 + N_E6 measurement + N6 bracket + t92 dual-sum memory plan"},
 "regressions": {"b2cap_q2": b2cap, "b2cap6_q5": b2cap6},
 "N_D6": N_D6, "N_D6_complete": not guard_hit,
 "N_D6_growth_vs_N_D5": round(N_D6/227651584, 2) if N_D6 else None,
 "r_lo_6": (min(feas_r1) if feas_r1 else None),
 "infeasible_members_k6": infeas,
 "distinct_feasible_r1": len(feas_r1),
 "per_r1_counts_sample": {str(k): per_r1[k] for k in list(per_r1)[:5]},
 "bestD6": list(bestD6), "S_bestD6_f": float(S_bestD6), "cap_bestD6_f": capf_bestD6,
 "N_E6_bestD6": N_E6, "N_E6_complete": not guardB, "cells_plus": cells_pos,
 "N6_bracket": {"lower": lb_single, "upper": ub,
                "statement": "N6 in [%d, %d] (lower: bottom6 (B'6)-valid => every D6 has >=1 E6; N_E6(bestD6) single-D floor)" % (lb_single, ub)},
 "dualsum_feasibility_t92": {"bytes_peak_est_GB": round(bytes_peak_est/1e9, 1),
                             "note": "structured-array in-place sort plan if > RAM; else standard t90 design"},
}
save(out, RESULTS)
log("DONE -> %s" % RESULTS)
