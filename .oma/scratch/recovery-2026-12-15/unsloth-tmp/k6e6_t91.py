#!/usr/bin/env python3
"""T91 Phase-B standalone: N_E6(bestD6) measurement (count-only) -- equation-core child evidence.

Independent of the sharded D-side census (bestD6 + cap_bestD6 recomputed here instantly via the
greedy argmin; Phase B loop replicates k6census_t91.py exactly: (B'6) = top-2 of E6 = (q5,q6) via
Q_B fn, self-cap q5 <= 9859 asserted; monotone float pre-gates at i5/i4/i3/i2/i1 (min-T6 configs,
GATE = capf_bestD6*(1+1e-12), margin-sound); exact bignum q6-windows per cell (un = cn*t5d,
ud = cd*t5n, thr = ud//(ud-un)). Output: N_E6 = # E6 with T(E6) <= cap_bestD6 and (B'6).
N6 bracket inputs: N6 >= max(N_D6, N_E6) (bottom6 (B'6)-valid => every feasible D6 has >=1 E6);
N6 <= N_D6 * N_E6 (needs the shard totals from t92).
KEPT as equation-core child evidence; delete when the child resolves.
Companion: k6e6_t91_results.json.
"""
import json, time, bisect
from fractions import Fraction

T0 = time.time()
GUARD = 3600.0
RESULTS = "k6e6_t91_results.json"
def log(msg): print("[%6.1fs] %s" % (time.time()-T0, msg), flush=True)
def elapsed(): return time.time()-T0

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
Fmin = largeU[:845]
assert Fmin[-1] == 7459
CROWN = 14593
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
T2 = num845/(m97*B*PminU(843))
pool_hi = [p for p in largeU if 7459 < p <= CROWN]
assert len(pool_hi) == 765
swapp = [r for r in Fmin if r >= 5021]
assert len(swapp) == 273
bottom6 = pool_hi[:6]
n_sw = len(swapp); m = len(pool_hi)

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

b2cap6 = None
for q5 in pool_hi:
    i = bisect.bisect_right(largeU, q5)
    if i >= len(largeU) or largeU[i] > CROWN: break
    q6 = largeU[i]
    if Fraction(q5-1,q5)*Fraction(q6-1,q6) <= T2: b2cap6 = q5
    else: break
assert b2cap6 == 9859, "b2cap6 failed: %s" % b2cap6
log("R0: b2cap6 == 9859 OK")

# A0 greedy bestD6 (same as k6census_t91 Phase A0, with fallback)
chosen = []
for pos in range(6):
    for cand_i in range(n_sw-1, -1, -1):
        cand = swapp[cand_i]
        if cand in chosen: continue
        trial = sorted(chosen + [cand])
        unused = [x for x in swapp if x not in trial]
        unused.sort(reverse=True)
        comp = sorted(trial + unused[:6-len(trial)])
        if hexa_ok(*comp):
            chosen.append(cand); break
    else:
        chosen = None; break
if chosen is None:
    import itertools
    top12 = sorted(swapp[-12:], reverse=True)
    bestc = None; bestS = None
    for comb in itertools.combinations(top12, 6):
        Sx = Fraction(1)
        for r in comb: Sx *= Fraction(r, r-1)
        if bestS is not None and Sx >= bestS: continue
        if hexa_ok(*sorted(comb)): bestS = Sx; bestc = comb
    assert bestc is not None
    chosen = list(bestc)
bestD6 = tuple(sorted(chosen))
assert hexa_ok(*bestD6)
S_bestD6 = Fraction(1)
for r in bestD6: S_bestD6 *= Fraction(r, r-1)
cap_bestD6 = R / S_bestD6
cn, cd = cap_bestD6.numerator, cap_bestD6.denominator
capf_bestD6 = float(R) / float(S_bestD6)
log("A0: bestD6 = %s ; S = %.17g ; cap_f = %.17g" % (bestD6, float(S_bestD6), capf_bestD6))

# Phase B: N_E6 count-only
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
    if Fq[0]*Fq[1]*Fq[2]*Fq[3]*Fq[i5]*fq6min > GATE6:
        log("q5 monotone break at q5=%d" % q5); break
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
            guardB = True; log("GUARD at (i5=%d,i4=%d): N_E6 so far %d" % (i5, i4, N_E6)); break
    if guardB: break
    if i5 % 25 == 4:
        log("progress i5=%d (q5=%d) N_E6=%d cells+=%d elapsed=%.0fs" % (i5, q5, N_E6, cells_pos, elapsed()))
log("Phase B done%s: N_E6 = %d in %.1fs; cells+ = %d" % (" [GUARD]" if guardB else "", N_E6, time.time()-t, cells_pos))

out = {"meta": {"t": elapsed(), "lease": "86582f51-a63f-45f6-b55a-1c4aad0ed13d",
                "purpose": "N_E6(bestD6) measurement (k6 rung phase B standalone)"},
       "bestD6": list(bestD6), "S_bestD6_f": float(S_bestD6), "cap_bestD6_f": capf_bestD6,
       "N_E6": N_E6, "complete": not guardB, "cells_plus": cells_pos,
       "bracket_note": "N6 >= max(N_D6, N_E6); N6 <= N_D6 * N_E6 (N_D6 from shards, t92)"}
with open(RESULTS, "w") as f: json.dump(out, f, indent=1)
log("DONE -> %s ; N_E6 = %d" % (RESULTS, N_E6))
