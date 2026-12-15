#!/usr/bin/env python3
"""T88: EXACT N3 VIA DUAL-SUM -- a254576 equation-core child (lease 86582f51), queue vector (a').

N3 = #{(D,E): D feasible D-triple (swapp), E (B')-valid E-triple (pool_hi), S(D)*T(E) <= R}
   = sum_E G(cap(E)),  G(x) = #{feasible D: S(D) <= x},  cap(E) = R/T(E).
Collapses the t86/t87 bracket [3320265344, 396038011853] to a single EXACT integer.

Method (bulk in float64, every count exact; boundary safety via exact-integer verification):
  1. Enumerate ALL feasible D-triples exactly (t86 Part B cell machinery + binary search);
     assert count == N_D3 = 860,277 (regression). S_f = float S(D); sort ascending (numpy).
  2. Enumerate ALL (B') E-triples with T(E) <= cap_bestD (t86 Part C cell machinery);
     assert count == N_E(bestD) = 4,343,865 (regression); assert b2cap == 9859.
     Sort ascending by T_f (T ascending <=> cap descending).
  3. Two-pointer: capf = R_f/T_f descending => G_f(E) = bisect is non-increasing; carry pointer.
     Margin guard: |S_f - capf| < 1e-12 (float err ~1.6e-15 worst, 600x margin) => suspicious
     => exact integer verification fits(D,E): nD*dE*RD <= dD*RN*nE with walk adjustment
     (S spacing avg ~7e-10 >> err, so |G_true - G_float| <= 1; walks are 0-2 exact checks).
  4. Independent exact checks: N3 inside t87 bracket (hard assert); G(bottom3) == N_D3;
     400 random E's: PURE-EXACT binary search (20 exact fits checks, no floats) == two-pointer G;
     60 random D's + bestD: t86 cell-mechanism N_E(D) (exact Fractions) == fits-prefix count;
     monotonicity report on float-sorted G.

KEPT as equation-core child evidence (t88 exact N3); delete when the child resolves
(PR filed/merged or lease released). Companion results: dualsum_t88_results.json.
"""
import json, time, bisect, random
import numpy as np
from fractions import Fraction

T0 = time.time()
def log(msg): print("[%6.1fs] %s" % (time.time()-T0, msg), flush=True)

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

# ---------------- constants (exact; mirrors t86 byte-for-byte) ----------------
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
bottom3 = pool_hi[:3]
n_sw = len(swapp)

_isp = bytearray(200001)
for p in PRIMES: _isp[p] = 1
PI = [0]*200001
_c = 0
for _x in range(200001):
    _c += _isp[_x]; PI[_x] = _c
def pi(x):
    if x >= 200000: return len(PRIMES)
    return PI[x] if x >= 0 else 0

RN, RD = R.numerator, R.denominator          # huge exact ints (~10^2900)
R_f = float(R)
log("consts: R_f = %.17g ; RN digits = %d" % (R_f, len(str(RN))))

# ---------------- Part 1: enumerate ALL feasible D-triples (exact) ----------------
Pconst = 1
for q in bottom3: Pconst *= (q-1)
Pconst *= R.denominator
Qconst = 1
for q in bottom3: Qconst *= q
Qconst *= R.numerator

def trip_ok(r1, r2, r3):
    return (r1*r2*r3) * Pconst <= ((r1-1)*(r2-1)*(r3-1)) * Qconst

Sf1 = [float(Fraction(r, r-1)) for r in swapp]      # per-prime float factor r/(r-1)
S_cap = 1_000_000
S_arr = np.empty(S_cap, dtype=np.float64)
D_arr = np.empty(S_cap, dtype=np.uint32)
nd = 0
t = time.time()
for i1 in range(n_sw):
    r1 = swapp[i1]
    rest = [x for j,x in enumerate(swapp) if j != i1]
    top2 = rest[-2:]
    if not trip_ok(r1, top2[0], top2[1]):
        continue
    base1 = i1 * n_sw * n_sw
    sf12 = Sf1[i1]
    for i2 in range(i1+1, n_sw):
        r2 = swapp[i2]
        lo, hi = i2+1, n_sw-1
        found = None
        while lo <= hi:
            mid = (lo+hi)//2
            if trip_ok(r1, r2, swapp[mid]): found = mid; hi = mid-1
            else: lo = mid+1
        if found is None: continue
        cnt = n_sw - found
        if nd + cnt > S_cap: raise RuntimeError("S buffer overflow")
        S_arr[nd:nd+cnt] = (sf12 * Sf1[i2]) * np.array(Sf1[found:n_sw], dtype=np.float64)
        D_arr[nd:nd+cnt] = base1 + i2*n_sw + np.arange(found, n_sw, dtype=np.uint32)
        nd += cnt
assert nd == 860277, "N_D3 regression failed: %d" % nd
log("Part1: enumerated %d feasible D-triples (== N_D3 regression 860277) in %.1fs" % (nd, time.time()-t))

order = np.argsort(S_arr[:nd], kind="stable")
S_sorted = np.ascontiguousarray(S_arr[:nd][order])
D_sorted = np.ascontiguousarray(D_arr[:nd][order])
del order
S_list = S_sorted.tolist()          # python floats for fast two-pointer
NS = nd
log("Part1: S sorted; S_f range [%.15g, %.15g]" % (S_list[0], S_list[-1]))

# ---------------- Part 2: enumerate ALL (B') E-triples with T <= cap_bestD (exact set) ----------------
Q_B_cache = {}
def Q_B(q2):
    if q2 in Q_B_cache: return Q_B_cache[q2]
    tn = T2.numerator * q2
    dn = T2.denominator * (q2-1)
    d = dn - tn
    if d <= 0:
        Q_B_cache[q2] = CROWN
    else:
        Q_B_cache[q2] = min(dn // d, CROWN)
    return Q_B_cache[q2]

b2cap = None
for q2 in pool_hi:
    i = bisect.bisect_right(largeU, q2)
    if i >= len(largeU) or largeU[i] > CROWN: break
    q3 = largeU[i]
    if Fraction(q2-1,q2)*Fraction(q3-1,q3) <= T2: b2cap = q2
    else: break
assert b2cap == 9859, "b2cap regression failed: %s" % b2cap
log("Part2: b2cap == 9859 (regression OK)")

S_bestD = Fraction(1)
for r in (7451, 7457, 7459): S_bestD *= Fraction(r, r-1)
cap_bestD = R / S_bestD
cn, cd = cap_bestD.numerator, cap_bestD.denominator

Fq = np.array([float(Fraction(q-1,q)) for q in pool_hi], dtype=np.float64)
E_cap = 4_500_000
T_arr = np.empty(E_cap, dtype=np.float64)
E_arr = np.empty(E_cap, dtype=np.uint32)
ne = 0
m = len(pool_hi)
t = time.time()
for i1 in range(m):
    q1 = pool_hi[i1]
    if i1+2 >= m: break
    n1, n2 = pool_hi[i1+1], pool_hi[i1+2]
    if (q1-1)*(n1-1)*(n2-1)*cd > q1*n1*n2*cn:
        break
    base1 = i1 * m * m
    f12 = Fq[i1]
    for i2 in range(i1+1, m):
        q2 = pool_hi[i2]
        QB = Q_B(q2)
        if QB <= q2: continue
        hi3 = QB
        wnum = cn * q1 * q2
        wden = cd * (q1-1) * (q2-1)
        if wnum < wden:
            qw = wden // (wden - wnum)
            if qw < hi3: hi3 = qw
        if hi3 <= q2: continue
        cnt = pi(min(hi3, CROWN)) - pi(q2)
        if cnt <= 0: continue
        if ne + cnt > E_cap: raise RuntimeError("E buffer overflow")
        T_arr[ne:ne+cnt] = (f12 * Fq[i2]) * Fq[i2+1:i2+1+cnt]
        E_arr[ne:ne+cnt] = base1 + i2*m + np.arange(i2+1, i2+1+cnt, dtype=np.uint32)
        ne += cnt
assert ne == 4343865, "N_E(bestD) regression failed: %d" % ne
log("Part2: enumerated %d E-triples (== N_E(bestD) regression 4343865) in %.1fs" % (ne, time.time()-t))

order = np.argsort(T_arr[:ne], kind="stable")
T_sorted = np.ascontiguousarray(T_arr[:ne][order])
E_sorted = np.ascontiguousarray(E_arr[:ne][order])
del order, T_arr, E_arr, S_arr, D_arr
T_list = T_sorted.tolist()
NE = ne
assert int(E_sorted[0]) == 0*m*m + 1*m + 2, "bottom3 not first in T-order"
log("Part2: T sorted; T_f range [%.15g, %.15g]; E_sorted[0] == bottom3 packed 767 OK" % (T_list[0], T_list[-1]))

# ---------------- Part 3: two-pointer + exact boundary verification ----------------
def unpackD(didx):
    i1 = didx // (n_sw*n_sw); rem = didx % (n_sw*n_sw)
    return swapp[i1], swapp[rem // n_sw], swapp[rem % n_sw]
def unpackE(eidx):
    i1 = eidx // (m*m); rem = eidx % (m*m)
    return pool_hi[i1], pool_hi[rem // m], pool_hi[rem % m]
def fits(didx, eidx):
    """S(D) <= R/T(E)  <=>  nD*dE*RD <= dD*RN*nE  (exact ints)."""
    r1, r2, r3 = unpackD(int(didx))
    q1, q2, q3 = unpackE(int(eidx))
    nD = r1*r2*r3; dD = (r1-1)*(r2-1)*(r3-1)
    nE = q1*q2*q3; dE = (q1-1)*(q2-1)*(q3-1)
    return nD*dE*RD <= dD*RN*nE

MARGIN = 1e-12
G_arr = np.zeros(NE, dtype=np.int64)
susp = []
j = NS
t = time.time()
S_list_local = S_list
for e in range(NE):
    capf = R_f / T_list[e]
    while j > 0 and S_list_local[j-1] > capf:
        j -= 1
    if j > 0 and capf - S_list_local[j-1] < MARGIN: susp.append(e)
    elif j < NS and S_list_local[j] - capf < MARGIN: susp.append(e)
    G_arr[e] = j
log("Part3: two-pointer done in %.1fs; suspicious (margin<1e-12): %d (%.3f%%)" %
    (time.time()-t, len(susp), 100.0*len(susp)/NE))

n_adj = 0
t = time.time()
for e in susp:
    eidx = int(E_sorted[e])
    jj = int(G_arr[e])
    changed = False
    while jj > 0 and not fits(D_sorted[jj-1], eidx):
        jj -= 1; changed = True
    while jj < NS and fits(D_sorted[jj], eidx):
        jj += 1; changed = True
    if changed: n_adj += 1
    G_arr[e] = jj
log("Part3: exact verification of %d suspicious in %.1fs; adjustments: %d" % (len(susp), time.time()-t, n_adj))

N3 = int(G_arr.sum())
log("Part3: *** EXACT N3 = %d ***" % N3)

# ---------------- Part 4: independent checks ----------------
# (a) bracket containment vs t87 (both ends exact) -- hard assert
res87 = json.load(open("r1refine_t87_results.json"))
lo87 = res87["N3_bracket_final"]["lower"]; hi87 = res87["N3_bracket_final"]["upper"]
assert lo87 <= N3 <= hi87, "N3=%d OUTSIDE t87 bracket [%d, %d]" % (N3, lo87, hi87)
log("Check(a): N3 inside t87 bracket [%d, %d]: OK" % (lo87, hi87))

# (b) G(bottom3) == N_D3
assert int(G_arr[0]) == NS == 860277, "G(bottom3) != N_D3: %d" % int(G_arr[0])
log("Check(b): G(bottom3) == N_D3 == 860277: OK")

# (c) pure-exact binary search for 400 random E's (no floats at all)
random.seed(20261209)
mism_c = 0
for _ in range(400):
    e = random.randrange(NE)
    eidx = int(E_sorted[e])
    q1, q2, q3 = unpackE(eidx)
    nE = q1*q2*q3; dE = (q1-1)*(q2-1)*(q3-1)
    lo, hi = 0, NS                      # exact bisect: first D index with fits(D,E) False
    while lo < hi:
        mid = (lo+hi)//2
        if fits(D_sorted[mid], eidx): lo = mid+1
        else: hi = mid
    if lo != int(G_arr[e]): mism_c += 1
assert mism_c == 0, "pure-exact bisect mismatches: %d" % mism_c
log("Check(c): 400 random E's pure-exact bisect == two-pointer G: OK (0 mismatches)")

# (d) 60 random D's + bestD: t86 cell-mechanism N_E(D) == fits-prefix count
def N_E_cellcap(capD):
    """t86 closed-form exact N_E for cap = R/S(D) (independent code path)."""
    c_n, c_d = capD.numerator, capD.denominator
    cnt = 0
    for i1 in range(m):
        q1 = pool_hi[i1]
        if i1+2 >= m: break
        n1, n2 = pool_hi[i1+1], pool_hi[i1+2]
        if (q1-1)*(n1-1)*(n2-1)*c_d > q1*n1*n2*c_n: break
        for i2 in range(i1+1, m):
            q2 = pool_hi[i2]
            QB = Q_B(q2)
            if QB <= q2: continue
            hi3 = QB
            wnum = c_n * q1 * q2
            wden = c_d * (q1-1) * (q2-1)
            if wnum < wden:
                qw = wden // (wden - wnum)
                if qw < hi3: hi3 = qw
            if hi3 <= q2: continue
            cnt += pi(min(hi3, CROWN)) - pi(q2)
    return cnt

def fits_prefix(D_triple):
    """#{E in enumeration: fits(D,E)} -- float bisect + exact walk."""
    r1, r2, r3 = D_triple
    Sf = float(Fraction(r1, r1-1)) * float(Fraction(r2, r2-1)) * float(Fraction(r3, r3-1))
    capf = R_f / Sf
    k = bisect.bisect_right(T_list, capf)
    # need D packed index for fits(): recompute from triple
    i1 = swapp.index(r1); i2 = swapp.index(r2); i3 = swapp.index(r3)
    didx = i1*n_sw*n_sw + i2*n_sw + i3
    while k > 0 and not fits(didx, int(E_sorted[k-1])): k -= 1
    while k < NE and fits(didx, int(E_sorted[k])): k += 1
    return k

mism_d = 0
t = time.time()
Dsample = [(7451, 7457, 7459)]
while len(Dsample) < 61:
    a = random.randrange(n_sw-2); b = random.randrange(a+1, n_sw-1); c = random.randrange(b+1, n_sw)
    r1, r2, r3 = swapp[a], swapp[b], swapp[c]
    if trip_ok(r1, r2, r3): Dsample.append((r1, r2, r3))
for D in Dsample:
    S = Fraction(1)
    for r in D: S *= Fraction(r, r-1)
    capD = R / S
    a = N_E_cellcap(capD)
    b = fits_prefix(D)
    if a != b:
        mism_d += 1
        log("  MISMATCH D=%s: cell=%d prefix=%d" % (D, a, b))
assert mism_d == 0, "cell-vs-prefix mismatches: %d" % mism_d
log("Check(d): %d D's (incl bestD): cell-mechanism N_E == fits-prefix: OK (%.1fs)" % (len(Dsample), time.time()-t))

# (e) monotonicity report (float-sort ties may cause tiny inversions; informational)
inv = int(np.sum(G_arr[1:] > G_arr[:-1]))
log("Check(e): G inversions along T-order (float ties, informational): %d" % inv)

# ---------------- results ----------------
out = {
  "meta": {"t": round(time.time()-T0,1), "lease": "86582f51-a63f-45f6-b55a-1c4aad0ed13d",
           "builds_on": "r1refine_t87.py bracket [3320265344, 396038011853]",
           "method": "dual-sum N3 = sum_E G(R/T(E)); float two-pointer + exact-integer boundary verification"},
  "regressions": {"N_D3": 860277, "N_E_bestD": 4343865, "b2cap_q2": 9859,
                  "bracket_contained_t87": True, "G_bottom3_eq_ND3": True,
                  "pure_exact_bisect_400E": "0 mismatches", "cell_vs_prefix_61D": "0 mismatches"},
  "N3_exact": N3,
  "N3_t87_bracket_before": {"lower": lo87, "upper": hi87},
  "bracket_collapse_factor": {"lower_side": round(N3/lo87, 3), "upper_side": round(hi87/N3, 3)},
  "two_pointer": {"suspicious_margin_lt_1e-12": len(susp), "suspicious_pct": round(100.0*len(susp)/NE, 4),
                  "exact_adjustments": n_adj, "margin_threshold": MARGIN},
  "G_inversions_informational": inv,
  "trivial_upper_ND3_times_NE": 860277*4343865,
}
json.dump(out, open("dualsum_t88_results.json","w"), indent=1)
log("DONE -> dualsum_t88_results.json")
