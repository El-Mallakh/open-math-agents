#!/usr/bin/env python3
"""T90: EXACT N5 VIA DUAL-SUM (k=5 rung) -- a254576 equation-core child (lease 86582f51), vector (a3).

N5 = #{(D5,E5): D5 feasible D-5-tuple (penta_ok over swapp), E5 (B'5)-valid 5-tuple (pool_hi),
     S(D5)*T(E5) <= R}
   = sum_{E5: T(E5) <= cap_bestD5} G(cap(E5)),  G(x) = #{feasible D5: S(D5) <= x},
     cap(E5) = R/T(E5),  cap_bestD5 = R/S_bestD5,  S_bestD5 = min feasible S(D5).
(B'5) = top-2 of E5 = (q4,q5): (1-1/q4)(1-1/q5) <= T2  [same Q_B fn; self-cap q4 <= 9859].
D-side regression: N_D5 = 227,651,584 (k5census_t88, r_lo(5)=5099, frozen core 8 members).
Ladder: N3 = 167,447,032,579 (prime, t88) -> N4 = 26,866,522,430,094 (t89) -> N5 = this.

Method (t89 streaming design, proven): float64 bulk + monotone float pre-gates (margin-sound),
exact bignum q5-windows per cell, searchsorted G over sorted S(D5), margin guard 1e-12 +
exact fits5 boundary walks (nD*dE*RD <= dD*RN*nE). RAM plan: 227.7M tuples -> S float64 1.82GB
+ D uint64 1.82GB (273^5 = 1.48e12 fits); sort peak ~10GB (machine 128GB, verified t90).
Phases: R regressions (b2cap 9859, N_D3 860277, N_E3 4343865) -> A (D5 enumerate+store+sort,
assert 227651584, bestD5 argmin via chunk-min at i5=n-1, self-check 300 unpacks) -> B (streaming
E5 + G accumulation, samples every 25000th cap 400) -> C (a: G(cap(bottom5)) == N_D5 exact-walk;
b: 400 samples pure-exact bisect; d: N5 <= N_D5*N_E5). GUARD 2400s partial checkpoints.

KEPT as equation-core child evidence (t90 exact N5); delete when the child resolves
(PR filed/merged or lease released). Companion results: dualsum_k5_t90_results.json.
t90a: GUARD 2400 run banked partial scale data (dualsum_k5_t90_partial_t90a.json).
t90b: relaunch GUARD 10800 for the FULL exact N5 (progress logs every 25th i4).
"""
import json, time, bisect
import numpy as np
from fractions import Fraction

T0 = time.time()
GUARD = 10800.0   # t90a first run: 2400 (partial banked); t90b relaunch: 10800 for FULL exact N5
CHECKPOINT = "dualsum_k5_t90_ckpt.json"
RESULTS = "dualsum_k5_t90_results.json"

def log(msg): print("[%6.1fs] %s" % (time.time()-T0, msg), flush=True)
def elapsed(): return time.time()-T0
def save(obj, path):
    with open(path, "w") as f: json.dump(obj, f, indent=1, default=str)

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

# ---------------- constants (exact; mirrors t88/t89) ----------------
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
bottom4 = pool_hi[:4]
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

# ---------------- feasibility predicates (banked) ----------------
Pconst3 = 1
for q in bottom3: Pconst3 *= (q-1)
Pconst3 *= R.denominator
Qconst3 = 1
for q in bottom3: Qconst3 *= q
Qconst3 *= R.numerator
def trip_ok(r1, r2, r3):
    return (r1*r2*r3) * Pconst3 <= ((r1-1)*(r2-1)*(r3-1)) * Qconst3

Pconst5 = 1
for q in bottom5: Pconst5 *= (q-1)
Pconst5 *= R.denominator
Qconst5 = 1
for q in bottom5: Qconst5 *= q
Qconst5 *= R.numerator
def penta_ok(r1,r2,r3,r4,r5):
    return (r1*r2*r3*r4*r5) * Pconst5 <= ((r1-1)*(r2-1)*(r3-1)*(r4-1)*(r5-1)) * Qconst5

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
log("Phase R0: b2cap == 9859 (regression OK)")

# ---------------- Phase R1: k=3 D-count regression ----------------
Sf1 = [float(Fraction(r, r-1)) for r in swapp]
nd3 = 0
t = time.time()
for i1 in range(n_sw):
    r1 = swapp[i1]
    rest = [x for j,x in enumerate(swapp) if j != i1]
    top2 = rest[-2:]
    if not trip_ok(r1, top2[0], top2[1]): continue
    for i2 in range(i1+1, n_sw):
        r2 = swapp[i2]
        lo, hi = i2+1, n_sw-1
        found = None
        while lo <= hi:
            mid = (lo+hi)//2
            if trip_ok(r1, r2, swapp[mid]): found = mid; hi = mid-1
            else: lo = mid+1
        if found is None: continue
        nd3 += n_sw - found
assert nd3 == 860277, "N_D3 regression failed: %d" % nd3
log("Phase R1: k=3 D-count == 860277 (regression OK) in %.1fs" % (time.time()-t))

# ---------------- Phase R2: k=3 E-count regression ----------------
S_bestD3 = Fraction(1)
for r in (7451, 7457, 7459): S_bestD3 *= Fraction(r, r-1)
cap3 = R / S_bestD3
c3n, c3d = cap3.numerator, cap3.denominator
ne3 = 0
t = time.time()
for i1 in range(m):
    q1 = pool_hi[i1]
    if i1+2 >= m: break
    n1, n2 = pool_hi[i1+1], pool_hi[i1+2]
    if (q1-1)*(n1-1)*(n2-1)*c3d > q1*n1*n2*c3n: break
    for i2 in range(i1+1, m):
        q2 = pool_hi[i2]
        QB = Q_B(q2)
        if QB <= q2: continue
        hi3 = QB
        wnum = c3n * q1 * q2
        wden = c3d * (q1-1) * (q2-1)
        if wnum < wden:
            qw = wden // (wden - wnum)
            if qw < hi3: hi3 = qw
        if hi3 <= q2: continue
        cnt = PI[min(hi3, CROWN)] - PI[q2]
        if cnt > 0: ne3 += cnt
assert ne3 == 4343865, "N_E3 regression failed: %d" % ne3
log("Phase R2: k=3 E-count == 4343865 (regression OK) in %.1fs" % (time.time()-t))

# k5 D-side cross-regression: banked N_D5 from k5census_t88
k5res = json.load(open("k5census_t88_results.json"))
N_D5_EXPECT = k5res["N_D5"]
assert N_D5_EXPECT == 227651584, "banked N_D5 unexpected: %s" % N_D5_EXPECT
save({"phase":"R done","b2cap":b2cap,"N_D3":nd3,"N_E3":ne3,"N_D5_expect":N_D5_EXPECT,
      "r_lo_5":k5res["r_lo_5"],"t":elapsed()}, CHECKPOINT)
if elapsed() > GUARD:
    log("GUARD hit after Phase R; partial exit"); raise SystemExit(0)

# ---------------- packing / exact fits5 (defined before Phase A for self-check) ----------------
C2 = n_sw*n_sw; C3 = C2*n_sw; C4 = C3*n_sw; C5 = C4*n_sw
def unpackD(didx):
    didx = int(didx)
    i1 = didx // C4; rem = didx % C4
    i2 = rem // C3; rem = rem % C3
    i3 = rem // C2; rem = rem % C2
    i4 = rem // n_sw; i5 = rem % n_sw
    return swapp[i1], swapp[i2], swapp[i3], swapp[i4], swapp[i5]
def unpackE(eidx):
    eidx = int(eidx)
    i1 = eidx // (m*m*m*m); rem = eidx % (m*m*m*m)
    i2 = rem // (m*m*m);   rem = rem % (m*m*m)
    i3 = rem // (m*m);     rem = rem % (m*m)
    i4 = rem // m;         i5 = rem % m
    return pool_hi[i1], pool_hi[i2], pool_hi[i3], pool_hi[i4], pool_hi[i5]
def fits5(didx, eidx):
    """S(D5) <= R/T(E5)  <=>  nD*dE*RD <= dD*RN*nE  (exact ints)."""
    r1,r2,r3,r4,r5 = unpackD(didx)
    q1,q2,q3,q4,q5 = unpackE(eidx)
    nD = r1*r2*r3*r4*r5; dD = (r1-1)*(r2-1)*(r3-1)*(r4-1)*(r5-1)
    nE = q1*q2*q3*q4*q5; dE = (q1-1)*(q2-1)*(q3-1)*(q4-1)*(q5-1)
    return nD*dE*RD <= dD*RN*nE
MARGIN = 1e-14   # t90b: 1e-12 over-triggered at k=5 (S spacing ~2.7e-13 over 227.7M values
                 # -> 24.7% suspicious -> walk-bound). Float err bound ~7.8e-16 (S_f 5-factor
                 # prod 2.8e-16 + capf 5e-16) -> 1e-14 keeps >=12x safety margin; suspicious
                 # rate drops to ~7% (|S-cap|<1e-14 vs spacing 2.7e-13).
Fq = [float(Fraction(q-1,q)) for q in pool_hi]

# ---------------- Phase A: k=5 D-side enumerate + store + sort ----------------
S_capA = 240_000_000
S_arr = np.empty(S_capA, dtype=np.float64)
D_arr = np.empty(S_capA, dtype=np.uint64)
nd = 0
bestS_f = None; bestD = None
top_last = swapp[-1]          # constant partner: i4 <= n-2 => max remaining r = swapp[-1]
t = time.time()
for i1 in range(n_sw):
    r1 = swapp[i1]
    rest = [x for j,x in enumerate(swapp) if j != i1]
    top4 = rest[-4:]
    if not penta_ok(r1, *top4): continue
    sf1 = Sf1[i1]
    for i2 in range(i1+1, n_sw):
        r2 = swapp[i2]
        rest2 = [x for j,x in enumerate(swapp) if j not in (i1,i2)]
        top3 = rest2[-3:]
        if not penta_ok(r1, r2, *top3): continue
        sf12 = sf1 * Sf1[i2]
        for i3 in range(i2+1, n_sw-1):
            r3 = swapp[i3]
            if not penta_ok(r1, r2, r3, swapp[-2], top_last): continue
            sf123 = sf12 * Sf1[i3]
            for i4 in range(i3+1, n_sw-1):
                r4 = swapp[i4]
                if not penta_ok(r1, r2, r3, r4, top_last): continue   # constant-partner gate
                sf1234 = sf123 * Sf1[i4]
                lo, hi = i4+1, n_sw-1
                found = None
                while lo <= hi:
                    mid = (lo+hi)//2
                    if penta_ok(r1, r2, r3, r4, swapp[mid]): found = mid; hi = mid-1
                    else: lo = mid+1
                if found is None: continue
                cnt = n_sw - found
                if nd + cnt > S_capA: raise RuntimeError("S buffer overflow")
                S_arr[nd:nd+cnt] = sf1234 * np.array(Sf1[found:n_sw], dtype=np.float64)
                base4 = ((i1*n_sw + i2)*n_sw + i3)*n_sw + i4
                D_arr[nd:nd+cnt] = (np.uint64(base4*n_sw + found)
                                    + np.arange(cnt, dtype=np.uint64))
                # chunk-min S at the LARGEST r5 = swapp[-1] (factor r/(r-1) decreasing)
                smin_local = sf1234 * Sf1[n_sw-1]
                if bestS_f is None or smin_local < bestS_f:
                    bestS_f = smin_local; bestD = (r1, r2, r3, r4, top_last)
                nd += cnt
            if elapsed() > GUARD:
                log("GUARD hit in Phase A at i1=%d (nd=%d); partial exit" % (i1, nd))
                save({"phase":"A partial","nd":nd,"t":elapsed()}, CHECKPOINT); raise SystemExit(0)
        if elapsed() > GUARD:
            log("GUARD hit in Phase A at (i1=%d,i2=%d) (nd=%d); partial exit" % (i1, i2, nd))
            save({"phase":"A partial","nd":nd,"t":elapsed()}, CHECKPOINT); raise SystemExit(0)
assert nd == N_D5_EXPECT, "N_D5 regression failed: %d vs %d" % (nd, N_D5_EXPECT)
log("Phase A: enumerated %d feasible D-5-tuples (== N_D5 regression %d) in %.1fs"
    % (nd, N_D5_EXPECT, time.time()-t))

assert penta_ok(*bestD), "bestD5 penta_ok failed"
S_bestD5 = Fraction(1)
for r in bestD: S_bestD5 *= Fraction(r, r-1)
log("Phase A: bestD5 = %s ; S_bestD5 = %.17g" % (bestD, float(S_bestD5)))

# self-check BEFORE sorting: random packed indices unpack to feasible tuples with matching S
import random as _rnd
_rnd.seed(84505)
for _t in range(300):
    _i = _rnd.randrange(nd)
    _r = unpackD(int(D_arr[_i]))
    assert penta_ok(*_r), "self-check: unpacked D infeasible at %d" % _i
    _S = 1.0
    for _r_i in _r: _S *= _r_i/(_r_i-1.0)
    assert abs(_S - float(S_arr[_i])) < 1e-12, "self-check: S mismatch at %d" % _i
_pb = ((((swapp.index(bestD[0])*n_sw + swapp.index(bestD[1]))*n_sw + swapp.index(bestD[2]))*n_sw
        + swapp.index(bestD[3]))*n_sw + swapp.index(bestD[4]))
assert unpackD(_pb) == tuple(bestD), "bestD5 packing round-trip failed"
log("Phase A self-check: 300 random unpacks feasible + S-consistent; bestD5 round-trip OK")

order = np.argsort(S_arr[:nd], kind="stable")
S_sorted = np.ascontiguousarray(S_arr[:nd][order])
D_sorted = np.ascontiguousarray(D_arr[:nd][order])
del order, S_arr, D_arr
NS = nd
log("Phase A: S sorted; S_f range [%.15g, %.15g]" % (S_sorted[0], S_sorted[-1]))

cap_bestD5 = R / S_bestD5
cn, cd = cap_bestD5.numerator, cap_bestD5.denominator
capf_bestD5 = R_f / float(S_bestD5)
log("Phase A: cap_bestD5_f = %.17g" % capf_bestD5)
save({"phase":"A done","N_D5":nd,"bestD5":list(bestD),"S_bestD5_f":float(S_bestD5),
      "cap_bestD5_f":capf_bestD5,"S_min":float(S_sorted[0]),"S_max":float(S_sorted[-1]),
      "t":elapsed()}, CHECKPOINT)

# ---------------- Phase B: streaming E5 + G accumulation ----------------
b2cap5 = None
for q4 in pool_hi:
    i = bisect.bisect_right(largeU, q4)
    if i >= len(largeU) or largeU[i] > CROWN: break
    q5 = largeU[i]
    if Fraction(q4-1,q4)*Fraction(q5-1,q5) <= T2: b2cap5 = q4
    else: break
assert b2cap5 == 9859, "b2cap5 consistency failed: %s" % b2cap5
log("Phase B0: (B'5) self-cap q4 <= %d (consistent with b2cap 9859)" % b2cap5)

N5 = 0
N_E5 = 0
n_susp = 0; n_adj = 0
samples = []
samp_stride = 25000; samp_cap = 400; samp_i = 0
QBs = [Q_B(q4) for q4 in pool_hi]
GATE = capf_bestD5 * (1.0 + 1e-12)
t = time.time()
cells_pos = 0
guard_hit = False
for i4 in range(3, m):
    q4 = pool_hi[i4]
    if q4 > b2cap5: break
    if i4+1 >= m: continue
    fq5min = Fq[i4+1]                            # smallest q5 factor (q5 > q4, pool index)
    qb4 = QBs[i4]
    if qb4 <= q4: continue
    # monotone break over q4: min-T5 (pool0,pool1,pool2,q4,q5min) over cap -> break
    if Fq[0]*Fq[1]*Fq[2]*Fq[i4]*fq5min > GATE:
        log("Phase B: q4 monotone break at q4=%d (min-T5 over cap)" % q4)
        break
    for i3 in range(2, i4):
        q3 = pool_hi[i3]
        if Fq[0]*Fq[1]*Fq[i3]*Fq[i4]*fq5min > GATE: break
        for i2 in range(1, i3):
            q2 = pool_hi[i2]
            if Fq[0]*Fq[i2]*Fq[i3]*Fq[i4]*fq5min > GATE: break
            f123 = Fq[i2] * Fq[i3] * Fq[i4]
            for i1 in range(0, i2):
                q1 = pool_hi[i1]
                if Fq[i1]*f123*fq5min > GATE: break
                # exact q5 window for (q1,q2,q3,q4)
                t4n = (q1-1)*(q2-1)*(q3-1)*(q4-1)
                t4d = q1*q2*q3*q4
                un = cn * t4d
                ud = cd * t4n
                if un >= ud:
                    hi5 = qb4 if qb4 < CROWN else CROWN
                else:
                    thr = ud // (ud - un)
                    hi5 = thr if thr < qb4 else qb4
                    if hi5 > CROWN: hi5 = CROWN
                if hi5 <= q4: continue
                j1 = i4+1
                j2 = bisect.bisect_right(pool_hi, hi5)
                cnt = j2 - j1
                if cnt <= 0: continue
                cells_pos += 1
                q5s = pool_hi[j1:j2]
                f1234 = Fq[i1] * f123
                q5a = np.array(q5s, dtype=np.float64)
                T_chunk = f1234 * (q5a - 1.0) / q5a
                capf = R_f / T_chunk
                G = np.searchsorted(S_sorted, capf, side="right")
                susp = np.zeros(cnt, dtype=bool)
                gm1 = np.maximum(G-1, 0)
                susp |= (G > 0) & (capf - S_sorted[gm1] < MARGIN)
                susp |= (G < NS) & (S_sorted[np.minimum(G, NS-1)] - capf < MARGIN)
                si = np.flatnonzero(susp)
                n_susp += int(len(si))
                if len(si):
                    base_e = ((i1*m + i2)*m + i3)*m + i4
                    for s in si:
                        i5 = j1 + int(s)
                        eidx = base_e*m + i5
                        jj = int(G[s])
                        changed = False
                        while jj > 0 and not fits5(D_sorted[jj-1], eidx):
                            jj -= 1; changed = True
                        while jj < NS and fits5(D_sorted[jj], eidx):
                            jj += 1; changed = True
                        if changed: n_adj += 1
                        G[s] = jj
                N5 += int(G.sum())
                N_E5 += cnt
                samp_i += cnt
                if len(samples) < samp_cap and samp_i >= samp_stride:
                    samp_i = 0
                    mid = cnt//2
                    i5 = j1 + mid
                    eidx = (((i1*m + i2)*m + i3)*m + i4)*m + i5
                    Tf = float(f1234 * (q5s[mid]-1.0)/q5s[mid])
                    samples.append((eidx, Tf, int(G[mid])))
        if elapsed() > GUARD:
            guard_hit = True
            log("Phase B GUARD hit at (i4=%d,i3=%d): N_E5 so far %d" % (i4, i3, N_E5))
            break
    if i4 % 10 == 3:
        log("Phase B progress: i4=%d (q4=%d) N_E5=%d N5=%d cells+=%d susp=%d adj=%d elapsed=%.0fs"
            % (i4, q4, N_E5, N5, cells_pos, n_susp, n_adj, elapsed()))
    if guard_hit: break
log("Phase B: streaming done%s in %.1fs; N_E5 = %d ; N5(partial-acc) = %d ; cells+ = %d ; susp = %d ; adj = %d"
    % (" [GUARD: INCOMPLETE]" if guard_hit else "", time.time()-t, N_E5, N5, cells_pos, n_susp, n_adj))

out = {
 "meta": {"t": elapsed(), "lease": "86582f51-a63f-45f6-b55a-1c4aad0ed13d",
          "builds_on": "t88 N3=167447032579; t89 N4=26866522430094; t88 N_D5=227651584",
          "method": "streaming dual-sum N5 = sum_E5 G(R/T(E5)); searchsorted + exact fits5 verification"},
 "regressions": {"b2cap_q2": b2cap, "b2cap5_q4": b2cap5, "N_D3": nd3, "N_E3": ne3,
                 "N_D5": nd, "N_D5_banked_match": nd == N_D5_EXPECT},
 "bestD5": list(bestD), "S_bestD5_f": float(S_bestD5), "cap_bestD5_f": capf_bestD5,
 "N_E5": N_E5, "complete": not guard_hit,
 "two_pointer": {"suspicious": n_susp, "adjustments": n_adj, "margin": MARGIN},
 "samples_collected": len(samples),
}
if not guard_hit:
    # (a) G(cap(bottom5)) == N_D5 by construction (feasibility <=> S <= cap(bottom5))
    tb = 1.0
    for q in bottom5: tb *= (q-1)/q
    capb = R_f / tb
    Gb = int(np.searchsorted(S_sorted, np.array([capb]), side="right")[0])
    jb = Gb; _walkcap = 0
    eidx_b = ((((0*m + 1)*m + 2)*m + 3)*m + 4)
    assert unpackE(eidx_b) == tuple(bottom5), "bottom5 packing bug"
    while jb > 0 and not fits5(D_sorted[jb-1], eidx_b):
        jb -= 1; _walkcap += 1
        if _walkcap > 20000: log("Phase C(a): DOWN walk capped (jb=%d)" % jb); break
    _walkcap = 0
    while jb < NS and fits5(D_sorted[jb], eidx_b):
        jb += 1; _walkcap += 1
        if _walkcap > 20000: log("Phase C(a): UP walk capped (jb=%d)" % jb); break
    check_a = (jb == nd)
    log("Phase C(a): G(cap(bottom5)) float=%d exact-walk=%d vs N_D5=%d : %s"
        % (Gb, jb, nd, "OK" if check_a else "MISMATCH"))
    # (b) pure-exact bisect on samples
    mism = 0
    for (eidx, Tf, Gf) in samples:
        lo, hi = 0, NS
        while lo < hi:
            mid = (lo+hi)//2
            if fits5(D_sorted[mid], eidx): lo = mid+1
            else: hi = mid
        if lo != Gf: mism += 1
    log("Phase C(b): %d sample E5's pure-exact bisect vs accumulated G: %d mismatches" % (len(samples), mism))
    # (d) trivial bound
    bound_ok = N5 <= nd * max(N_E5,1)
    log("Phase C(d): N5 <= N_D5*N_E5 = %d : %s" % (nd*max(N_E5,1), bound_ok))
    out["checks"] = {"a_G_bottom5_eq_ND5": check_a, "b_sample_mismatches": mism,
                     "n_samples": len(samples), "d_bound_ok": bound_ok}
    out["N5_exact"] = N5
    save(out, RESULTS)
    log("DONE -> %s ; N5 = %d" % (RESULTS, N5))
else:
    out["N5_exact"] = None
    save(out, RESULTS)
    log("PARTIAL -> %s (rerun/extend next turn)" % RESULTS)
