#!/usr/bin/env python3
"""T89: EXACT N4 VIA DUAL-SUM (k=4 rung) -- a254576 equation-core child (lease 86582f51), vector (a'').

N4 = #{(D4,E4): D4 feasible D-4-tuple (quad_ok over swapp), E4 (B'4)-valid 4-tuple (pool_hi),
     S(D4)*T(E4) <= R}
   = sum_{E4: T(E4) <= cap_bestD4} G(cap(E4)),  G(x) = #{feasible D4: S(D4) <= x},
     cap(E4) = R/T(E4),  cap_bestD4 = R/S_bestD4,  S_bestD4 = min feasible S(D4).
(B'4) = top-2 of E4 = (q3,q4): (1-1/q3)(1-1/q4) <= T2  [same Q_B function, banked t85/t86;
      bottom-4 {7477,7481,7487,7489} satisfies it with margin -- t86 notes line 691].
Exact k=4 layer count; next rung after N3 = 167,447,032,579 (t88, prime).

Method (float64 bulk + monotone float pre-gates with 1e-12 margin; every count exact;
boundary safety via exact-integer fits4 verification):
  Phase R (regressions): b2cap == 9859; k=3 D-count == 860,277; k=3 E-count == 4,343,865.
  Phase A: enumerate ALL feasible D-4-tuples (k4census_t86 quad_ok + binary search, monotone
    in r4; constant-partner trick swapp[-1] for the i3 gate -- no list comps in inner loop);
    store S_f float64 + packed uint64 (273^4 = 5.55e9 > uint32); assert == N_D4 = 17,914,122;
    bestD4 = argmin S = per-chunk min at i4 = n_sw-1 (float argmin + exact Fraction recheck;
    distinct 4-sets differ in S by >= ~1e-7 >> 1e-15 float err); sort -> S_sorted/D_sorted.
  Phase B: STREAMING E4 (no E storage): outer q3 (b2cap4 + monotone break), q2, q1 loops with
    monotone float pre-gates (T increases in each qi; margin-sound skips/breaks); per passing
    cell exact q4 window: u = cap/T3 via bignum (un = cn*t3d, ud = cd*t3n), hi4 =
    min(Q_B(q3), ud//(ud-un) or CROWN, CROWN), cnt = #primes in (q3, hi4]; T chunk floats ->
    capf = R_f/T -> G = np.searchsorted(S_sorted, capf, 'right'); margin guard 1e-12 ->
    suspicious -> exact fits4 walk (nD*dE*RD <= dD*RN*nE); accumulate N4 += G.sum(), N_E4.
    Sample every 25000th E (cap 400) for check (b).
  Phase C: (a) G(cap(bottom4)) == N_D4 (exact-walk fallback); (b) sample E4's PURE-EXACT
    bisect (fits4 only) == accumulated G; (d) N4 <= N_D4 * N_E4.
Checkpoint JSON after each phase; GUARD -> graceful partial exit.

KEPT as equation-core child evidence (t89 exact N4); delete when the child resolves
(PR filed/merged or lease released). Companion results: dualsum_k4_t89_results.json.
"""
import json, time, bisect
import numpy as np
from fractions import Fraction

T0 = time.time()
GUARD = 520.0
CHECKPOINT = "dualsum_k4_t89_ckpt.json"
RESULTS = "dualsum_k4_t89_results.json"

def log(msg): print("[%6.1fs] %s" % (time.time()-T0, msg), flush=True)
def elapsed(): return time.time()-T0
def save(obj, path):
    with open(path, "w") as f: json.dump(obj, f, indent=1, default=str)

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

# ---------------- constants (exact; mirrors t88 byte-for-byte) ----------------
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

# ---------------- feasibility predicates + (B') window (banked) ----------------
Pconst3 = 1
for q in bottom3: Pconst3 *= (q-1)
Pconst3 *= R.denominator
Qconst3 = 1
for q in bottom3: Qconst3 *= q
Qconst3 *= R.numerator
def trip_ok(r1, r2, r3):
    return (r1*r2*r3) * Pconst3 <= ((r1-1)*(r2-1)*(r3-1)) * Qconst3

Pconst4 = 1
for q in bottom4: Pconst4 *= (q-1)
Pconst4 *= R.denominator
Qconst4 = 1
for q in bottom4: Qconst4 *= q
Qconst4 *= R.numerator
def quad_ok(r1,r2,r3,r4):
    return (r1*r2*r3*r4) * Pconst4 <= ((r1-1)*(r2-1)*(r3-1)*(r4-1)) * Qconst4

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
save({"phase":"R done","b2cap":b2cap,"N_D3":nd3,"N_E3":ne3,"t":elapsed()}, CHECKPOINT)
if elapsed() > GUARD:
    log("GUARD hit after Phase R; partial exit"); raise SystemExit(0)

# ---------------- packing / exact fits4 ----------------
C2 = n_sw*n_sw
C3 = C2*n_sw
def unpackD(didx):
    didx = int(didx)
    i1 = didx // C3; rem = didx % C3
    i2 = rem // C2;  rem = rem % C2
    i3 = rem // n_sw; i4 = rem % n_sw
    return swapp[i1], swapp[i2], swapp[i3], swapp[i4]
def unpackE(eidx):
    eidx = int(eidx)
    i1 = eidx // (m*m*m); rem = eidx % (m*m*m)
    i2 = rem // (m*m);   rem = rem % (m*m)
    i3 = rem // m;       i4 = rem % m
    return pool_hi[i1], pool_hi[i2], pool_hi[i3], pool_hi[i4]
def fits4(didx, eidx):
    """S(D4) <= R/T(E4)  <=>  nD*dE*RD <= dD*RN*nE  (exact ints)."""
    r1,r2,r3,r4 = unpackD(didx)
    q1,q2,q3,q4 = unpackE(eidx)
    nD = r1*r2*r3*r4; dD = (r1-1)*(r2-1)*(r3-1)*(r4-1)
    nE = q1*q2*q3*q4; dE = (q1-1)*(q2-1)*(q3-1)*(q4-1)
    return nD*dE*RD <= dD*RN*nE

# ---------------- Phase A: k=4 D-side ----------------
S_capA = 20_000_000
S_arr = np.empty(S_capA, dtype=np.float64)
D_arr = np.empty(S_capA, dtype=np.uint64)
nd = 0
bestS_f = None; bestD = None
top_last = swapp[-1]          # constant partner: i3 <= n_sw-2 => max remaining r = swapp[-1]
t = time.time()
for i1 in range(n_sw):
    r1 = swapp[i1]
    rest = [x for j,x in enumerate(swapp) if j != i1]
    top3 = rest[-3:]
    if not quad_ok(r1, top3[0], top3[1], top3[2]): continue
    sf1 = Sf1[i1]
    for i2 in range(i1+1, n_sw):
        r2 = swapp[i2]
        rest2 = [x for j,x in enumerate(swapp) if j not in (i1,i2)]
        top2b = rest2[-2:]
        if not quad_ok(r1, r2, top2b[0], top2b[1]): continue
        sf12 = sf1 * Sf1[i2]
        base2 = (i1*n_sw + i2)*n_sw
        for i3 in range(i2+1, n_sw-1):
            r3 = swapp[i3]
            if not quad_ok(r1, r2, r3, top_last): continue   # constant-partner gate (monotone)
            sf123 = sf12 * Sf1[i3]
            lo, hi = i3+1, n_sw-1
            found = None
            while lo <= hi:
                mid = (lo+hi)//2
                if quad_ok(r1, r2, r3, swapp[mid]): found = mid; hi = mid-1
                else: lo = mid+1
            if found is None: continue
            cnt = n_sw - found
            if nd + cnt > S_capA: raise RuntimeError("S buffer overflow")
            S_arr[nd:nd+cnt] = sf123 * np.array(Sf1[found:n_sw], dtype=np.float64)
            D_arr[nd:nd+cnt] = (np.uint64((base2 + i3)*n_sw + found)
                                + np.arange(cnt, dtype=np.uint64))
            # chunk-min S is at the LARGEST r4 (factor r/(r-1) decreasing) = swapp[-1]
            smin_local = sf123 * Sf1[n_sw-1]
            if bestS_f is None or smin_local < bestS_f:
                bestS_f = smin_local; bestD = (r1, r2, r3, top_last)
            nd += cnt
        if elapsed() > GUARD:
            log("GUARD hit in Phase A at i1=%d (nd=%d); partial exit" % (i1, nd))
            save({"phase":"A partial","nd":nd,"t":elapsed()}, CHECKPOINT); raise SystemExit(0)
assert nd == 17914122, "N_D4 regression failed: %d" % nd
log("Phase A: enumerated %d feasible D-4-tuples (== N_D4 regression 17914122) in %.1fs" % (nd, time.time()-t))

assert quad_ok(*bestD), "bestD4 quad_ok failed"
S_bestD4 = Fraction(1)
for r in bestD: S_bestD4 *= Fraction(r, r-1)
log("Phase A: bestD4 = %s ; S_bestD4 = %.17g" % (bestD, float(S_bestD4)))

# self-check BEFORE sorting: random packed indices must unpack to feasible tuples with matching S
import random as _rnd
_rnd.seed(845)
_chk = 0
for _t in range(300):
    _i = _rnd.randrange(nd)
    _r = unpackD(int(D_arr[_i]))
    assert quad_ok(*_r), "self-check: unpacked D infeasible at %d" % _i
    _S = 1.0
    for _r_i in _r: _S *= _r_i/(_r_i-1.0)
    assert abs(_S - float(S_arr[_i])) < 1e-12, "self-check: S mismatch at %d" % _i
    _chk += 1
_pb = ((swapp.index(bestD[0])*n_sw + swapp.index(bestD[1]))*n_sw + swapp.index(bestD[2]))*n_sw + swapp.index(bestD[3])
assert unpackD(_pb) == tuple(bestD), "bestD4 packing round-trip failed"
log("Phase A self-check: %d random unpacks feasible + S-consistent; bestD4 round-trip OK" % _chk)

order = np.argsort(S_arr[:nd], kind="stable")
S_sorted = np.ascontiguousarray(S_arr[:nd][order])
D_sorted = np.ascontiguousarray(D_arr[:nd][order])
del order, S_arr, D_arr
NS = nd
log("Phase A: S sorted; S_f range [%.15g, %.15g]" % (S_sorted[0], S_sorted[-1]))

cap_bestD4 = R / S_bestD4
cn, cd = cap_bestD4.numerator, cap_bestD4.denominator
capf_bestD4 = R_f / float(S_bestD4)
log("Phase A: cap_bestD4_f = %.17g" % capf_bestD4)
save({"phase":"A done","N_D4":nd,"bestD4":list(bestD),"S_bestD4_f":float(S_bestD4),
      "cap_bestD4_f":capf_bestD4,"S_min":float(S_sorted[0]),"S_max":float(S_sorted[-1]),
      "t":elapsed()}, CHECKPOINT)

MARGIN = 1e-12
Fq = [float(Fraction(q-1,q)) for q in pool_hi]

# ---------------- Phase B: streaming E4 + G accumulation ----------------
b2cap4 = None
for q3 in pool_hi:
    i = bisect.bisect_right(largeU, q3)
    if i >= len(largeU) or largeU[i] > CROWN: break
    q4 = largeU[i]
    if Fraction(q3-1,q3)*Fraction(q4-1,q4) <= T2: b2cap4 = q3
    else: break
assert b2cap4 == 9859, "b2cap4 consistency failed: %s" % b2cap4
log("Phase B0: (B'4) self-cap q3 <= %d (consistent with b2cap 9859)" % b2cap4)

N4 = 0
N_E4 = 0
n_susp = 0; n_adj = 0
samples = []
samp_stride = 25000; samp_cap = 400; samp_i = 0
QBs = [Q_B(q3) for q3 in pool_hi]
GATE = capf_bestD4 * (1.0 + 1e-12)     # float pre-gate: skip/break only when clearly over
t = time.time()
cells_pos = 0
guard_hit = False
for i3 in range(m):
    q3 = pool_hi[i3]
    if q3 > b2cap4: break
    qb3 = QBs[i3]
    if qb3 <= q3: continue
    j1 = bisect.bisect_right(pool_hi, q3)      # first POOL index > q3
    if j1 >= m: continue
    fq4min = Fq[j1]                             # (1-1/nxt_pool(q3)) -- smallest q4 factor
    # monotone break over q3: min-T triple (pool[0],pool[1],q3,q4min) clearly over cap -> break
    if Fq[0]*Fq[1]*Fq[i3]*fq4min > GATE:
        log("Phase B: q3 monotone break at q3=%d (min-T over cap)" % q3)
        break
    for i2 in range(1, i3):
        q2 = pool_hi[i2]
        # min over q1<q2 is q1=pool[0] when q2>=pool[1]; T increases in q2 -> break q2 loop
        if Fq[0]*Fq[i2]*Fq[i3]*fq4min > GATE:
            break
        for i1 in range(0, i2):
            q1 = pool_hi[i1]
            if Fq[i1]*Fq[i2]*Fq[i3]*fq4min > GATE:
                break                            # T increases in q1 -> monotone break
            # exact q4 window for (q1,q2,q3)
            t3n = (q1-1)*(q2-1)*(q3-1)
            t3d = q1*q2*q3
            un = cn * t3d
            ud = cd * t3n
            if un >= ud:
                hi4 = qb3 if qb3 < CROWN else CROWN
            else:
                thr = ud // (ud - un)
                hi4 = thr if thr < qb3 else qb3
                if hi4 > CROWN: hi4 = CROWN
            if hi4 <= q3: continue
            j2 = bisect.bisect_right(pool_hi, hi4)
            cnt = j2 - j1
            if cnt <= 0: continue
            cells_pos += 1
            q4s = pool_hi[j1:j2]
            f123 = Fq[i1] * Fq[i2] * Fq[i3]
            q4a = np.array(q4s, dtype=np.float64)
            T_chunk = f123 * (q4a - 1.0) / q4a
            capf = R_f / T_chunk
            G = np.searchsorted(S_sorted, capf, side="right")
            susp = np.zeros(cnt, dtype=bool)
            if cnt:
                gm1 = np.maximum(G-1, 0)
                susp |= (G > 0) & (capf - S_sorted[gm1] < MARGIN)
                susp |= (G < NS) & (S_sorted[np.minimum(G, NS-1)] - capf < MARGIN)
            si = np.flatnonzero(susp)
            n_susp += int(len(si))
            if len(si):
                for s in si:
                    i4 = j1 + int(s)
                    eidx = ((i1*m + i2)*m + i3)*m + i4
                    jj = int(G[s])
                    changed = False
                    while jj > 0 and not fits4(D_sorted[jj-1], eidx):
                        jj -= 1; changed = True
                    while jj < NS and fits4(D_sorted[jj], eidx):
                        jj += 1; changed = True
                    if changed: n_adj += 1
                    G[s] = jj
            N4 += int(G.sum())
            N_E4 += cnt
            samp_i += cnt
            if len(samples) < samp_cap and samp_i >= samp_stride:
                samp_i = 0
                mid = cnt//2
                i4 = j1 + mid
                eidx = ((i1*m + i2)*m + i3)*m + i4
                Tf = float(f123 * (q4s[mid]-1.0)/q4s[mid])
                samples.append((eidx, Tf, int(G[mid])))
        if elapsed() > GUARD:
            guard_hit = True
            log("Phase B GUARD hit at (i3=%d,i2=%d): N_E4 so far %d" % (i3, i2, N_E4))
            break
    if guard_hit: break
log("Phase B: streaming done%s in %.1fs; N_E4 = %d ; N4(partial-acc) = %d ; cells+ = %d ; susp = %d ; adj = %d"
    % (" [GUARD: INCOMPLETE]" if guard_hit else "", time.time()-t, N_E4, N4, cells_pos, n_susp, n_adj))

out = {
 "meta": {"t": elapsed(), "lease": "86582f51-a63f-45f6-b55a-1c4aad0ed13d",
          "builds_on": "t88 N3=167447032579; t86 N_D4=17914122",
          "method": "streaming dual-sum N4 = sum_E4 G(R/T(E4)); searchsorted + exact fits4 verification"},
 "regressions": {"b2cap_q2": b2cap, "b2cap4_q3": b2cap4, "N_D3": nd3, "N_E3": ne3, "N_D4": nd},
 "bestD4": list(bestD), "S_bestD4_f": float(S_bestD4), "cap_bestD4_f": capf_bestD4,
 "N_E4": N_E4, "complete": not guard_hit,
 "two_pointer": {"suspicious": n_susp, "adjustments": n_adj, "margin": MARGIN},
 "samples_collected": len(samples),
}
if not guard_hit:
    # (a) G(cap(bottom4)) == N_D4 (float + exact walk fallback)
    tb = 1.0
    for q in bottom4: tb *= (q-1)/q
    capb = R_f / tb
    Gb = int(np.searchsorted(S_sorted, np.array([capb]), side="right")[0])
    jb = Gb; changed = False
    eidx_b = ((0*m + 1)*m + 2)*m + 3   # bottom4 packed (indices 0,1,2,3) = m^2 + 2m + 3
    assert unpackE(eidx_b) == tuple(bottom4), "bottom4 packing bug"
    _walkcap = 0
    while jb > 0 and not fits4(D_sorted[jb-1], eidx_b):
        jb -= 1; changed = True; _walkcap += 1
        if _walkcap > 20000: log("Phase C(a): DOWN walk capped at 20000 (jb=%d)" % jb); break
    _walkcap = 0
    while jb < NS and fits4(D_sorted[jb], eidx_b):
        jb += 1; changed = True; _walkcap += 1
        if _walkcap > 20000: log("Phase C(a): UP walk capped at 20000 (jb=%d)" % jb); break
    check_a = (jb == nd)
    log("Phase C(a): G(cap(bottom4)) float=%d exact-walk=%d vs N_D4=%d : %s" % (Gb, jb, nd, "OK" if check_a else "MISMATCH"))
    # (b) pure-exact bisect on samples
    mism = 0
    for (eidx, Tf, Gf) in samples:
        lo, hi = 0, NS
        while lo < hi:
            mid = (lo+hi)//2
            if fits4(D_sorted[mid], eidx): lo = mid+1
            else: hi = mid
        if lo != Gf: mism += 1
    log("Phase C(b): %d sample E4's pure-exact bisect vs accumulated G: %d mismatches" % (len(samples), mism))
    # (d) trivial bound
    bound_ok = N4 <= nd * max(N_E4,1)
    log("Phase C(d): N4 <= N_D4*N_E4 = %d : %s" % (nd*max(N_E4,1), bound_ok))
    out["checks"] = {"a_G_bottom4_eq_ND4": check_a, "b_sample_mismatches": mism,
                     "n_samples": len(samples), "d_bound_ok": bound_ok}
    out["N4_exact"] = N4
    save(out, RESULTS)
    log("DONE -> %s ; N4 = %d" % (RESULTS, N4))
else:
    out["N4_exact"] = None
    save(out, RESULTS)
    log("PARTIAL -> %s (rerun/extend next turn)" % RESULTS)
