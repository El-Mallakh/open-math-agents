#!/usr/bin/env python3
"""T92: EXACT N6 VIA DUAL-SUM (k=6 rung collapse) -- a254576 equation-core child (lease 86582f51).

N6 = #{(D6,E6): D6 feasible (hexa_ok over swapp), E6 (B'6)-valid (pool_hi), S(D6)*T(E6) <= R}
   = sum_{E6: T(E6) <= cap_bestD6} G(cap(E6)),  G(x) = #{feasible D6: S(D6) <= x}.
Collapses the t91 bracket [18,394,322,974, 34,612,984,832,646,017,570] to ONE exact integer.

Memory design (N_D6 = 1,881,721,055 known exact from t91 shards -> preallocate exactly):
  structured array dt=[('s','<f8'),('d','<u8')] = 16B x 1.88e9 = 30.1GB; in-place sort by 's'
  (quicksort, stable fallback); + contiguous float64 S view copy 15GB -> peak ~45GB
  (machine: 127.9GB total / 66.7GB avail verified at 23:01Z; RAM guard below).
  D packing uint64: (((((i1*273+i2)*273+i3)*273+i4)*273+i5)*273+i6)  (273^6 = 4.0e14 fits).
  E packing (samples/walks): (((((j1*765+j2)*765+j3)*765+j4)*765+j5)*765+j6) (765^6 = 2.1e17 < 2^63).

Phases: R regressions (b2cap/b2cap6 9859, N_D3 860277, N_E3 4343865) -> A0 bestD6 greedy
  (assert == banked (7411,7417,7433,7451,7457,7459)) -> A D6 enumerate+fill+sort (assert
  N_D6 == 1,881,721,055 t91-shard cross-check) -> B E6 streaming dual-sum (gates/windows exact
  replica of validated k6e6_t91.py; assert N_E6 == 18,394,322,974; MARGIN 3e-15 = 2.3x float-err
  bound ~1.3e-15, S spacing ~4.3e-13 >> margin; suspicious -> inline fits6 exact walks) ->
  C checks ((a) G(cap(bottom6)) == N_D6 exact-walk; (b) 400 samples PURE-EXACT bisect;
  (d) N6 <= N_D6*N_E6). GUARD 21600s; per-phase checkpoints; progress logs.

KEPT as equation-core child evidence (t92 exact N6); delete when the child resolves
(PR filed/merged or lease released). Companion results: dualsum_k6_t92_results.json.
"""
import json, time, bisect, ctypes
import numpy as np
from fractions import Fraction

T0 = time.time()
GUARD = 21600.0
CHECKPOINT = "dualsum_k6_t92_ckpt.json"
BCKPT = "dualsum_k6_t92_bckpt.json"   # B-partial resume file (separate: A0/A saves must not clobber it)
RESULTS = "dualsum_k6_t92_results.json"
N_D6_EXPECT = 1881721055        # t91 shards A+B+C exact
N_E6_EXPECT = 18394322974       # t91 k6e6 job exact
BESTD6_EXPECT = (7411, 7417, 7433, 7451, 7457, 7459)

def log(msg): print("[%6.1fs] %s" % (time.time()-T0, msg), flush=True)
def elapsed(): return time.time()-T0
def save(obj, path):
    with open(path, "w") as f: json.dump(obj, f, indent=1, default=str)

def ram_avail_gb():
    k = ctypes.windll.kernel32
    class M(ctypes.Structure):
        _fields_ = [("l", ctypes.c_ulong), ("load", ctypes.c_ulong), ("tot", ctypes.c_ulonglong),
                    ("avail", ctypes.c_ulonglong), ("tpf", ctypes.c_ulonglong), ("apf", ctypes.c_ulonglong),
                    ("tv", ctypes.c_ulonglong), ("av", ctypes.c_ulonglong), ("x", ctypes.c_ulonglong)]
    m = M(); m.l = ctypes.sizeof(m); k.GlobalMemoryStatusEx(ctypes.byref(m))
    return m.avail / 2**30

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

# ---------------- constants (exact; mirrors t88-t91) ----------------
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
bottom3 = pool_hi[:3]
bottom6 = pool_hi[:6]
n_sw = len(swapp); m = len(pool_hi)
PI = [0]*200001
_c = 0
_isp = bytearray(200001)
for p in PRIMES: _isp[p] = 1
for _x in range(200001):
    _c += _isp[_x]; PI[_x] = _c
RN, RD = R.numerator, R.denominator
R_f = float(R)
log("consts: R_f = %.17g ; RN digits = %d ; RAM avail = %.1f GB" % (R_f, len(str(RN)), ram_avail_gb()))

# ---------------- feasibility predicates + (B') window (banked) ----------------
Pconst3 = 1
for q in bottom3: Pconst3 *= (q-1)
Pconst3 *= R.denominator
Qconst3 = 1
for q in bottom3: Qconst3 *= q
Qconst3 *= R.numerator
def trip_ok(r1, r2, r3):
    return (r1*r2*r3) * Pconst3 <= ((r1-1)*(r2-1)*(r3-1)) * Qconst3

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

def self_cap(tag):
    v = None
    for q in pool_hi:
        i = bisect.bisect_right(largeU, q)
        if i >= len(largeU) or largeU[i] > CROWN: break
        q2 = largeU[i]
        if Fraction(q-1,q)*Fraction(q2-1,q2) <= T2: v = q
        else: break
    assert v == 9859, "%s self-cap failed: %s" % (tag, v)
    return v
self_cap("b2cap"); self_cap("b2cap6")
log("Phase R0: b2cap == b2cap6 == 9859 OK")

# ---------------- Phase R1/R2: k=3 regressions (cheap, lineage) ----------------
Sf1 = [float(Fraction(r, r-1)) for r in swapp]
nd3 = 0
for i1 in range(n_sw):
    r1 = swapp[i1]
    rest = [x for j,x in enumerate(swapp) if j != i1]
    top2 = rest[-2:]
    if not trip_ok(r1, top2[0], top2[1]): continue
    for i2 in range(i1+1, n_sw):
        r2 = swapp[i2]
        lo, hi = i2+1, n_sw-1; found = None
        while lo <= hi:
            mid = (lo+hi)//2
            if trip_ok(r1, r2, swapp[mid]): found = mid; hi = mid-1
            else: lo = mid+1
        if found is None: continue
        nd3 += n_sw - found
assert nd3 == 860277, "N_D3 regression: %d" % nd3
S_bestD3 = Fraction(1)
for r in (7451, 7457, 7459): S_bestD3 *= Fraction(r, r-1)
cap3 = R / S_bestD3
c3n, c3d = cap3.numerator, cap3.denominator
ne3 = 0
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
        wnum = c3n*q1*q2; wden = c3d*(q1-1)*(q2-1)
        if wnum < wden:
            qw = wden // (wden-wnum)
            if qw < hi3: hi3 = qw
        if hi3 <= q2: continue
        cnt = PI[min(hi3, CROWN)] - PI[q2]
        if cnt > 0: ne3 += cnt
assert ne3 == 4343865, "N_E3 regression: %d" % ne3
log("Phase R1/R2: N_D3 == 860277, N_E3 == 4343865 OK")
if ram_avail_gb() < 50.0:
    log("RAM GUARD: avail < 50GB; aborting before 30GB alloc"); raise SystemExit(0)

# ---------------- Phase A0: bestD6 greedy (instant; assert banked) ----------------
chosen = []
for pos in range(6):
    for cand_i in range(n_sw-1, -1, -1):
        cand = swapp[cand_i]
        if cand in chosen: continue
        trial = sorted(chosen + [cand])
        unused = sorted([x for x in swapp if x not in trial], reverse=True)
        comp = sorted(trial + unused[:6-len(trial)])
        if hexa_ok(*comp):
            chosen.append(cand); break
    else:
        chosen = None; break
assert chosen is not None
bestD6 = tuple(sorted(chosen))
assert bestD6 == BESTD6_EXPECT, "bestD6 drift: %s vs %s" % (bestD6, BESTD6_EXPECT)
assert hexa_ok(*bestD6)
S_bestD6 = Fraction(1)
for r in bestD6: S_bestD6 *= Fraction(r, r-1)
cap_bestD6 = R / S_bestD6
cn, cd = cap_bestD6.numerator, cap_bestD6.denominator
capf_bestD6 = R_f / float(S_bestD6)
log("Phase A0: bestD6 == banked %s ; cap_f = %.17g" % (bestD6, capf_bestD6))
save({"phase":"A0 done","bestD6":list(bestD6),"cap_bestD6_f":capf_bestD6,"t":elapsed()}, CHECKPOINT)

# ---------------- packing / exact fits6 ----------------
def unpackD(didx):
    didx = int(didx)
    q = didx // n_sw; rem = didx % n_sw          # i6
    r6 = swapp[rem]
    i5 = q % n_sw; q //= n_sw
    i4 = q % n_sw; q //= n_sw
    i3 = q % n_sw; q //= n_sw
    i2 = q % n_sw; i1 = q // n_sw
    return swapp[i1], swapp[i2], swapp[i3], swapp[i4], swapp[i5], r6
def unpackE(eidx):
    eidx = int(eidx)
    q = eidx // m; rem = eidx % m                 # j6
    q6 = pool_hi[rem]
    j5 = q % m; q //= m
    j4 = q % m; q //= m
    j3 = q % m; q //= m
    j2 = q % m; j1 = q // m
    return pool_hi[j1], pool_hi[j2], pool_hi[j3], pool_hi[j4], pool_hi[j5], q6
def fits6(didx, eidx):
    """S(D6) <= R/T(E6) <=> nD*dE*RD <= dD*RN*nE (exact ints)."""
    r1,r2,r3,r4,r5,r6 = unpackD(didx)
    q1,q2,q3,q4,q5,q6 = unpackE(eidx)
    nD = r1*r2*r3*r4*r5*r6; dD = (r1-1)*(r2-1)*(r3-1)*(r4-1)*(r5-1)*(r6-1)
    nE = q1*q2*q3*q4*q5*q6; dE = (q1-1)*(q2-1)*(q3-1)*(q4-1)*(q5-1)*(q6-1)
    return nD*dE*RD <= dD*RN*nE
MARGIN = 3e-15    # 2.3x float-err bound (~1.3e-15: 6-factor S_f 6.6e-16 + capf ~6.6e-16); spacing ~4.3e-13 >> margin

# ---------------- Phase A: D6 enumerate + fill structured array + sort ----------------
dt = np.dtype([("s", "<f8"), ("d", "<u8")])
arr = np.empty(N_D6_EXPECT, dtype=dt)
Sf1_np = np.array(Sf1, dtype=np.float64)
s2, s3 = swapp[-2], swapp[-3]
top_last = swapp[-1]
nd = 0
t = time.time()
guardA = False
for i1 in range(n_sw):
    r1 = swapp[i1]
    rest = [x for j,x in enumerate(swapp) if j != i1]
    top5 = rest[-5:]
    if not hexa_ok(r1, *top5): continue
    sf1 = Sf1[i1]
    for i2 in range(i1+1, n_sw):
        r2 = swapp[i2]
        rest2 = [x for j,x in enumerate(swapp) if j not in (i1,i2)]
        top4 = rest2[-4:]
        if not hexa_ok(r1, r2, *top4): continue
        sf12 = sf1 * Sf1[i2]
        for i3 in range(i2+1, n_sw-1):
            r3 = swapp[i3]
            if not hexa_ok(r1, r2, r3, s3, s2, top_last): continue
            sf123 = sf12 * Sf1[i3]
            for i4 in range(i3+1, n_sw-1):
                r4 = swapp[i4]
                if not hexa_ok(r1, r2, r3, r4, s2, top_last): continue
                sf1234 = sf123 * Sf1[i4]
                for i5 in range(i4+1, n_sw-1):
                    r5 = swapp[i5]
                    if not hexa_ok(r1, r2, r3, r4, r5, top_last): continue
                    sf12345 = sf1234 * Sf1[i5]
                    lo, hi = i5+1, n_sw-1; found = None
                    while lo <= hi:
                        mid = (lo+hi)//2
                        if hexa_ok(r1, r2, r3, r4, r5, swapp[mid]): found = mid; hi = mid-1
                        else: lo = mid+1
                    if found is None: continue
                    cnt = n_sw - found
                    if nd + cnt > N_D6_EXPECT: raise RuntimeError("D6 buffer overflow")
                    arr["s"][nd:nd+cnt] = sf12345 * Sf1_np[found:n_sw]
                    base6 = ((((i1*n_sw + i2)*n_sw + i3)*n_sw + i4)*n_sw + i5)
                    arr["d"][nd:nd+cnt] = np.uint64(base6*n_sw + found) + np.arange(cnt, dtype=np.uint64)
                    nd += cnt
            if elapsed() > GUARD:
                guardA = True; log("Phase A GUARD at (i1=%d,i2=%d,i3=%d) nd=%d" % (i1,i2,i3,nd)); break
        if guardA: break
        if i3 % 40 == 2:
            log("Phase A progress: (i1=%d,i2=%d,i3=%d) nd=%d/%d elapsed=%.0fs" % (i1,i2,i3,nd,N_D6_EXPECT,elapsed()))
    if guardA: break
    if i1 % 20 == 0:
        log("Phase A progress: i1=%d (r1=%d) nd=%d/%d elapsed=%.0fs" % (i1, r1, nd, N_D6_EXPECT, elapsed()))
assert nd == N_D6_EXPECT, "N_D6 cross-check failed: %d vs %d" % (nd, N_D6_EXPECT)
log("Phase A: enumerated + filled %d D6 (== t91 shard cross-check EXACT) in %.1fs" % (nd, time.time()-t))

t = time.time()
try:
    arr.sort(order="s", kind="quicksort")
    log("Phase A: sorted by S in-place (quicksort) in %.1fs" % (time.time()-t))
except Exception as ex:
    log("Phase A: quicksort failed (%s); retrying stable mergesort" % ex)
    arr.sort(order="s", kind="stable")
    log("Phase A: sorted (stable) in %.1fs" % (time.time()-t))
S_contig = np.ascontiguousarray(arr["s"])
D_view = arr["d"]
NS = nd
log("Phase A: S sorted; range [%.15g, %.15g]; RAM avail now %.1f GB" % (S_contig[0], S_contig[-1], ram_avail_gb()))
save({"phase":"A done","N_D6":nd,"bestD6":list(bestD6),"cap_bestD6_f":capf_bestD6,
      "S_min":float(S_contig[0]),"S_max":float(S_contig[-1]),"t":elapsed()}, CHECKPOINT)

# ---------------- Phase B: E6 streaming dual-sum ----------------
Fq = [float(Fraction(q-1,q)) for q in pool_hi]
QBs = [Q_B(q5) for q5 in pool_hi]
GATE6 = capf_bestD6 * (1.0 + 1e-12)
# resume support (mystery-kill insurance, t91 lesson): B-partial checkpoints with
# start-of-i5 accumulator snapshots -> restart resumes at the next FULL i5 boundary
RESUME = None
try:
    _ck = json.load(open(BCKPT))
    if _ck.get("phase") == "B-partial":
        RESUME = _ck
except Exception:
    pass
if RESUME:
    i5_start = RESUME["i5_next"]
    N6 = RESUME["N6"]; N_E6 = RESUME["N_E6"]; n_susp = RESUME["n_susp"]
    n_adj = RESUME["n_adj"]; cells_pos = RESUME["cells_pos"]
    log("Phase B RESUME from i5=%d (N_E6=%d, N6=%d, cells+=%d)" % (i5_start, N_E6, N6, cells_pos))
else:
    i5_start = 4
    N6 = 0; N_E6 = 0; n_susp = 0; n_adj = 0; cells_pos = 0
samples = []
samp_stride = 50_000_000; samp_cap = 400; samp_i = 0
t = time.time()
guardB = False
for i5 in range(i5_start, m):
    snap6, snapE, snaps, snapa, snapc = N6, N_E6, n_susp, n_adj, cells_pos
    q5 = pool_hi[i5]
    if q5 > 9859: break
    if i5+1 >= m: continue
    fq6min = Fq[i5+1]
    qb5 = QBs[i5]
    if qb5 <= q5: continue
    if Fq[0]*Fq[1]*Fq[2]*Fq[3]*Fq[i5]*fq6min > GATE6:
        log("Phase B: q5 monotone break at q5=%d" % q5); break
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
                    if cnt <= 0: continue
                    cells_pos += 1
                    N_E6 += cnt
                    f12345 = Fq[i1] * f2345
                    q6a = np.array(pool_hi[j1:j2], dtype=np.float64)
                    T_chunk = f12345 * (q6a - 1.0) / q6a
                    capf = R_f / T_chunk
                    G = np.searchsorted(S_contig, capf, side="right")
                    susp = np.zeros(cnt, dtype=bool)
                    gm1 = np.maximum(G-1, 0)
                    susp |= (G > 0) & (capf - S_contig[gm1] < MARGIN)
                    susp |= (G < NS) & (S_contig[np.minimum(G, NS-1)] - capf < MARGIN)
                    si = np.flatnonzero(susp)
                    n_susp += int(len(si))
                    if len(si):
                        base_e = (((i1*m + i2)*m + i3)*m + i4)*m + i5
                        for s in si:
                            j6 = j1 + int(s)
                            eidx = base_e*m + j6
                            jj = int(G[s])
                            changed = False
                            while jj > 0 and not fits6(D_view[jj-1], eidx):
                                jj -= 1; changed = True
                            while jj < NS and fits6(D_view[jj], eidx):
                                jj += 1; changed = True
                            if changed: n_adj += 1
                            G[s] = jj
                    N6 += int(G.sum())
                    samp_i += cnt
                    if len(samples) < samp_cap and samp_i >= samp_stride:
                        samp_i = 0
                        mid = cnt//2
                        j6 = j1 + mid
                        eidx = ((((i1*m + i2)*m + i3)*m + i4)*m + i5)*m + j6
                        Tf = float(f12345 * (pool_hi[j6]-1.0)/pool_hi[j6])
                        samples.append((eidx, Tf, int(G[mid])))
        if elapsed() > GUARD:
            guardB = True
            log("Phase B GUARD at (i5=%d,i4=%d): N_E6=%d N6=%d; checkpoint at i5-start snapshot" % (i5,i4,N_E6,N6))
            save({"phase":"B-partial","i5_next":i5,"N6":snap6,"N_E6":snapE,"n_susp":snaps,
                  "n_adj":snapa,"cells_pos":snapc,"t":elapsed()}, BCKPT)
            break
    if guardB: break
    if i5 % 25 == 4:
        log("Phase B progress: i5=%d (q5=%d) N_E6=%d/%d N6=%d cells+=%d susp=%d adj=%d elapsed=%.0fs"
            % (i5, q5, N_E6, N_E6_EXPECT, N6, cells_pos, n_susp, n_adj, elapsed()))
        save({"phase":"B-partial","i5_next":i5+1,"N6":N6,"N_E6":N_E6,"n_susp":n_susp,
              "n_adj":n_adj,"cells_pos":cells_pos,"t":elapsed()}, BCKPT)
log("Phase B: done%s in %.1fs; N_E6 = %d ; N6(partial) = %d ; cells+ = %d ; susp = %d ; adj = %d"
    % (" [GUARD]" if guardB else "", time.time()-t, N_E6, N6, cells_pos, n_susp, n_adj))

out = {
 "meta": {"t": elapsed(), "lease": "86582f51-a63f-45f6-b55a-1c4aad0ed13d",
          "builds_on": "t91 N_D6=1881721055 N_E6=18394322974 bracket [18394322974, 34612984832646017570]",
          "method": "streaming dual-sum N6 = sum_E6 G(R/T(E6)); structured-array sorted D side; searchsorted + exact fits6 walks",
          "margin": MARGIN},
 "regressions": {"N_D3": nd3, "N_E3": ne3, "N_D6_crosscheck": nd == N_D6_EXPECT,
                 "N_E6_crosscheck": N_E6 == N_E6_EXPECT, "bestD6_banked": True},
 "bestD6": list(bestD6), "cap_bestD6_f": capf_bestD6,
 "N_D6": nd, "N_E6": N_E6, "complete": (not guardA) and (not guardB),
 "two_pointer": {"suspicious": n_susp, "adjustments": n_adj, "margin": MARGIN},
 "samples_collected": len(samples),
}
if not guardB:
    assert N_E6 == N_E6_EXPECT, "N_E6 mismatch: %d vs %d" % (N_E6, N_E6_EXPECT)
    # (a) G(cap(bottom6)) == N_D6
    tb = 1.0
    for q in bottom6: tb *= (q-1)/q
    capb = R_f / tb
    Gb = int(np.searchsorted(S_contig, np.array([capb]), side="right")[0])
    jb = Gb; wc = 0
    eidx_b = ((((0*m + 1)*m + 2)*m + 3)*m + 4)*m + 5
    assert unpackE(eidx_b) == tuple(bottom6), "bottom6 packing bug"
    while jb > 0 and not fits6(D_view[jb-1], eidx_b):
        jb -= 1; wc += 1
        if wc > 20000: log("C(a): DOWN walk capped"); break
    wc = 0
    while jb < NS and fits6(D_view[jb], eidx_b):
        jb += 1; wc += 1
        if wc > 20000: log("C(a): UP walk capped"); break
    check_a = (jb == nd)
    log("Check(a): G(cap(bottom6)) float=%d exact-walk=%d vs N_D6=%d : %s" % (Gb, jb, nd, "OK" if check_a else "MISMATCH"))
    # (b) pure-exact bisect on samples
    mism = 0
    for (eidx, Tf, Gf) in samples:
        lo, hi = 0, NS
        while lo < hi:
            mid = (lo+hi)//2
            if fits6(D_view[mid], eidx): lo = mid+1
            else: hi = mid
        if lo != Gf: mism += 1
    log("Check(b): %d samples pure-exact bisect: %d mismatches" % (len(samples), mism))
    # (d) trivial bound
    bound_ok = N6 <= nd * N_E6
    log("Check(d): N6 <= N_D6*N_E6 = %d : %s" % (nd*N_E6, bound_ok))
    out["checks"] = {"a_G_bottom6_eq_ND6": check_a, "b_sample_mismatches": mism,
                     "n_samples": len(samples), "d_bound_ok": bound_ok}
    out["N6_exact"] = N6
    out["bracket_collapsed_from"] = {"lower": 18394322974, "upper": 34612984832646017570}
    save(out, RESULTS)
    log("DONE -> %s ; *** EXACT N6 = %d ***" % (RESULTS, N6))
else:
    out["N6_exact"] = None
    save(out, RESULTS)
    log("PARTIAL -> %s (resumable via checkpoints; t93 collection)" % RESULTS)
