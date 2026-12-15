#!/usr/bin/env python3
"""T87 N3-UPPER-BOUND REFINEMENT (equation-core child lease 86582f51; queue vector (a) of t87).

t86 banked: N3 in [4,343,865 (N_E(bestD)), 1,031,155,059,314 (coarse 6-band r1 partition)].
This script tightens BOTH ends, exact integer arithmetic throughout:
  (A) PER-R1 exact refinement: N3 <= sum_{r1} n(r1) * N_E(lex(r1)), where lex(r1) = (r1, r2max_cell,
      7459) is the S-minimal feasible D with first member r1. Valid: N_E(D) non-increasing in S(D)
      (cap_D = R/S(D); larger S -> smaller cap -> fewer E) and lex(r1) minimizes S in its r1 class.
      270 exact N_E calls (one per distinct feasible r1). Also REGRESSION-reproduces the t86 coarse
      banded bound from the same per-r1 data (band argmin == per-r1 lex of the band's max feasible r1).
  (B) ADAPTIVE (r1,r2) refinement: within a refined r1, partition its D's by r2-cell; each cell's
      argmin (r1, r2, 7459) (S-minimal in cell) bounds all n(r1,r2) D's of the cell. Monotone
      tightening; greedy by contribution desc, time-budgeted, with trajectory logged.
  (C) LOWER-BOUND upgrade: greedy partial sum of exact N_E over cell-argmin D's in ascending S
      (strongest-first), budgeted; supersedes the single-D bound N_E(bestD).
Cross-checks vs t86 (all asserted): N_D3 = 860,277; N_E(bestD) = 4,343,865; b2cap = 9859;
coarse banded ub = 1,031,155,059,314; per-r1 counts sum to N_D3; refined ub <= coarse ub; lb <= ub.

PURPOSE: equation-core child evidence (N3 bracket refinement). DELETE when the child resolves
(PR filed/merged or lease released). Companion results: r1refine_t87_results.json + _run.log.
"""
import json, time, bisect
from fractions import Fraction

T0 = time.time()
def log(msg): print("[%6.1fs] %s" % (time.time()-T0, msg), flush=True)

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

# ---------------- constants (exact; mirrors t85/t86) ----------------
res63 = json.load(open("cnf_bound2_t63_results.json"))
B = Fraction(res63["provenB"])
small97 = [p for p in sieve(541) if 7 <= p <= 541]
assert len(small97) == 97
m97 = Fraction(1)
for p in small97: m97 *= Fraction(p-1,p)

PRIMES = sieve(200000)
largeU = [p for p in PRIMES if p > 541]
Fmin = largeU[:845]
p845 = Fmin[-1]                      # 7459
CROWN = 14593                        # t84 r_1 bound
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
T2  = num845/(m97*B*PminU(843))      # pin j=2 threshold

pool_hi = [p for p in largeU if p845 < p <= CROWN]     # 765 primes
assert len(pool_hi) == 765
r_sw = 5021
swapp = [r for r in Fmin if r >= r_sw]
assert len(swapp) == 273
bottom3 = pool_hi[:3]                                  # {7477,7481,7487}

_isp = bytearray(200001)
for p in PRIMES: _isp[p] = 1
PI = [0]*200001
_c = 0
for _x in range(200001):
    _c += _isp[_x]; PI[_x] = _c
def pi(x):
    if x >= 200000: return len(PRIMES)
    return PI[x] if x >= 0 else 0

# D-feasibility predicate (window vs Tmin(3)); exact ints (P,Q ~2969 digits)
Pconst = 1
for q in bottom3: Pconst *= (q-1)
Pconst *= R.denominator
Qconst = 1
for q in bottom3: Qconst *= q
Qconst *= R.numerator
def trip_ok(r1, r2, r3):
    return (r1*r2*r3) * Pconst <= ((r1-1)*(r2-1)*(r3-1)) * Qconst

# ---------------- (B') pin machinery (D-independent; mirrors t86) ----------------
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
assert b2cap == 9859, b2cap
log("Part0: constants + (B') self-cap q2<=%d regression OK" % b2cap)

NE_CACHE = {}
def N_E(D):
    """exact # E-triples q1<q2<q3 in pool_hi with T(E) <= cap_D := R/S(D) and (B')."""
    if D in NE_CACHE: return NE_CACHE[D]
    S = Fraction(1)
    for r in D: S *= Fraction(r, r-1)
    cap = R / S
    cn, cd = cap.numerator, cap.denominator
    cnt = 0
    m = len(pool_hi)
    for i1 in range(m):
        q1 = pool_hi[i1]
        if i1+2 >= m: break
        n1, n2 = pool_hi[i1+1], pool_hi[i1+2]
        if (q1-1)*(n1-1)*(n2-1)*cd > q1*n1*n2*cn:
            break                     # monotone in q1 => all larger q1 infeasible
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
            cnt += pi(min(hi3, CROWN)) - pi(q2)
    NE_CACHE[D] = cnt
    return cnt

# ---------------- regression: N_E(bestD) + census ----------------
bestD = (7451, 7457, 7459)
assert trip_ok(*bestD)
NE_bestD = N_E(bestD)
assert NE_bestD == 4343865, NE_bestD
log("Part0 regression: N_E(bestD=%s) = %d (== t86) OK" % (bestD, NE_bestD))

n = len(swapp)
cells_by_r1 = {}     # r1 -> list of (r2, cnt)
per_r1 = {}          # r1 -> total feasible D count
lex = {}             # r1 -> S-minimal feasible D (r1, r2max_cell, 7459)
N_D3 = 0
tB = time.time()
for i1 in range(n):
    r1 = swapp[i1]
    rest = [x for j,x in enumerate(swapp) if j != i1]
    top2 = rest[-2:]
    if not trip_ok(r1, top2[0], top2[1]):
        continue
    cell_list = []
    r2max = None
    for i2 in range(i1+1, n):
        r2 = swapp[i2]
        lo, hi = i2+1, n-1
        found = None
        while lo <= hi:
            mid = (lo+hi)//2
            if trip_ok(r1, r2, swapp[mid]): found = mid; hi = mid-1
            else: lo = mid+1
        if found is None: continue
        cnt = n - found
        cell_list.append((r2, cnt))
        r2max = r2                      # ascending => last wins = max
        N_D3 += cnt
    per_r1[r1] = sum(c for _, c in cell_list)
    cells_by_r1[r1] = cell_list
    if r2max is not None:
        lex[r1] = (r1, r2max, swapp[-1])
assert N_D3 == 860277, N_D3
assert sum(per_r1.values()) == N_D3
assert len(per_r1) == 270
log("PartA census: N_D3 = %d (== t86), %d distinct feasible r1, cells = %d (%.1fs)" %
    (N_D3, len(per_r1), sum(len(v) for v in cells_by_r1.values()), time.time()-tB))
for r1 in lex:
    assert trip_ok(*lex[r1])

def S_of(D):
    S = Fraction(1)
    for r in D: S *= Fraction(r, r-1)
    return S

# ---------------- Part A: per-r1 refinement + coarse-band regression ----------------
# NOTE: per_r1 includes r1 = 7457, 7459 with ZERO cells (they pass the trip_ok prefilter via the
# bestD set but admit no (r2,r3) completion) - they contribute 0 and have no lex entry.
assert per_r1.get(7457, 0) == 0 and per_r1.get(7459, 0) == 0
tA = time.time()
ne_lex = {}
for k, r1 in enumerate(sorted(lex)):
    ne_lex[r1] = N_E(lex[r1])
    if (k+1) % 60 == 0:
        log("  PartA: %d/%d N_E calls (%.1fs)" % (k+1, len(lex), time.time()-tA))
assert ne_lex[6491] == 1145338, ne_lex.get(6491)   # t86 band-table regression
assert ne_lex[7393] == 4079518, ne_lex.get(7393)   # t86 band-table regression
assert ne_lex[7451] == NE_bestD
ub_per_r1 = sum(per_r1[r1] * ne_lex[r1] for r1 in lex)
log("PartA: %d exact N_E(lex(r1)) done (%.1fs). PER-R1 UB = %d (t86 regressions 6491/7393/7451 OK)"
    % (len(lex), time.time()-tA, ub_per_r1))

bands = [(5021,5500),(5501,6000),(6001,6500),(6501,7000),(7001,7400),(7401,7459)]
ub_coarse = 0
band_table = []
for (a,b) in bands:
    r1s = [r for r in per_r1 if a <= r <= b]
    nb_all = sum(per_r1[r] for r in r1s)
    r1s_lex = [r for r in r1s if r in lex]
    if not r1s_lex:
        band_table.append({"band_r1":[a,b],"n_D":0}); continue
    # t86-identical band argmin: exact S-sort over the band's lex D's, take S-minimal
    cands = sorted(((S_of(lex[r]), lex[r]) for r in r1s_lex), key=lambda x: x[0])
    Dstar = cands[0][1]
    ne_star = ne_lex[Dstar[0]]
    ub_coarse += nb_all * ne_star
    band_table.append({"band_r1":[a,b],"n_D":nb_all,"D_star":list(Dstar),"N_E_D_star":ne_star})
assert ub_coarse == 1031155059314, ub_coarse
log("PartA regression: coarse banded ub reproduced EXACTLY = %d (== t86)" % ub_coarse)
improve = Fraction(ub_coarse, ub_per_r1)
log("PartA: per-r1 refinement TIGHTENS N3 upper bound x%.3f: %d -> %d" % (float(improve), ub_coarse, ub_per_r1))

# decay profile (interesting artifact for notes)
prof = [(r1, per_r1[r1], ne_lex[r1]) for r1 in sorted(lex)]
log("PartA: N_E(lex(r1)) decay profile samples: " +
    " ".join("r1=%d:%d" % (r, v) for r, _, v in prof[::25]))

# ---------------- Part B: adaptive (r1,r2) refinement ----------------
BUDGET_B = 420.0
contrib = {r1: per_r1[r1] * ne_lex[r1] for r1 in lex}
order = sorted(contrib, key=lambda r: -contrib[r])
ub = ub_per_r1
refined = {}          # r1 -> {"contrib_before":, "contrib_after":, "n_cells":}
traj = []
tC = time.time()
refined_count = 0
for r1 in order:
    if time.time() - tC > BUDGET_B:
        log("PartB: time budget %.0fs reached after %d refined r1's" % (BUDGET_B, refined_count)); break
    if contrib[r1] < 1e-4 * ub:
        log("PartB: diminishing returns - top unrefined contribution %d < 0.01%% of ub %d; stop" % (contrib[r1], ub)); break
    newc = 0
    n_cells = 0
    for (r2, cnt) in cells_by_r1[r1]:
        Dc = (r1, r2, swapp[-1])
        assert trip_ok(*Dc)
        ne = N_E(Dc)
        newc += cnt * ne
        n_cells += 1
    assert newc <= contrib[r1], (r1, newc, contrib[r1])
    refined[r1] = {"contrib_before": contrib[r1], "contrib_after": newc, "n_cells": n_cells}
    ub = ub - contrib[r1] + newc
    refined_count += 1
    traj.append({"r1": r1, "before": contrib[r1], "after": newc, "ub_after": ub})
    if refined_count <= 8 or refined_count % 10 == 0:
        log("PartB: refined r1=%d: %d -> %d (cells %d); ub = %d" % (r1, contrib[r1], newc, n_cells, ub))
log("PartB: ADAPTIVE (r1,r2) refinement done: %d r1's refined in %.0fs; UB = %d (x%.3f vs coarse t86)" %
    (refined_count, time.time()-tC, ub, float(Fraction(ub_coarse, ub))))

# ---------------- Part C: lower-bound upgrade (greedy strongest-first cell argmins) ----------------
BUDGET_D = 120.0
argmins = []
for r1 in cells_by_r1:
    for (r2, cnt) in cells_by_r1[r1]:
        Dc = (r1, r2, swapp[-1])
        argmins.append((S_of(Dc), Dc))
argmins.sort(key=lambda x: x[0])
lb = 0
cells_used = 0
tD = time.time()
for S, Dc in argmins:
    if time.time() - tD > BUDGET_D or cells_used >= 3000:
        break
    lb += N_E(Dc)          # cached for cells already done in Part B
    cells_used += 1
lb = max(lb, NE_bestD, N_D3)
log("PartC: lower-bound upgrade: %d cell-argmin D's (strongest-first, %.0fs): N3 >= %d (was %d)" %
    (cells_used, time.time()-tD, lb, NE_bestD))

# ---------------- final bracket + consistency asserts ----------------
assert lb <= ub, (lb, ub)
assert ub <= ub_per_r1 <= ub_coarse
final = {
    "meta": {"t": time.time()-T0, "lease": "86582f51-a63f-45f6-b55a-1c4aad0ed13d",
             "builds_on": "swapbudget3_t86.py (N3 bracket [4343865, 1031155059314])"},
    "regressions": {"N_D3": N_D3, "N_E_bestD": NE_bestD, "b2cap_q2": b2cap,
                    "coarse_banded_ub_reproduced": ub_coarse, "all_match_t86": True},
    "per_r1_refinement": {
        "distinct_feasible_r1": len(per_r1),
        "upper_per_r1": ub_per_r1,
        "coarse_banded_ub_t86": ub_coarse,
        "tightening_factor_x": "%.4f" % float(improve),
        "N_E_by_r1_table": [{"r1": r, "n_D": c, "N_E_lex": v} for (r, c, v) in prof],
    },
    "adaptive_r1r2_refinement": {
        "budget_s": BUDGET_B, "r1_refined": refined_count,
        "upper_after": ub,
        "tightening_vs_coarse_x": "%.4f" % float(Fraction(ub_coarse, ub)),
        "trajectory_first10": traj[:10],
    },
    "lower_bound_upgrade": {
        "budget_s": BUDGET_D, "cell_argmins_used": cells_used,
        "lower_bound": lb, "previous_lower": NE_bestD,
    },
    "N3_bracket_final": {
        "lower": lb, "upper": ub,
        "statement": "N3 (# admissible 3-swap families at shell 845) in [%d, %d]; both ends exact" % (lb, ub),
    },
}
json.dump(final, open("r1refine_t87_results.json", "w"), indent=1)
log("DONE: final N3 bracket [%d, %d]; results -> r1refine_t87_results.json (total %.1fs)" % (lb, ub, time.time()-T0))
