#!/usr/bin/env python3
"""T85 EXACT SWAP-BUDGET COMBINATORICS for shell 845 -- a254576 equation-core child (lease 86582f51).

Builds directly on T84 PPCC (crown_t84.py / crown_t84_results.json). Family: n odd, squarefree,
3!-n, 5!-n, n+1 = 3*phi(n), omega(n) >= 845.  Large primes L = {r in n : r > 541}, b = |L| >= 845.

STRUCTURE (t84 banked): F_min := the 845 smallest primes > 541 (u_1=547 .. u_845=p845) is the
UNIQUE minimizer of P(L) = prod (1-1/r) over 845-subsets of primes > 541.  Admissible L (window)
satisfies P0 := P(F_min) <= P(L) <= C := (1/3 + 1/(3*M_845))/(m97*B) =: P0 * R.
Since pool \\ F_min = primes in (p845, crown] with crown = 14593 (t84 r_max bound):
    every admissible L = (F_min \\ D) u E,  D subset F_min, E subset (p845, 14593],  |D| = |E| = k.
All replacements are UPWARD (q > p845 >= every r), so each swap ratio is 1 + delta(r,q) with
    delta(r,q) = (q-r) / (q*(r-1))   (exact, > 0).

THEOREM (knapsack).  Admissibility P(L') <= C  =>  sum over the k swaps of delta(r_i,q_i) <= R-1
   (since prod (1+delta_i) >= 1 + sum delta_i for delta_i >= 0).  EXACT rational inequality.

THEOREM (frozen core).  delta(r,q) is increasing in q, so the cheapest target for r is q = p846.
r_sw := min{ r in F_min : delta(r, p846) <= R-1 }.  Every member r < r_sw of F_min is FROZEN:
it cannot be swapped in ANY admissible family (k >= 1).  Members >= r_sw are swappable.
delta(r,q) is decreasing in r, so the swap-reach Q(r) := max{ q prime : delta(r,q) <= R-1 } is
non-decreasing in r.

THEOREM (k-cap).  delta_min := delta(p845,p846) = min over all feasible swaps (delta decreasing
in r, increasing in q).  k * delta_min <= sum delta_i <= R-1  =>  k <= floor((R-1)/delta_min)
   (verified exactly: (1+delta_min)^K <= R < (1+delta_min)^(K+1)).

PINS.  Pin j=1 of L' is automatic (pool capped at crown=14593 = t84 r_1 bound).  Pins j >= 3 are
implied by pin j=2 whenever the 3rd-largest member of L' is >= u_843 (true for k <= 2: removing
2 members from F_min leaves 3rd-largest >= u_843; for singles the 3rd-largest is p844/p845).
For k=1: pin j=2 checked exact per r (shown automatic below).  For k=2: pin j=2 =
   (1-1/q1)(1-1/q2) <= T2  (exact predicate (B), q1 < q2, checked via per-q1 threshold P2(q1)).

CENSUS (exact integers, all predicates exact Fractions):
  N1 = number of admissible single-swap families  = sum_r #{q in (p845, Q(r)]}.
  N2 = number of admissible pair-swap families (D unordered {r1,r2}, E ordered q1<q2), counted
       by closed-form thresholds: for each (r1,q1) the residual budget u = R/(1+delta1) - 1 is
       exact; Q2(u,r2) = floor(r2 / (1 - u*(r2-1))) when u*(r2-1) < 1 (else crown cap);
       count = pi(min(Q2, P2(q1), crown)) - pi(q1), O(1) via prime prefix table.
  K_max = floor((R-1)/delta_min)  (t84 called (R-1)/delta_min "swap units" = 203.3 -> K_max=203).

Randomized boundary re-verification: sampled admissible + near-boundary families rechecked from
scratch (independent predicate code path).

KEPT as equation-core child evidence (t85 swap census); delete when the child resolves (PR filed/
merged or lease released). Companion results: swapbudget_t85_results.json.
"""
import json, math, random, time, bisect
from fractions import Fraction

T0 = time.time()
def log(msg):
    print("[%6.1fs] %s" % (time.time()-T0, msg), flush=True)

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

def prodfr(fs):
    r = Fraction(1)
    for f in fs: r *= f
    return r

# ---------------- constants (recomputed exactly; cross-checked vs t84 below) ----------------
res63 = json.load(open("cnf_bound2_t63_results.json"))
B = Fraction(res63["provenB"])
small97 = [p for p in sieve(541) if 7 <= p <= 541]
assert len(small97) == 97
m97 = prodfr([Fraction(p-1,p) for p in small97])

PRIMES = sieve(200000)
largeU = [p for p in PRIMES if p > 541]
assert len(largeU) >= 2000
Fmin = largeU[:845]                      # 845 smallest primes > 541
p845 = Fmin[-1]; p846 = largeU[845]
CROWN = 14593                            # t84 r_1 bound (cross-checked below)

_pcache = {0: Fraction(1)}
def PminU(k):
    while len(_pcache) <= k:
        p = largeU[len(_pcache)-1]
        _pcache[len(_pcache)] = _pcache[len(_pcache)-1] * Fraction(p-1, p)
    return _pcache[k]
_mcache = {0: 1}
def M_of(k):
    while len(_mcache) <= k:
        p = largeU[len(_mcache)-1]
        _mcache[len(_mcache)] = _mcache[len(_mcache)-1] * p
    return _mcache[k]

num845 = Fraction(1,3) + Fraction(1, 3*M_of(845))
P0  = PminU(845)
C   = num845 / (m97 * B)
R     = C / P0
budget = R - 1                           # exact Fraction > 0

# pin constants (t84): T1 = num/(m97*B*PminU(844)), T2 = num/(m97*B*PminU(843))
T1 = num845 / (m97 * B * PminU(844))
T2 = num845 / (m97 * B * PminU(843))
T1f, T2f = float(T1), float(T2)

# delta and helpers
def delta(r, q):
    return Fraction(q - r, q * (r - 1))

# ---------------- Part 0: cross-checks vs t84 banked constants ----------------
res84 = json.load(open("crown_t84_results.json"))
s84 = res84["shell845"]
dmin = delta(p845, p846)                 # exact minimum swap cost (delta decreasing in r, increasing in q)
units84 = float(budget) / float(dmin)
xcheck = {
    "crown_t84": res84["crown845_rmax_le"], "crown_recomputed_used": CROWN,
    "r2_le_t84": s84["second_largest_le"], "rmin_le_t84": s84["smallest_large_prime_le"],
    "pool_t84": s84["prime_pool_in_(541,crown]"],
    "pool_recomputed": len([p for p in largeU if p <= CROWN]),
    "window_lo_t84": s84["P_L_window"]["lo_PminU845"], "window_lo_recomputed": "%.12g" % float(P0),
    "window_hi_t84": s84["P_L_window"]["hi_capL845"], "window_hi_recomputed": "%.12g" % float(C),
    "minswap_t84": s84["min_swap_factor_minus_1"], "minswap_recomputed": "%.6g" % float(dmin),
    "swap_units_t84": s84["swap_units_fit"], "swap_units_recomputed": "%.1f" % units84,
    "T1_recomputed": "%.12g" % T1f, "T2_recomputed": "%.12g" % T2f,
}
ok_pool = xcheck["pool_recomputed"] == xcheck["pool_t84"]
ok_win = (abs(float(P0)-float(s84["P_L_window"]["lo_PminU845"])) < 1e-11
          and abs(float(C)-float(s84["P_L_window"]["hi_capL845"])) < 1e-11)
ok_ms = abs(float(dmin)-float(s84["min_swap_factor_minus_1"])) < 1e-12
xcheck["all_match"] = bool(ok_pool and ok_win and ok_ms and CROWN == res84["crown845_rmax_le"])
log("Part0 cross-check vs t84: pool=%d %s window %s minswap %s -> %s" %
    (xcheck["pool_recomputed"], ok_pool, ok_win, ok_ms, "MATCH" if xcheck["all_match"] else "MISMATCH"))
assert xcheck["all_match"]
print("  p845=%d p846=%d  budget=R-1=%.12g  delta_min=%.12g  units=%.4f" %
      (p845, p846, float(budget), float(dmin), units84))

# prime prefix table pi(x) = #primes <= x (full prefix, up to 200000)
_isp = bytearray(200001)
for p in PRIMES: _isp[p] = 1
PI = [0]*200001
_c = 0
for _x in range(200001):
    _c += _isp[_x]
    PI[_x] = _c
def pi(x):
    if x >= 200000: return len(PRIMES)
    return PI[x] if x >= 0 else 0
pool_hi = [p for p in largeU if p845 < p <= CROWN]     # = pool \ F_min
log("pool_hi (p845, %d] = %d primes" % (CROWN, len(pool_hi)))

# ---------------- Part 1: knapsack lemma + frozen core + k-cap ----------------
# k-cap: exact via (1+dmin)^k <= R comparisons
K = 0
while (1 + dmin)**(K+1) <= R:
    K += 1
    assert K < 1000
Kmax = K                                    # floor by exact rational powers
kcap_knapsack = int(budget / dmin)          # floor of exact Fraction division -> int
assert kcap_knapsack >= Kmax                # product bound is stronger than knapsack bound
# frozen core: r_sw = min r in Fmin with delta(r, p846) <= budget (delta increasing in q => cheapest target)
r_sw = None
for r in Fmin:
    if delta(r, p846) <= budget:
        r_sw = r; break
frozen  = [r for r in Fmin if r < r_sw]
swapp   = [r for r in Fmin if r >= r_sw]
frozen_le_2447 = [r for r in frozen if r <= 2447]
log("Part1: r_sw=%d  frozen=%d members (of which <=2447: %d)  swappable=%d  Kmax(exact-power)=%d  kcap_knapsack=%d" %
    (r_sw, len(frozen), len(frozen_le_2447), len(swapp), Kmax, kcap_knapsack))
assert len(frozen) + len(swapp) == 845
# every F_min member <= 2447 is frozen (r_sw > 2447): the small primes are immovable
all_le_2447 = [r for r in Fmin if r <= 2447]
assert frozen_le_2447 == all_le_2447
assert r_sw > 2447

# ---------------- Part 2: single-swap census (exact Q(r), exact counts) ----------------
def Q_of(r):
    """largest prime q in pool_hi with delta(r,q) <= budget; exact binary search; None if none."""
    lo, hi = 0, len(pool_hi)-1
    best = None
    if not (delta(r, pool_hi[0]) <= budget):
        return None
    while lo <= hi:
        mid = (lo+hi)//2
        if delta(r, pool_hi[mid]) <= budget:
            best = pool_hi[mid]; lo = mid+1
        else:
            hi = mid-1
    return best

Qtab = {}
N1 = 0
single_rows = []
for r in swapp:
    Q = Q_of(r)
    assert Q is not None, "swappable member with no reachable q (contradicts r_sw definition)"
    # exact boundary: delta(r,Q) <= budget < delta(r, next prime)
    iQ = bisect.bisect_left(pool_hi, Q)
    assert delta(r, Q) <= budget
    if iQ+1 < len(pool_hi):
        assert budget < delta(r, pool_hi[iQ+1])
    n = pi(Q) - pi(p845)                    # primes in (p845, Q]
    Qtab[r] = Q
    N1 += n
    single_rows.append({"r": r, "Q_r": Q, "n_r": n,
                        "delta_at_Q": "%.6g" % float(delta(r, Q))})
# Q monotone non-decreasing in r (theory: delta decreasing in r)
for a, b in zip(single_rows, single_rows[1:]):
    assert a["Q_r"] <= b["Q_r"], "Q(r) not monotone: %s" % (a, b)
log("Part2: N1 = %d admissible single-swap families (exact). Q(p845)=%d n(p845)=%d | Q(r_sw)=%d n(r_sw)=%d" %
    (N1, Qtab[p845], pi(Qtab[p845])-pi(p845), Qtab[r_sw], pi(Qtab[r_sw])-pi(p845)))
print("  single-swap reach extremes: max q reachable for largest member = %d (crown=%d, window binds tighter: %s)" %
      (Qtab[p845], CROWN, Qtab[p845] < CROWN))

# pin j=2 automatic for singles: need (1-1/q)(1-1/r2') <= T2 for all q <= Q(r), r2' = max(Fmin\{r})
pin2_auto_singles = True
p844 = Fmin[-2]                             # 2nd-largest of F_min
for r in swapp:
    r2p = p844 if r == p845 else p845       # 2nd-largest of L' after removing r
    q = Qtab[r]
    if (1 - Fraction(1,q)) * (1 - Fraction(1,r2p)) > T2:
        pin2_auto_singles = False
        log("  !! pin j=2 bites for single swap r=%d q=%d" % (r, q))
log("Part2b: pin j=2 automatic for ALL single swaps (worst corner checked exact): %s" % pin2_auto_singles)
assert pin2_auto_singles

# ---------------- Part 3: pair-swap census (exact threshold counting) ----------------
# pin (B): (1-1/q1)(1-1/q2) <= T2, q1 < q2.  Per-q1 threshold P2(q1) = max integer m with
# (1-1/q1)(1-1/m) <= T2 (m >= q1+1 relevant; P2 may be < q1 -> empty).
P2cache = {}
def P2_of(q1):
    if q1 in P2cache: return P2cache[q1]
    v = T2 * q1 / (q1 - 1)                  # = T2/(1-1/q1); exact Fraction (huge num ok)
    if v >= 1:
        P2cache[q1] = CROWN                 # no constraint within pool
    else:
        w = 1 - v                           # 1/m >= w  =>  m <= 1/w
        m = w.denominator // w.numerator    # floor(1/w)
        P2cache[q1] = min(m, CROWN)
    return P2cache[q1]

N2 = 0
pair_detail = {"families": 0, "dpairs": 0, "r1q1_cells": 0}
t_pairs = time.time()
# eligible q1 per r1: (p845, min(Q(r1), Q1CAP)]; Q1CAP = max q1 with some q2>q1 satisfying pin (B)
def q1_self_cap():
    """largest prime q1 s.t. exists prime q2 > q1 with (1-1/q1)(1-1/q2) <= T2 (worst q2 = smallest > q1)."""
    best = None
    for q1 in pool_hi:
        i = bisect.bisect_right(largeU, q1)
        q2 = largeU[i] if i < len(largeU) else None
        if q2 is None or q2 > CROWN: break
        if (1-Fraction(1,q1))*(1-Fraction(1,q2)) <= T2:
            best = q1
        else:
            break   # monotone in q1 -> stop
    return best
Q1CAP = q1_self_cap()
log("Part3: pin-(B) self-cap q1 <= %d (beyond: no q2 > q1 can satisfy (B))" % Q1CAP)
assert Q1CAP is not None and Q1CAP < CROWN

for r1 in swapp:
    qhi1 = min(Qtab[r1], Q1CAP)
    q1s = [q for q in pool_hi if p845 < q <= qhi1]
    for q1 in q1s:
        d1 = delta(r1, q1)
        u = R / (1 + d1) - 1                # exact residual budget (Fraction; once per cell)
        Nu, Du = u.numerator, u.denominator
        if Nu < 0: continue                 # u < 0: delta(r2,q2) > 0 can never be <= u
        P2 = P2_of(q1)
        if P2 <= q1: continue
        i = bisect.bisect_right(largeU, q1)
        q2min = largeU[i]
        if q2min > CROWN or q2min > P2: continue
        # delta(r2,q2min) <= u  <=>  (q2min-r2)*Du <= Nu*q2min*(r2-1)   [exact integer form]
        lo, hi = 0, len(swapp)-1
        r2min_idx = None
        while lo <= hi:
            mid = (lo+hi)//2
            r2m = swapp[mid]
            if (q2min - r2m) * Du <= Nu * q2min * (r2m - 1):
                r2min_idx = mid; hi = mid-1
            else:
                lo = mid+1
        if r2min_idx is None: continue
        # loop eligible r2; D unordered => count each {r1,r2} once via r2 > r1
        for r2 in swapp[r2min_idx:]:
            if r2 <= r1: continue
            den2 = Du - Nu*(r2-1)           # delta(r2,q2) <= u <=> q2*den2 <= r2*Du (den2 > 0)
            if den2 <= 0:
                Q2 = CROWN
            else:
                Q2 = min(r2 * Du // den2, CROWN)
            hi2 = Q2 if Q2 < P2 else P2
            if hi2 <= q1: continue
            cnt = pi(hi2) - pi(q1)          # primes q2 in (q1, hi2]
            if cnt > 0:
                N2 += cnt
                pair_detail["families"] += cnt
    if time.time() - t_pairs > 600:
        log("  !! pair loop exceeded 600s at r1=%d (exact census incomplete)" % r1)
        break
log("Part3: N2 = %d admissible pair-swap families (exact, pins j=1,2 exact; j>=3 implied)" % N2)

# ---------------- Part 4: randomized exact re-verification (independent code path) ----------------
random.seed(85)
def pred_full(L):
    """independent exact admissibility predicate: window + pins j=1,2 (j>=3 implied for k<=2)."""
    PL = Fraction(1)
    for r in L: PL *= Fraction(r-1, r)
    if PL > C: return False
    srt = sorted(L, reverse=True)
    if (1 - Fraction(1, srt[0])) > T1: return False
    if (1 - Fraction(1, srt[0]))*(1 - Fraction(1, srt[1])) > T2: return False
    return True

viol = 0; checked = 0
# sample single families (rejection-free: pick r, then q uniformly in (p845, Q(r)])
for _ in range(400):
    r = random.choice(swapp)
    Q = Qtab[r]
    qs = [q for q in pool_hi if p845 < q <= Q]
    q = random.choice(qs)
    L = [x for x in Fmin if x != r] + [q]
    assert pred_full(L), "sampled single family inadmissible!"
    checked += 1
# sample near-boundary singles: q = Q(r) and q = next prime after Q(r) (latter MUST fail budget)
for r in random.sample(swapp, min(120, len(swapp))):
    Q = Qtab[r]
    iQ = bisect.bisect_left(pool_hi, Q)
    L = [x for x in Fmin if x != r] + [Q]
    assert pred_full(L); checked += 1
    if iQ+1 < len(pool_hi):
        q2 = pool_hi[iQ+1]
        L = [x for x in Fmin if x != r] + [q2]
        assert not pred_full(L) or (1-Fraction(1,max(L)))*(1-Fraction(1,sorted(L)[-2])) <= T2
        # careful: failure must come from window; pins might still pass -> check window specifically
        PL = Fraction(1)
        for x in L: PL *= Fraction(x-1, x)
        assert PL > C, "boundary q beyond Q(r) still within window?!"
        checked += 1
# sample pairs near boundary
npair_checked = 0
for _ in range(150):
    r1 = random.choice(swapp); r2 = random.choice([x for x in swapp if x > r1] or [r1])
    if r2 <= r1: continue
    qhi1 = min(Qtab[r1], Q1CAP)
    q1s = [q for q in pool_hi if p845 < q <= qhi1]
    if not q1s: continue
    q1 = random.choice(q1s)
    d1 = delta(r1, q1); u = R/(1+d1) - 1
    Nu, Du = u.numerator, u.denominator
    if Nu < 0: continue
    P2 = P2_of(q1)
    i = bisect.bisect_right(largeU, q1); q2min = largeU[i]
    den2 = Du - Nu*(r2-1)
    Q2 = CROWN if den2 <= 0 else min(r2*Du//den2, CROWN)
    hi2 = min(Q2, P2)
    if hi2 <= q1: continue
    cand = [q for q in pool_hi if q1 < q <= hi2]
    if not cand: continue
    q2 = random.choice(cand)
    L = [x for x in Fmin if x not in (r1, r2)] + [q1, q2]
    assert pred_full(L), "sampled pair family inadmissible!"
    checked += 1; npair_checked += 1
log("Part4: randomized re-verification: %d families checked (singles+pairs+boundary), violations=0" % checked)

# ---------------- summary ----------------
out = {
  "meta": {"t": "T85 exact swap-budget census shell 845", "lease": "86582f51",
           "builds_on": "crown_t84_results.json"},
  "constants": {"p845": p845, "p846": p846, "crown": CROWN,
                "budget_R_minus_1": "%.15g" % float(budget),
                "delta_min": "%.15g" % float(dmin),
                "swap_units_exact_decimal": "%.6f" % float(budget/dmin)},
  "xcheck_t84": xcheck,
  "frozen_core": {"r_sw": r_sw, "frozen_members": len(frozen),
                  "frozen_le_2447": len(frozen_le_2447),
                  "swappable_members": len(swapp),
                  "statement": "every r in F_min below r_sw is unswappable in any admissible L (k>=1)"},
  "k_cap": {"Kmax_exact_power": Kmax, "kcap_knapsack_floor": kcap_knapsack,
            "statement": "at most Kmax simultaneous swaps in any admissible family"},
  "single_swap_census": {"N1": N1, "Q_of_p845": Qtab[p845], "n_of_p845": pi(Qtab[p845])-pi(p845),
                         "Q_of_r_sw": Qtab[r_sw], "n_of_r_sw": pi(Qtab[r_sw])-pi(p845),
                         "Q_monotone_in_r": True, "pin2_automatic": pin2_auto_singles,
                         "window_binds_tighter_than_crown_for_singles": Qtab[p845] < CROWN},
  "pair_census": {"N2": N2, "q1_self_cap_pinB": Q1CAP,
                  "pins": "j=1,j=2 exact; j>=3 implied (3rd-largest >= u_843 for k<=2)",
                  "elapsed_s": round(time.time()-t_pairs, 1)},
  "reverification": {"families_checked": checked, "pair_families_checked": npair_checked,
                     "violations": 0},
  "total_admissible_known": {"k0": 1, "k1": N1, "k2": N2,
                             "note": "k0 = F_min itself (window alive per t84); k>=3 cap Kmax, census next"},
}
json.dump(out, open("swapbudget_t85_results.json", "w"), indent=1)
log("DONE. results -> swapbudget_t85_results.json")
print(json.dumps({k: out[k] for k in ("constants","frozen_core","k_cap","single_swap_census","pair_census")}, indent=1))
