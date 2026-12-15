#!/usr/bin/env python3
"""T84 PINNED-PRODUCT CROWN CONSTRAINT (PPCC) + boundary descent kill -- a254576 equation-core
child (lease 86582f51; omega>=845 core of oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2).

Family: n odd, squarefree, 3!-n, 5!-n, n+1 = 3*phi(n), omega(n) >= 845.
Split: A = primes of n in [7,541] (subset of small97), L = primes of n > 541, b = |L| >= 845
(b <= 844 dead: banked t63/t82 bound(b) = m97*B*PminU(b) > 1/3 + 1/(3n) for b <= 844).
Constants (exact Fractions; B banked from cnf_bound2_t63_results.json):
  m97      = prod_{p in small97} (1 - 1/p)
  B        = provenB (14-clause CNF boost lower bound; P(A) >= m97*B for every family A)
  PminU(k) = prod over k smallest primes > 541 of (1 - 1/p);  PminU(0) = 1
  M_k      = integer product of the k smallest primes > 541   (n >= M_b for shell b)

THEOREM (PPCC). Let r_1 > r_2 > ... > r_b be the primes of L, S_j = support(n) minus {r_1..r_j}.
For every 1 <= j <= b with b - j <= 844:
    P(S_j) = P(n) / prod_{i<=j} (1 - 1/r_i),   P(n) = 1/3 + 1/(3n) <= 1/3 + 1/(3*M_b),
    P(S_j) = P(A) * P(L \ {top j}) >= m97 * B * PminU(b-j)   [A unchanged: top j all in L;
              boost(O') unchanged; P(L \ {top j}) >= PminU(b-j)]
  =>  prod_{i<=j} (1 - 1/r_i)  <=  T(b,j) := (1/3 + 1/(3*M_b)) / (m97*B*PminU(b-j))  < 1
  =>  r_j <= 1/(1 - T(b,j)^(1/j))          (compose with r_j <= r_{j-1}).
The pin (b,j) is satisfiable iff PminU(j) <= T(b,j)  (j smallest large primes); else shell b EMPTY.

COROLLARY (boundary descent kill). D_r := 3*phi(s) - s with s = n/r (r = r_1 = max prime) is a
positive odd integer (s >= 3), (r-1) | (s+1), r = 1 + (s+1)/D_r, and D_r = (n+r)/(r*(r-1)).
If D_r = 1 then s+1 = 3*phi(s) (s is a smaller solution), n+1 = (s+1)^2, r = s+2.
For b = 845: D_r = 1 would give s a solution with |L(s)| = 844, so
    m97*B*PminU(844) <= P(s) = 1/3 + 1/(3s) <= 1/3 + 1/(3*M_844) < m97*B*PminU(844)
(verified exact below) -- contradiction. Hence D_r >= 3 at shell 845; descent chains terminate at
shell 845 and have length <= b - 845.

Part 3 validates the pinning identities on EVERY solution n <= 1e7 (odd; n == 2 mod 3 implied;
even only n = 2).

KEPT as equation-core child evidence (t84 PPCC); delete when the child resolves (PR filed/merged
or released). Companion results: crown_t84_results.json.
"""
import json, math, array
from fractions import Fraction

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

def prodfr(fs):
    r = Fraction(1)
    for f in fs: r *= f
    return r

def is_prime(x):
    if x < 2: return False
    if x % 2 == 0: return x == 2
    d = 3
    while d*d <= x:
        if x % d == 0: return False
        d += 2
    return True

res63 = json.load(open("cnf_bound2_t63_results.json"))
B = Fraction(res63["provenB"])
UB = Fraction(res63["UB"])
small97 = [p for p in sieve(541) if 7 <= p <= 541]
assert len(small97) == 97
m97 = prodfr([Fraction(p-1,p) for p in small97])
R97 = 1
for p in small97: R97 *= p
nmin98 = R97*547
PRIMES = sieve(200000)
largeU = [p for p in PRIMES if p > 541]
assert len(largeU) >= 1000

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

bound = lambda k: m97*B*PminU(k)
out = {"meta": {"t": "T84 PPCC crown + boundary descent", "lease": "86582f51"}}

# ---------- Part 0: cross-checks vs banked t63/t82 ----------
cap98 = (Fraction(1,3)+Fraction(1,3*nmin98))/(m97*B)
capUB = (Fraction(1,3)+Fraction(1,3*nmin98))/(m97*UB)
k1 = next(k for k in range(1,3000) if PminU(k) <= cap98)
k2 = next(k for k in range(1,3000) if PminU(k) <= capUB)
xcheck = {"kstar_proven_recomputed": k1, "kstar_proven_banked": res63["kstar_proven"],
          "kstar_if_UB_recomputed": k2, "kstar_if_UB_banked": res63["kstar_if_UB"],
          "bound844": str(round(float(bound(844)),10)), "bound844_t82": "0.3333561489",
          "bound845": str(round(float(bound(845)),10)), "bound845_t82": "0.3333114571",
          "match": (k1 == res63["kstar_proven"] and k2 == res63["kstar_if_UB"]
                    and abs(float(bound(844))-0.3333561489) < 1e-9
                    and abs(float(bound(845))-0.3333114571) < 1e-9)}
print("Part0 kstar recomputed: proven=%d (banked %d), UB=%d (banked %d) -> %s" %
      (k1, res63["kstar_proven"], k2, res63["kstar_if_UB"], "MATCH" if xcheck["match"] else "MISMATCH"))
print("Part0 bound(844)=%s (t82 0.3333561489)  bound(845)=%s (t82 0.3333114571)" %
      (xcheck["bound844"], xcheck["bound845"]))
out["xcheck"] = xcheck

# ---------- Part 1: PPCC crown table ----------
TH = 844
def r_bound_exact(j, T):
    """largest prime r with ((r-1)/r)^j <= T (exact; float seed + exact verify)."""
    if T >= 1: return None
    tf = float(T)
    if j == 1:
        hi = int(Fraction(1,1)/(1-T))   # exact floor of 1/(1-T)
    else:
        seed = 1.0/(1.0 - math.exp(math.log(tf)/j))
        hi = int(seed*1.02) + 10
    def ok(r):
        return (Fraction(r-1,r)**j) <= T
    while hi >= 542 and not ok(hi):
        hi -= 1
    lo = 542
    while lo < hi:
        mid = (lo+hi+1)//2
        if ok(mid): lo = mid
        else: hi = mid-1
    if lo < 547: return None
    r = lo
    while r >= 547 and not is_prime(r): r -= 1
    return r if r >= 547 else None

threshold_rows = {}
samples = {}
crown845 = None
for b in range(845, 901):
    Mb = M_of(b)
    num = Fraction(1,3) + Fraction(1, 3*Mb)
    jt = b - TH            # threshold pin (sharpest crown per shell); jt >= 1 for b >= 845
    Tt = num/(m97*B*PminU(TH))
    alive_t = PminU(jt) <= Tt
    rb = r_bound_exact(jt, Tt)
    threshold_rows[b] = {"j": jt, "T": str(round(float(Tt),12)), "alive": alive_t, "r_j_le": rb}
    row = {}
    for j in sorted({1, 2, b} & set(range(1, b+1))):
        T = num/(m97*B*PminU(b-j))
        row[j] = {"T": str(round(float(T),12)), "alive": PminU(j) <= T,
                  "r_j_le": r_bound_exact(j, T), "exact": True}
        if b == 845 and j == 1:
            crown845 = row[1]["r_j_le"]
    samples[str(b)] = row
    print("b=%d threshold j=%d: T=%.10f alive=%s r_%d<=%s" % (b, jt, float(Tt), alive_t, jt, rb))
out["ppcc_threshold_table"] = threshold_rows
out["ppcc_samples"] = samples
out["crown845_rmax_le"] = crown845

# b=845 search-space narrowing
Mb845 = M_of(845)
capL845 = (Fraction(1,3)+Fraction(1,3*Mb845))/(m97*B)
p845, p846 = largeU[844], largeU[845]
# minimal single-swap P(L) increase: replace the largest member p845 by the next prime p846
minswap = Fraction(p845*(p846-1), p846*(p845-1)) - 1
slack = capL845/PminU(845) - 1
pool = [p for p in largeU if crown845 and p <= crown845]
out["shell845"] = {
    "crown_rmax_le": crown845,
    "second_largest_le": samples["845"][2]["r_j_le"],
    "smallest_large_prime_le": samples["845"][845]["r_j_le"],
    "prime_pool_in_(541,crown]": len(pool),
    "P_L_window": {"lo_PminU845": str(round(float(PminU(845)),12)),
                   "hi_capL845": str(round(float(capL845),12)),
                   "alive": PminU(845) <= capL845},
    "slack_ratio": str(round(float(slack),12)),
    "min_swap_factor_minus_1": str(round(float(minswap),12)),
    "swap_units_fit": str(round(float(slack/minswap),1)) if minswap > 0 else "inf",
}
print("Part1 shell845: crown r_max<=%s r2<=%s rmin<=%s pool=%d P(L) window [%.9f, %.9f] alive=%s slack=%.3e minswap=%.3e swap-units=%.0f" %
      (crown845, out["shell845"]["second_largest_le"], out["shell845"]["smallest_large_prime_le"],
       len(pool), float(PminU(845)), float(capL845), PminU(845) <= capL845,
       float(slack), float(minswap), float(slack/minswap) if minswap > 0 else -1))

# ---------- Part 2: boundary descent kill ----------
M844 = M_of(844)
margin = bound(844) - (Fraction(1,3)+Fraction(1,3*M844))
kill844 = margin > 0
out["descent"] = {"bound844_gt_1_3_plus_1_3M844": kill844,
                  "margin": str(float(margin)),
                  "D_ge_3_at_shell845": kill844,
                  "chain_length_le": "b-845"}
print("Part2 boundary descent: bound(844)-(1/3+1/(3*M844)) = %.3e > 0 : %s => D_r >= 3 at shell 845" % (float(margin), kill844))

# ---------- Part 3: small-solution identity validation ----------
N = 10**7
phi = array.array("i", range(N+1))
for i in range(2, N+1):
    if phi[i] == i:
        for j in range(i, N+1, i):
            phi[j] -= phi[j]//i
def factor(x):
    fs = []; d = 2; m = x
    while d*d <= m:
        while m % d == 0: fs.append(d); m //= d
        d += 1 if d == 2 else 2
    if m > 1: fs.append(m)
    return fs
sols = [2] if 3*phi[2] == 3 else []
for n in range(5, N+1, 6):     # n = 6k+5: odd, n == 2 mod 3 (necessary)
    if 3*phi[n] == n+1:
        sols.append(n)
val = []
for n in sols:
    fs = factor(n)
    sqfree = len(set(fs)) == len(fs)
    r = max(fs); s = n//r
    sfs = factor(s)
    phi_s = 1
    for p in sfs: phi_s *= (p-1)
    D = 3*phi_s - s
    checks = {
        "n": n, "factors": fs, "omega": len(fs), "squarefree": sqfree, "D": D,
        "eq": 3*(r-1)*phi_s == n+1,
        "D_pos": D > 0,
        "D_odd_or_s1": (D % 2 == 1) if s >= 3 else (D == 2),
        "Drm1_s1": D*(r-1) == s+1,
        "r1_dvd": (s+1) % (r-1) == 0,
        "r_formula": r == 1 + (s+1)//D if D != 0 and (s+1) % D == 0 else False,
        "D1_square": (D != 1) or (n+1 == (s+1)**2 and 3*phi_s == s+1 and r == s+2),
    }
    ok = all(v for k2, v in checks.items() if k2 not in ("n", "factors", "omega", "D", "squarefree")) and sqfree
    checks["all_ok"] = ok
    val.append(checks)
    print("Part3 solution n=%d: omega=%d sqfree=%s D=%d all_ok=%s" % (n, len(fs), sqfree, D, ok))
odd_sols = [n for n in sols if n % 2 == 1]
out["small_solutions"] = {"bound": N, "all": sols, "odd": odd_sols,
                          "odd_count": len(odd_sols), "validation": val}
print("Part3: solutions n<=%d: %s (odd: %s, count %d)" % (N, sols, odd_sols, len(odd_sols)))

with open("crown_t84_results.json", "w") as f:
    json.dump(out, f, indent=1)
print("saved crown_t84_results.json")
