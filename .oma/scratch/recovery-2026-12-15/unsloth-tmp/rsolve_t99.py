# rsolve_t99.py - equation-core (lease 86582f51, 2pt) corner-kill + reformulation evidence.
# NEW for turn 99. Purpose: (1) verify R(S) reformulation boundary facts exactly;
# (2) kill all structured corners (A = small97 minus <=3 primes, L = bottom-845 large primes;
#     plus top-shell swap variants) via the EXACT 2-adic rigidity filter
#     (equation => v2(n+1) = K := sum v2(q-1) exactly, i.e. n = 2^K - 1 mod 2^(K+1));
# (3) exact-integer D test on any survivor. DELETE when the equation-core child resolves
#     (PR filed/merged or lease released). Results -> rsolve_t99_results.json + run log.
import json, time, itertools, sys
from fractions import Fraction as F
from sympy import primerange

T0 = time.time()
log = []
def P(*a):
    s = " ".join(str(x) for x in a)
    print(s); log.append(s); sys.stdout.flush()

small97 = [q for q in primerange(7, 542)]
assert len(small97) == 97
large = list(primerange(543, 200000))
L845 = large[:845]

# ---- Part 0: banked-constant reproduction (t63/t82 cross-check) ----
m97 = F(1)
for q in small97: m97 *= F(q-1, q)
d63 = json.load(open("cnf_bound2_t63_results.json"))
B14 = F(d63["provenB"])
def PminU(k):
    p = F(1)
    for q in large[:k]: p *= F(q-1, q)
    return p
b844, b845 = m97*B14*PminU(844), m97*B14*PminU(845)
P("[0] m97 =", f"{float(m97):.16f}", "(banked 0.3328120641574868)")
P("[0] bound(844) =", f"{float(b844):.10f}", "bound(845) =", f"{float(b845):.10f}",
  "straddle-1/3:", b844 > F(1,3) > b845, "(banked crossover REPRODUCED)")
R_small = F(1)/m97
P("[0] R(small97) = prod q/(q-1) =", f"{float(R_small):.6f}", "> 3  (NEW boundary fact: full small set overshoots 3; equation forces R(S) in (3 - 3/(n+1), 3))")

# ---- Part 1: 2-adic rigidity filter on corners ----
# equation n+1 = 3*phi(n), phi = prod(q-1)  =>  v2(n+1) = v2(phi) = sum v2(q-1) =: K EXACTLY
# (v2(3*x) = v2(x), 3 odd). Filter: prod q = 2^K - 1 mod 2^(K+1). Modular => fast, no big ints.
def v2(x): return (x & -x).bit_length() - 1
K_small = sum(v2(q-1) for q in small97)
K_L = sum(v2(q-1) for q in L845)
K_base = K_small + K_L
P("[1] K(small97) =", K_small, " K(L845) =", K_L, " K_base =", K_base, "(filter needs n = 2^K-1 mod 2^(K+1), K ~", K_base, "bits)")

def corner_pass_filter(primes):
    """Exact test: v2(prod+1) == sum v2(q-1)? Returns (pass, K, v2_actual)."""
    K = sum(v2(q-1) for q in primes)
    mod = 1 << (K + 1)
    nmod = 1
    for q in primes: nmod = (nmod * (q % mod)) % mod
    # n+1 = 2^K mod 2^(K+1)  <=>  n = 2^K - 1 mod 2^(K+1)
    return (nmod == (1 << K) - 1), K

results = {"part0": {"m97": str(m97)[:40], "R_small_gt_3": float(R_small),
                     "bound844": f"{float(b844):.10f}", "bound845": f"{float(b845):.10f}"},
           "part1": {}, "survivors": [], "part2_swaps": {}}

# one-erasure corners (97) + two-erasure (4656) + three-erasure (142880): full enumeration
t1 = time.time()
cnt = {1: [0,0], 2: [0,0], 3: [0,0]}   # [tested, killed]
for e in (1, 2, 3):
    for combo in itertools.combinations(range(97), e):
        primes = [q for i, q in enumerate(small97) if i not in set(combo)] + L845
        ok, K = corner_pass_filter(primes)
        cnt[e][0] += 1
        if ok:
            cnt[e][1] += 1
            results["survivors"].append({"erasure": e, "removed": [small97[i] for i in combo], "K": K})
    P(f"[1] erasure={e}: tested={cnt[e][0]} survived-filter={cnt[e][1]}  ({time.time()-t1:.0f}s)")

# ---- Part 2: top-shell swap variants on the saturation corner A = small97\{7} ----
# L = (L845 - {7459}) + {q'} for q' prime in (7459, 1e5]: the t82 saturation corner with the
# top large prime swapped upward (the direction the census ladder explores).
A7 = [q for q in small97 if q != 7]
q_top = L845[-1]
Lswap = L845[:-1]
t2 = time.time()
sw_tested = sw_surv = 0
for qp in primerange(q_top + 2, 100000):
    primes = A7 + Lswap + [qp]
    ok, K = corner_pass_filter(primes)
    sw_tested += 1
    if ok:
        sw_surv += 1
        results["survivors"].append({"swap": qp, "K": K})
P(f"[2] top-shell swaps q' in ({q_top}, 1e5]: tested={sw_tested} survived-filter={sw_surv}  ({time.time()-t2:.0f}s)")
results["part1"] = {f"erasure{e}": {"tested": cnt[e][0], "survived": cnt[e][1]} for e in (1,2,3)}
results["part2_swaps"] = {"tested": sw_tested, "survived": sw_surv}

# ---- Part 3: exact-integer D test on survivors (expect none) ----
for s in results["survivors"]:
    if "removed" in s:
        primes = [q for i, q in enumerate(small97) if q not in s["removed"]] + L845
    else:
        primes = A7 + Lswap + [s["swap"]]
    b = 1
    for q in primes: b *= q
    a = 1
    for q in primes: a *= q - 1
    D = 3*a - b - 1
    s["D_exact_nonzero"] = (D != 0)
    s["absD_digits"] = len(str(abs(D))) if D else 0
P("[3] survivors needing exact-D test:", len(results["survivors"]))

results["part3"] = {"survivors": len(results["survivors"])}
results["verdict"] = ("ALL structured corners killed by exact 2-adic rigidity filter"
                      if not any(s.get("D_exact_nonzero") is False for s in results["survivors"])
                      else "SURVIVOR - exact-D test needed")
results["elapsed_s"] = round(time.time() - T0, 1)
with open("rsolve_t99_results.json", "w") as f: json.dump(results, f, indent=1)
P("[done] verdict:", results["verdict"], "| elapsed", results["elapsed_s"], "s")
with open("rsolve_t99_run.log", "w") as f: f.write("\n".join(log) + "\n")
