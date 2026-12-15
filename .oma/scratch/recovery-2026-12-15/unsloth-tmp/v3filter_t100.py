# v3filter_t100.py - equation-core (lease 86582f51, 2pt) COMPLETE VALUATION FILTER SYSTEM.
# Turn 100. Purpose: (1) extend the t99 exact-2-adic filter kill to the exact 3-adic side
# condition (equation n+1 = 3*phi(n) => v3(n+1) = 1 + sum v3(q-1) EXACTLY, now ALSO a Lean
# theorem: filter_three_adic_exact in E254576_H2_draft.lean); (2) re-run the 2-adic test on
# the SAME 160,840 corners as an in-script cross-check of rsolve_t99.py's verdict;
# (3) bank the combined verdict. Tests are pure modular arithmetic (no big ints).
# DELETE when the equation-core child resolves (PR filed/merged or lease released).
# Results -> v3filter_t100_results.json + v3filter_t100_run.log
import json, time, itertools, sys
from sympy import primerange

T0 = time.time()
log = []
def P(*a):
    s = " ".join(str(x) for x in a)
    print(s); log.append(s); sys.stdout.flush()

def v(x, p):
    k = 0
    while x % p == 0:
        x //= p; k += 1
    return k

small97 = [q for q in primerange(7, 542)]
assert len(small97) == 97
large = list(primerange(543, 200000))
L845 = large[:845]

def test2(primes):
    """2-adic filter: n+1 = 2^K mod 2^(K+1), K = sum v2(q-1). Returns pass?"""
    K = sum(v(q - 1, 2) for q in primes)
    mod = 1 << (K + 1)
    nmod = 1
    for q in primes:
        nmod = (nmod * (q % mod)) % mod
    return nmod == ((1 << K) - 1) % mod

def test3(primes):
    """3-adic filter: v3(n+1) = 1 + S exactly, S = sum v3(q-1)
    <=> prod q = -1 mod 3^(1+S) AND prod q != -1 mod 3^(2+S). Returns pass?"""
    S = sum(v(q - 1, 3) for q in primes)
    m1 = 3 ** (S + 1)
    m2 = 3 ** (S + 2)
    nmod = 1
    for q in primes:
        nmod = (nmod * (q % m2)) % m2
    return (nmod % m1 == m1 - 1) and (nmod != m2 - 1)

results = {"families": {}, "combined": {}}
tot = {"n2": 0, "k2": 0, "n3": 0, "k3": 0, "neither": 0}

def run_family(name, corners):
    t = time.time()
    n = k2 = k3 = neither = 0
    for primes in corners:
        p2, p3 = test2(primes), test3(primes)
        n += 1
        if not p2: k2 += 1
        if not p3: k3 += 1
        if not p2 and not p3: neither += 1
    results["families"][name] = {"tested": n, "killed_2adic": k2, "killed_3adic": k3,
                                 "killed_both": neither, "secs": round(time.time() - t, 1)}
    P(f"[{name}] tested={n} killed_2adic={k2} killed_3adic={k3} killed_both={neither} ({time.time()-t:.0f}s)")
    tot["n2"] += n; tot["k2"] += k2; tot["k3"] += k3
    tot["neither"] += neither

# Family 1-3: erasure corners (A = small97 minus <=3 primes, L = L845) - same as t99
for e in (1, 2, 3):
    corners = ([q for i, q in enumerate(small97) if i not in set(c)] + L845
               for c in itertools.combinations(range(97), e))
    run_family(f"erasure{e}", corners)

# Family 4: top-shell swaps at the t82 saturation corner (A = small97\{7}, L = L845-{7459}+{q'})
A7 = [q for q in small97 if q != 7]
q_top = L845[-1]
Lswap = L845[:-1]
qp = [q for q in primerange(q_top + 2, 100001) if q_top < q <= 100000]
def swap_corners():
    for q2 in qp:
        yield A7 + Lswap + [q2]
run_family("topshell_swaps", swap_corners())

# Cross-check totals against rsolve_t99.py (160,840 corners, zero 2-adic survivors)
results["combined"] = {
    "total_tested": tot["n2"], "killed_2adic": tot["k2"], "killed_3adic": tot["k3"],
    "killed_both": tot["neither"],
    "t99_crosscheck_2adic_zero_survivors": (tot["k2"] == tot["n2"]),
    "verdict": "ALL corners fail the exact 3-adic filter" if tot["k3"] == tot["n2"]
               else "3-adic filter leaves %d survivors" % (tot["n2"] - tot["k3"]),
    "secs_total": round(time.time() - T0, 1)}
P("[combined]", json.dumps(results["combined"], indent=1))

with open("v3filter_t100_results.json", "w") as f:
    json.dump(results, f, indent=1)
with open("v3filter_t100_run.log", "w") as f:
    f.write("\n".join(log) + "\n")
P("[done] EXIT 0")
