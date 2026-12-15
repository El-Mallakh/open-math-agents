# ufilter_t101.py - equation-core (lease 86582f51, 2pt) UNIFORM SMALL-MODULUS KILL SEARCH.
# Turn 101. Candidate (a) of the t100 plan: find the smallest prime u such that the exact
# equation n + 1 = 3*phi(n) fails mod u for EVERY corner of the bounded L-family:
#   erasure corners: primes = (small97 \ E) + L845 for |E| in {0,1,2,3}  (1 + 97 + 4656 + 147440)
#   top-shell swaps: primes = A7 + (L845 \ {q_top}) + [q2], q2 prime in (q_top, 10^5]  (8647)
# Total 160,841 checks (t99/t100 tested 160,840; E=empty added as bonus completeness case).
# Family construction mirrors v3filter_t100.py EXACTLY (counts asserted below).
# Method: for erasure corners multiply the equation by the unit e_E*d_E (u > 541 => invertible),
# giving g(E) = a*d_E + e_E*d_E - b*e_E (mod u), a = P*M_L, b = 3*M*M_L; swaps are linear in q2.
# A uniform u => kernel-checkable Lean certificate at b1_elim scale (pure small modular arithmetic).
# Created for the t101 equation-core turn. DELETE when the theorem is banked in the draft
# (or the search is declared exhausted) - same rule as v3filter_t100.*.
# Results -> ufilter_t101_results.json + ufilter_t101_run.log
import json, time, sys, itertools
import numpy as np

T0 = time.time()
log = []
def P(*a):
    s = " ".join(str(x) for x in a)
    print(s); log.append(s); sys.stdout.flush()

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

# ---- family constants (mirror v3filter_t100.py) ----
ALL = sieve(200001)
small97 = [q for q in ALL if 7 <= q <= 541]
assert len(small97) == 97
large = [q for q in ALL if 543 <= q < 200000]
L845 = large[:845]
assert len(L845) == 845
q_top = L845[-1]
P_small = 1
for q in small97: P_small *= q
M_small = 1
for q in small97: M_small *= (q-1)
M_L = 1
for q in L845: M_L *= (q-1)
M_Ln = 1
for q in L845: M_Ln *= q
A7 = [q for q in small97 if q != 7]
assert len(A7) == 96
Lsw = L845[:-1]
assert len(Lsw) == 844
A7prod = 1
for q in A7: A7prod *= q
MA7 = 1
for q in A7: MA7 *= (q-1)
Lswprod = 1
for q in Lsw: Lswprod *= q
MLsw = 1
for q in Lsw: MLsw *= (q-1)
QP = [q for q in sieve(100001) if q_top < q <= 100000]
assert len(QP) == 8647, len(QP)
P("[setup] small97=97 L845=845 (q_top=%d) A7=96 Lsw=844 QP=8647 total_corners=%d" % (q_top, 1+97+4656+147440+8647))

# ---- SELF-TEST (v2): formula vs direct big-int computation on random corners ----
# v1 BUG: erasure 'a' used M_L = prod(q-1) over L845 instead of M_Ln = prod(q); v1's u=547
# "kill-all" verdict was an ARTIFACT (wrong congruence). This self-test pins the formula.
import random
random.seed(101)
def g_formula(u, E):
    """g(E) = e_E*d_E*(n+1-3phi) mod u for erasure corner (small97\E) + L845; E = frozenset of indices."""
    a = (P_small % u) * (M_Ln % u) % u
    b = 3 * (M_small % u) * (M_L % u) % u
    eE, dE = 1, 1
    for i in E:
        eE = eE * (small97[i] % u) % u
        dE = dE * ((small97[i] - 1) % u) % u
    return (a * dE + eE * dE - b * eE) % u, eE, dE
def g_direct(u, primes):
    n = 1
    for q in primes: n *= q
    phi = 1
    for q in primes: phi *= (q - 1)
    return (n + 1 - 3 * phi) % u
ST_PRIMES = [547, 1009, 65537, 1000003, 15485863]
for u in ST_PRIMES:
    for _ in range(6):
        e = random.choice([0, 1, 2, 3])
        E = frozenset(random.sample(range(97), e)) if e else frozenset()
        primes = [small97[i] for i in range(97) if i not in E] + L845
        g, eE, dE = g_formula(u, E)
        val = g_direct(u, primes)
        assert (val * eE * dE) % u == g % u, ("ERASURE MISMATCH", u, sorted(E), val, g)
    for _ in range(6):
        q2 = random.choice(QP)
        primes = A7 + Lsw + [q2]
        alpha = (A7prod * Lswprod - 3 * MA7 * MLsw) % u
        beta = (1 + 3 * MA7 * MLsw) % u
        assert g_direct(u, primes) == (alpha * (q2 % u) + beta) % u, ("SWAP MISMATCH", u, q2)
P("[selftest] OK: formula == direct big-int on %d primes x 12 random corners each (erasure E=0..3 + swaps)" % len(ST_PRIMES))

# ---- erasure index arrays (u-independent, precomputed once) ----
IDX1 = np.array(list(itertools.combinations(range(97), 1)), dtype=np.int32).reshape(97, 1)
IDX2 = np.array(list(itertools.combinations(range(97), 2)), dtype=np.int32)
IDX3 = np.array(list(itertools.combinations(range(97), 3)), dtype=np.int32)
assert len(IDX1) == 97 and len(IDX2) == 4656 and len(IDX3) == 147440
QPnp = np.array(QP, dtype=np.int64)

def first_survivor(u):
    """Return (batch, n_surv, examples) for the first batch with a survivor; batch='ALL' if u kills everything."""
    a = (P_small % u) * (M_Ln % u) % u
    b = 3 * (M_small % u) * (M_L % u) % u
    q1 = np.array(small97, dtype=np.int64) % u
    d1 = (q1 - 1) % u
    # E = empty: g = a + 1 - b  (e=d=1)
    if (a + 1 - b) % u == 0:
        return ("E0", 1, [])
    # |E|=1
    g1 = (a * d1 + q1 * d1 - b * q1) % u
    s = np.flatnonzero(g1 == 0)
    if len(s): return ("E1", int(len(s)), [small97[int(i)] for i in s[:5]])
    # |E|=2
    i2, j2 = IDX2[:, 0], IDX2[:, 1]
    e2 = q1[i2] * q1[j2] % u
    d2 = d1[i2] * d1[j2] % u
    g2 = (a * d2 + e2 * d2 - b * e2) % u
    s = np.flatnonzero(g2 == 0)
    if len(s): return ("E2", int(len(s)), [(small97[int(i2[k])], small97[int(j2[k])]) for k in s[:5]])
    # |E|=3
    i3, j3, k3 = IDX3[:, 0], IDX3[:, 1], IDX3[:, 2]
    e3 = q1[i3] * q1[j3] % u
    e3 = e3 * q1[k3] % u
    d3 = d1[i3] * d1[j3] % u
    d3 = d3 * d1[k3] % u
    g3 = (a * d3 + e3 * d3 - b * e3) % u
    s = np.flatnonzero(g3 == 0)
    if len(s): return ("E3", int(len(s)), [(small97[int(i3[k])], small97[int(j3[k])], small97[int(k3[k])]) for k in s[:5]])
    # swaps: alpha*q2 + beta
    alpha = (A7prod * Lswprod - 3 * MA7 * MLsw) % u
    beta = (1 + 3 * MA7 * MLsw) % u
    gS = (alpha * (QPnp % u) + beta) % u
    s = np.flatnonzero(gS == 0)
    if len(s): return ("SWAP", int(len(s)), [QP[int(x)] for x in s[:5]])
    return ("ALL", 0, [])

results = {"meta": {"script": "ufilter_t101.py", "turn": 101, "version": 2,
                    "family": "erasure<=3 from small97 x L845 (+E=empty) and top-shell swaps; 160,841 corners",
                    "method": "exact equation mod u; erasure multiplied by unit e_E*d_E (u>541)",
                    "v1_bug": "a used M_L=prod(q-1) over L845 instead of M_Ln=prod(q); v1 u=547 verdict was an artifact; fixed + self-tested in v2"},
           "scan": {}}
UMAX = 2_000_000
primes = [u for u in sieve(UMAX) if u > 541]
found = None
t_hist = time.time()
tried = 0
for u in primes:
    tried += 1
    batch, nsv, ex = first_survivor(u)
    if batch == "ALL":
        found = u
        P("[FOUND] u=%d kills ALL 160,841 corners (mod-u equation fails everywhere). tried=%d primes, %.1fs" % (u, tried, time.time()-T0))
        break
    if u <= 100000 or tried % 5000 == 0:
        P("  u=%d: survivors in %s (%d) e.g. %s" % (u, batch, nsv, str(ex)[:120]))
results["scan"] = {"umax": UMAX, "tried": tried, "found_u": found,
                   "secs": round(time.time()-T0, 1)}
if found is None:
    results["scan"]["verdict"] = "NO uniform prime modulus <= %d" % UMAX
    P("[verdict] no uniform u <= %d in %.1fs" % (UMAX, time.time()-T0))
else:
    # full verification at the found u + margin stats for the narrative
    batch, nsv, ex = first_survivor(found)
    results["scan"]["verify"] = {"batch": batch, "survivors": nsv}
    results["scan"]["verdict"] = "UNIFORM KILL at u=%d" % found
    P("[verify] found u=%d re-check: %s" % (found, json.dumps(results["scan"]["verify"])))

with open("ufilter_t101_results.json", "w") as f:
    json.dump(results, f, indent=1, default=str)
with open("ufilter_t101_run.log", "w") as f:
    f.write("\n".join(log) + "\n")
P("[done] EXIT 0")