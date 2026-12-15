#!/usr/bin/env python3
"""satlaw_t137.py - combinatorial-saturation-law analysis for the equation-core census line.
Mirrors k7shard_t94.py constants EXACTLY (validated: R_f banner + frozen cores K=6/7/8 vs banked).
New results: tau(K) exact saturation thresholds (hardest-completion gate criterion + monotonicity),
per-row deficit decomposition of the C8/C7 top bands (hockey-stick identities), B8 kill-rate profile,
fixed-coordinate k7-vs-k8 kill comparison, rigorous N_D8 bracket (tau-tightened).
EVIDENCE FILE: equation-core census line (lease 86582f51). DELETE when the child resolves
(PR filed+merged or lease released) - same rule as rsolve_t99.* / v3filter_t100.* / ufilter_t101.*."""
import json
from fractions import Fraction
from math import comb

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

# ---- constants: byte-mirror of k7shard_t94.py ----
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
def M_of(k):
    r = 1
    for p in largeU[:k]: r *= p
    return r
num845 = Fraction(1,3) + Fraction(1, 3*M_of(845))
def PminU(k):
    r = Fraction(1)
    for p in largeU[:k]: r *= Fraction(p-1,p)
    return r
P0 = PminU(845); C = num845/(m97*B); R = C/P0
pool_hi = [p for p in largeU if 7459 < p <= 14593]
assert len(pool_hi) == 765
swapp = [r for r in Fmin if r >= 5021]
assert len(swapp) == 273
n_sw = 273
print("R_f = %.16g  (banked k8 banner: 1.0000656329983173)" % float(R))
assert abs(float(R) - 1.0000656329983173) < 1e-12, "R_f mismatch"

def make_gate(K):
    bottomK = pool_hi[:K]
    Pconst = 1
    for q in bottomK: Pconst *= (q-1)
    Pconst *= R.denominator
    Qconst = 1
    for q in bottomK: Qconst *= q
    Qconst *= R.numerator
    def k_ok(*rs):
        assert len(rs) == K
        num = 1; den = 1
        for r in rs: num *= r; den *= (r-1)
        return num * Pconst <= den * Qconst
    return bottomK, k_ok, Fraction(Qconst, Pconst)

# ---- VALIDATION 1: frozen cores K=6/7/8 vs banked (prefix-monotone, t95 bank) ----
K8core = json.load(open("k7shardA8_t94_summary.json"))["frozen_core"]
assert len(K8core) == 25
BANKED = {6: K8core[:13], 7: K8core[:18], 8: K8core}
for K in (6,7,8):
    bottomK, k_ok, cap = make_gate(K)
    frozen = []
    for i in range(n_sw):
        r = swapp[i]
        rest = [x for j,x in enumerate(swapp) if j != i]
        if not k_ok(r, *rest[-(K-1):]): frozen.append(r)
    assert frozen == BANKED[K], f"K={K} frozen MISMATCH: {frozen}"
    print(f"VALIDATED: K={K} frozen core ({len(frozen)}) == banked prefix of K8 core")
print("mirror VALID (R_f + frozen cores K=6/7/8 exact)\n")

# ---- VALIDATION 2: i1 <-> r1 mapping vs banked jsonl rows ----
def load(f): return [json.loads(l) for l in open(f) if l.strip()]
A8, B8, C8 = load("k7shardA8_t94.jsonl"), load("k7shardB8_t94.jsonl"), load("k7shardC8_t94.jsonl")
for rows in (A8,B8,C8):
    for r in rows: assert swapp[r["i1"]] == r["r1"], "mapping mismatch"
print("VALIDATED: i1<->r1 mapping matches all banked A8/B8/C8 rows\n")

# ---- tau(K): saturation threshold via hardest-completion gate ----
# hardest completion for r1=swapp[i1] = [r1] + K-1 SMALLEST swapp above (gate hardest there;
# prod(1+1/(r-1)) decreasing in r => any other completion is easier; monotone in i1)
# count(i1) = C(m,K-1) for all i1 >= tau(K), m = n_sw-1-i1  (comb(m,K-1)=0 when m<K-1)
TAU = {}
for K in (7,8,9,10,11,12,13,14,15,16,17,18,19):
    bottomK, k_ok, cap = make_gate(K)
    tau = None; sat_all = True; first_true = None
    for i1 in range(n_sw):
        m = n_sw - 1 - i1
        if m < K-1: continue  # combinatorial-zero region, vacuous
        hard = [swapp[i1]] + swapp[i1+1:i1+K]
        ok = k_ok(*hard)
        if ok:
            if first_true is None: first_true = i1
        elif first_true is not None:
            sat_all = False  # non-monotone - would break tau definition
    TAU[K] = first_true
    print(f"tau({K}): first saturated i1 = {first_true} (r1 = {swapp[first_true]}), monotone-saturation-beyond = {sat_all}")
    # verify saturation empirically on C8 where applicable
    if K == 8:
        bad = [r["i1"] for r in C8 if r["i1"] >= first_true and r["count"] != comb(n_sw-1-r["i1"], 7)]
        print(f"  C8 rows i1 >= tau: count == C(m,7) for ALL {len([r for r in C8 if r['i1']>=first_true])} rows: {not bad} {bad[:5]}")
print()

# ---- deficit decomposition of C8 band (hockey-stick) ----
tot_C8 = sum(r["count"] for r in C8)
hs_C8 = comb(53, 8)  # sum_{j=0}^{52} C(j,7)
print(f"C8 band: banked total = {tot_C8:,} ; sum C(m,7) over band = C(53,8) = {hs_C8:,} ; TOTAL KILLED = {hs_C8-tot_C8:,}")
defs = [(r["i1"], r["r1"], comb(n_sw-1-r["i1"],7)-r["count"]) for r in C8 if r["count"] != comb(n_sw-1-r["i1"],7)]
print(f"gate-active rows in C8 band (deficit>0): {len(defs)}")
for i1,r1,d in defs: print(f"  i1={i1} r1={r1} killed={d:,} ({d/comb(n_sw-1-i1,7)*100:.2f}% of C(m,7))")
print(f"  max gate-active i1 in band = {max(d[0] for d in defs) if defs else None}  (tau(8)={TAU[8]})")
print()

# ---- B8 kill-rate profile (gate-active region) ----
print("B8 kill-rate profile (i1, r1, count, C(m,7), killed%, trend):")
prev=None
for r in B8:
    m = n_sw-1-r["i1"]; tot = comb(m,7); killed = tot - r["count"]
    kr = killed/tot*100
    if r["i1"] in (161,170,180,187) or r is B8[-1]:
        print(f"  i1={r['i1']} r1={r['r1']} count={r['count']:,} C(m,7)={tot:,} killed={kr:.2f}%")
print()

# ---- fixed-coordinate cross-level kill comparison (i1=160, r1=6389) ----
k7_i160 = 105_511_051  # banked t99 (k7 shard A last row)
k8_i160 = [r for r in A8 if r["i1"]==160][0]["count"]
c112_6, c112_7 = comb(112,6), comb(112,7)
print(f"i1=160 (r1=6389): k7 count={k7_i160:,} of C(112,6)={c112_6:,} -> killed {(1-k7_i160/c112_6)*100:.3f}%")
print(f"                  k8 count={k8_i160:,} of C(112,7)={c112_7:,} -> killed {(1-k8_i160/c112_7)*100:.3f}%")
print(f"                  coordinate ratio k8/k7 = {k8_i160/k7_i160:.4f}")
print()

# ---- rigorous N_D8 bracket (tau-tightened) ----
A8t = sum(r["count"] for r in A8); C8t = tot_C8; B8t = sum(r["count"] for r in B8)
banked_lower = A8t + B8t + C8t
N_D7 = 10_467_846_170; N_D6 = 1_881_721_055
rem = [i for i in range(188,220)]
tau8 = TAU[8]
upper_extra_sat = sum(comb(n_sw-1-i,7) for i in rem if i >= tau8)          # exact (saturated)
upper_extra_act = sum(comb(n_sw-1-i,7) for i in rem if i < tau8)           # upper bound (gate-active)
N_D8_upper = banked_lower + upper_extra_sat + upper_extra_act
sat_steps = [i for i in rem if i >= tau8]
print(f"N_D8 bracket: lower (banked rows, 27/59 B steps) = {banked_lower:,}")
print(f"              upper (tau-tightened)              = {N_D8_upper:,}")
print(f"              vs N_D7 = {N_D7:,}: ratio in [{banked_lower/N_D7:.3f}, {N_D8_upper/N_D7:.3f}]  (N_D7/N_D6 = {N_D7/N_D6:.3f})")
print(f"              saturated remaining steps (i1 >= tau(8)={tau8}): {sat_steps} -> counts EXACTLY known now:")
for i in sat_steps: print(f"                i1={i} r1={swapp[i]} count = C({n_sw-1-i},7) = {comb(n_sw-1-i,7):,}")
flat = 755_000_000
print(f"              naive flat-rate estimate (755M/step x {len(rem)}): ~{banked_lower + flat*len(rem):,} (ratio ~{(banked_lower+flat*len(rem))/N_D7:.2f})")
print()

# ---- boundary margin analysis: how knife-edge is the tau crossing? (K=8) ----
bottomK, k_ok, cap = make_gate(8)
tau8 = TAU[8]
print("Boundary margin at tau(8)=%d (hardest completion prod(r/(r-1)) vs cap, exact Fractions):" % tau8)
for i1 in (tau8-2, tau8-1, tau8, tau8+1):
    K = 8
    hard = [swapp[i1]] + swapp[i1+1:i1+K]
    assert len(hard) == K
    num = 1; den = 1
    for r in hard: num *= r; den *= (r-1)
    val = Fraction(num, den)
    margin = float(val/cap) - 1
    print(f"  i1={i1} r1={swapp[i1]}: val={float(val):.12f} cap={float(cap):.12f} excess={margin*100:+.6f}% -> {'PASSES (saturated)' if val <= cap else 'fails (gate-active)'}")
# same for the other tau levels for the increment law + Law 6 margins
for K in (7,9,10,11,12,13,14,15,16,17,18,19):
    bottomK, k_ok, cap = make_gate(K)
    t = TAU[K]
    hard = [swapp[t-1]] + swapp[t:t+K-1]
    num = 1; den = 1
    for r in hard: num *= r; den *= (r-1)
    val = Fraction(num, den)
    print(f"  K={K} tau={t}: hardest-at-tau-1 excess = {(float(val/cap)-1)*100:+.6f}% -> {'PASSES' if val <= cap else 'fails'}")
