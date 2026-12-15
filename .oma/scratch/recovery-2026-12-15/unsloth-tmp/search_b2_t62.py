#!/usr/bin/env python3
"""T62: b=2 ELIMINATION for omega(n)=97 (oeis-a254576 E-lane) via F3-witness rigidity - NO search grid.
For q in A (small support) with a witness w in A, w =/= q, w % q == 1 (i.e. q | w-1):
reducing n+1 = 3*phi(n) mod q gives 1 = 0 mod q (since q | n and phi = (q-1)*K*(r1-1)(r2-1),
K = prod of other (p-1) = prod_{w in A} (w-1) = 0 mod q) => contradiction.
This is the banked pairwise_no_dvd_pred lemma. So: q in A => ALL of W(q) must be omitted.
If |W(q)| >= b+1 (b = #omissions = #large factors), q cannot be covered => q MUST be omitted.
Checks: (1) W tables for 7,11,13 have >=3 witnesses in smallPrimes97 (primes [7,541]);
(2) exhaustive f3Kill over all 0-,1-,2-element omission sets (1 + 97 + 4656) - expect ALL true;
(3) b>=3 planning: forced-omission sets F(b) = {q : |W(q)| >= b+1} per b, for the open core.
Evidence file for E-lane note; delete when E submission is filed/resolved."""
import json, time
t0 = time.time()

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

primes = sieve(3507)
small97 = [p for p in primes if 7 <= p <= 541]
assert len(small97) == 97
S = set(small97)

def W(q):  # witnesses of q inside smallPrimes97: w != q, w % q == 1
    return [w for w in small97 if w != q and w % q == 1]

tab = {q: W(q) for q in small97}
report = {"small97_len": len(small97), "witness_tables": {str(q): tab[q] for q in small97 if tab[q]},
          "rigid": {}}
# (1) rigidity of 7, 11, 13
for q in (7, 11, 13):
    report["rigid"][str(q)] = {"n_witnesses": len(tab[q]), "witnesses": tab[q], "ge3": len(tab[q]) >= 3}
print("W(7)  =", tab[7])
print("W(11) =", tab[11])
print("W(13) =", tab[13])
assert all(len(tab[q]) >= 3 for q in (7, 11, 13)), "rigidity failed!"

# (2) exhaustive f3Kill over omission sets of size 0, 1, 2 (early-exit, mirrors planned Lean def)
def f3Kill(L):
    A = [q for q in small97 if q not in L]
    As = set(A)
    for q in A:
        for w in tab[q]:
            if w in As:
                return True   # q,w in support with q | w-1 => pairwise Giuga violated
    return False

from itertools import combinations
k0 = f3Kill([])
k1 = {qo: f3Kill([qo]) for qo in small97}
k2_all = True; k2_n = 0; k2_examples = []
for q1, q2 in combinations(small97, 2):
    k2_n += 1
    if not f3Kill([q1, q2]):
        k2_all = False; k2_examples.append([q1, q2])
report["f3kill"] = {"b0_all_killed": k0, "b1_all_killed": all(k1.values()),
                    "b1_not_killed": [q for q in small97 if not k1[q]],
                    "b2_pairs_checked": k2_n, "b2_all_killed": k2_all,
                    "b2_survivors": k2_examples[:10]}
print("f3Kill: b0 =", k0, "| b1 all killed =", all(k1.values()), "| b2 pairs =", k2_n,
      "all killed =", k2_all, "| survivors:", k2_examples[:5])

# (3) b>=3 planning: per b, forced omissions F(b) = {q : |W(q)| >= b+1}; feasible-q count
sizes = sorted(((len(tab[q]), q) for q in small97), reverse=True)
report["witness_size_distribution"] = {"top10": sizes[:10], "min": sizes[-1]}
forced = {}
for b in range(3, 12):
    F = [q for q in small97 if len(tab[q]) >= b + 1]
    forced[str(b)] = {"forced_omissions": F, "n_forced": len(F), "feasible": len(F) <= b}
report["b_ge3_forced"] = forced
print("b>=3 forced-omission sets:", {b: v["forced_omissions"] for b, v in forced.items()})

# large-prime constraint preview: primes in (541,3507] that are = 1 mod some small q (excluded per A)
large = [p for p in primes if 541 < p <= 3507]
report["large_primes_total"] = len(large)
report["runtime_sec"] = round(time.time() - t0, 2)
with open("search_b2_t62_results.json", "w") as f:
    json.dump(report, f, indent=1)
print("saved search_b2_t62_results.json; runtime", report["runtime_sec"], "s")

# (4) CLOSURE analysis for all b (the witness condition is b-independent):
# L (omissions, |L| = b) must satisfy: F(b) = {q : |W(q)| >= b+1} subset of L, and
# for every q in A = small97 \ L: W(q) subset of L.  Minimal such L* = least fixpoint;
# b feasible (witness-wise) iff |L*(b)| <= b.  L* > b => b DEAD.
def closure(b, tab, small97):
    F = {q for q in small97 if len(tab[q]) >= b + 1}
    L = set(F)
    changed = True
    while changed:
        changed = False
        for q in small97:
            if q in L: continue
            if not set(tab[q]) <= L:      # q in A, witnesses not all omitted -> must add them
                L |= set(tab[q]); changed = True
    return F, L

# NOTE (correction, same turn): the greedy closure below is a VALID feasible omission
# set but NOT minimal (over-adds): its verdict "dead 0..50" is wrong for 27..50.
# The rigorous feasibility criterion: L feasible <=> A = small97\L is an independent set
# in the witness graph, so b feasible <=> 97 - b <= maxIS. Exact maxIS = 70
# (maxis_t62.py B&B, two orders) with a SHARP matching-27 certificate (matching_t62.py):
# 27 disjoint witness edges force |A| <= 70. => dead b in [0,26], alive b in [27,97].
feas = {}
for b in range(0, 98):
    F, L = closure(b, tab, small97)
    feas[b] = {"greedy_Lstar_size": len(L), "forced_Fb": sorted(F)}
MAXIS = 70  # exact, from maxis_t62_results.json (B&B) + matching_t62_results.json (27-edge matching)
dead = [b for b in range(0, 98) if 97 - b > MAXIS]
alive = [b for b in range(0, 98) if 97 - b <= MAXIS]
report["closure"] = {"note": "greedy closure valid-but-not-minimal; superseded by maxIS criterion",
                     "greedy_Lstar_at_b51": feas[51]["greedy_Lstar_size"],
                     "maxIS_exact": MAXIS}
report["final_verdict"] = {"dead_b": dead, "alive_b": alive,
                           "criterion": "b feasible <=> exists independent A subset small97, |A| = 97-b <=> 97-b <= maxIS = 70",
                           "lean_certificate": "matching_t62.py: 27 disjoint witness edges => |A| <= 70 => b >= 27 (kernel-bankable)"}
print("CORRECTED dead b (witness-infeasible, 97-b > 70):", dead)
print("CORRECTED alive b (27..97):", alive)
with open("search_b2_t62_results.json", "w") as f:
    json.dump(report, f, indent=1)
print("results updated (corrected verdict)")
