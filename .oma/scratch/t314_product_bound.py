# t314_product_bound.py - exact-rational decomposition of the product-bound
# gap (queue item 2) + r=547 exclusion facts (queue item 5).
# All literals EXTRACTED programmatically from H2core_window_t304.lean (never
# hand-transcribed - skill lesson). Every identity re-verified as exact Fractions.
import re, json
from fractions import Fraction as F

ROOT = r"C:\Users\George\Documents\Unsloth Studio\Projects\Math-problems-863f7f93\open-math-agents"
src = open(ROOT + r"\.oma\scratch\H2core_window_t304.lean", encoding="utf-8").read()

def lit(name):
    m = re.search(r"def %s : . := (\d+)" % name, src)
    assert m, "literal missing: " + name
    return int(m.group(1))

def listlit(name):
    m = re.search(r"def %s : List . := \[([\d,\s]*)\]" % name, src)
    assert m, "list missing: " + name
    return [int(x) for x in m.group(1).replace(" ", "").split(",") if x]

def isprime(n):
    if n < 2: return False
    d = 2
    while d * d <= n:
        if n % d == 0: return False
        d += 1
    return True

numW, denW = lit("numW"), lit("denW")
P0n, P0d = lit("P0n"), lit("P0d")
Pun, Pud = lit("Pun"), lit("Pud")
BsNum, BsDen = lit("BsNum"), lit("BsDen")
assert (BsNum, BsDen) == (1000001, 3000000)
Wlist, E13list = listlit("Wlist"), listlit("E13list")

# ---- (1) W / E13 specs recomputed from scratch ------------------------------
primes_7_541 = [p for p in range(7, 542) if isprime(p)]
E13_recomputed = [p for p in primes_7_541 if p % 13 == 1]
W_recomputed = [p for p in primes_7_541 if p % 13 != 1]
assert E13list == E13_recomputed == [53, 79, 131, 157, 313, 443, 521], "E13 spec"
assert Wlist == W_recomputed and len(Wlist) == 90, "W spec (90 primes)"
assert all(p % 13 != 1 for p in Wlist), "W is hmut-admissible"

# ---- (2) banked exact-rational identities re-verified -----------------------
assert F(numW, denW) == F(P0n, P0d), "P0 identity numW/denW == P0n/P0d"
Bs = F(BsNum, BsDen)
Pu = F(Pun, Pud)
assert Pu == Bs / F(P0n, P0d), "Pu_val identity: Pu == Bs/P0 (exact)"
assert abs(float(F(P0n, P0d)) - 0.35100447449432953) < 1e-15, "P0 float"
assert abs(float(Pu) - 0.9496564599265577) < 1e-15, "Pu float"

# ---- (3) numerator condition: (n+1)/(3n) <= Bs  <=>  n >= 10^6 (EXACT) ------
def bs_ok(n):  # (n+1)/(3n) <= Bs as exact cross-mult integers
    return (n + 1) * BsDen <= BsNum * (3 * n)
assert bs_ok(10**6) and (10**6 + 1) * BsDen == BsNum * 3 * 10**6, "n = 10^6: equality"
assert not bs_ok(10**6 - 1), "n = 999999 fails"
assert bs_ok(10**6 + 1), "n = 10^6+1 passes"

# ---- (4) MAIN branch (D >= 5, r >= 557): n >= 10^6 AUTOMATIC ----------------
# kernel chain: wall_D_split -> wall_D_ge_5_m_lower (m+1 >= 5(r-1)) ->
# wall_main_m_ge_2779 (r >= 557) -> wall_main_n_ge_million (n = r*m).
m_min = 5 * 556 - 1
assert m_min == 2779
n_min_main = 557 * m_min
assert n_min_main == 1547903 and n_min_main >= 10**6
margin_main = n_min_main - 10**6
# monotonicity of the worst-case branch n(r) = r*(5(r-1)-1), r >= 557:
for r in range(557, 10000):
    f1, f2 = r * (5 * (r - 1) - 1), (r + 1) * (5 * r - 1)
    assert f2 > f1, ("n(r) monotone", r)
# per-D check at r=557: m = D*556-1 >= D*10^6 FAILS for D=5 (2779 < 5e6) -
# the m >= D*10^6 route is NOT the one used; n = r*m >= 10^6 is what matters.
assert 5 * 556 - 1 < 5 * 10**6

# ---- (5) TWIN branch (D = 1, r = m+2): n >= 10^6 AUTOMATIC ------------------
primorial8 = 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23
assert primorial8 == 111546435
m_twin = primorial8
r_twin = m_twin + 2
n_min_twin = r_twin * m_twin
assert n_min_twin >= 10**6 and m_twin >= 10**6  # D=1 needs m >= 1*10^6 too
assert n_min_twin > 10**16

# ---- (6) m-world obstruction: (13/12)*phi(m)/m can NEVER reach Bs -----------
# (13/12)*phi(m)/m >= (13/12)*(1/3) = 13/36 (wall: 3phi >= m) and 13/36 > Bs:
assert F(13, 36) > Bs, "m-world (13/12)-route structurally blocked"
assert 13 * BsDen > 36 * BsNum  # exact cross-mult: 39000000 > 36000036
# => the t312 "structural gap 0.001841" was an m-world normalization artifact;
# the n-world mass_upper route (t304 kernel) has numerator (n+1)/(3n) <= Bs
# for ALL n >= 10^6 - no cap needed at all.

# ---- (7) r=547 exclusion facts (queue item 5) -------------------------------
assert isprime(547) and 547 % 13 == 1          # hmut: r % 13 != 1 kills r=547
assert [p for p in range(542, 557) if isprime(p)] == [547]  # only prime in gap
assert all(not isprime(x) for x in range(542, 557) if x != 547)  # bridge cases
# hmut exclusion is the t310 "547 = 42*13+1 excluded by L1" note, kernelized.

# ---- (8) coverage condition A subset-of W decomposition ---------------------
# mass_upper needs A (n's small primes, < 1024) subset-of W = [7,541] primes
# minus E13. Sub-claims:
#  (a) 2,3 not | n: m odd (D odd * (r-1 even) => m = even-1) + 3 not| m
#      (wall_m_not_dvd_3) + r >= 557 => r != 2,3.  [kernel-provable]
#  (b) E13 not | n: EXACTLY hmut (q % 13 != 1) - kernel-shaped already.
#  (c) no prime factor of m in [542,1023]: OPEN (residue-profile attack).
#  (d) r in [557,1023] sub-case: r would sit below the 1024 largeP threshold
#      and outside W - count:
primes_557_1023 = [p for p in range(557, 1024) if isprime(p)]
primes_542_1023 = [p for p in range(542, 1024) if isprime(p)]
#  (e) 5 | n: breaks A subset-of W (W starts at 7) - L5 mod-5 rigidity (t146
#      sibling lane) is the attack; wall-lane kernelization queued.
# (no guessed counts - computed and reported; sanity: pi(1023) - pi(556))
assert len(primes_557_1023) == 71, "primes in [557,1023] = pi(1023)-pi(556) = 172-101"
assert len(primes_542_1023) == 72  # pi(1023) - pi(541) = 172 - 100
assert [p for p in primes_542_1023 if p not in primes_557_1023] == [547]
out = {
  "tag": "t314_product_bound",
  "Pu_identity": "Pu == (1000001/3000000)/P0 EXACT (re-verified)",
  "P0_identity": "numW/denW == P0n/P0d EXACT (re-verified)",
  "W_size": len(Wlist), "E13": E13_recomputed,
  "numerator_condition": "(n+1)/(3n) <= Bs <=> n >= 10^6 EXACT (equality at 10^6)",
  "main_branch": {"r_min": 557, "m_min": m_min, "n_min": n_min_main,
                   "margin_over_1e6": margin_main, "monotone_r_557_10000": True},
  "twin_branch": {"m_min": m_twin, "n_min": n_min_twin, "automatic": True},
  "m_world_obstruction": "13/36 > Bs exact - m-world (13/12)-route can never reach Pu; n-world mass_upper bypasses",
  "r547": {"prime": True, "mod13": 547 % 13, "only_prime_in_541_557": True,
            "bridge_composites_verified": True},
  "coverage_A_subset_W": {
     "two_three_not_dvd_n": "kernel-provable (m odd, 3 not| m, r >= 557)",
     "E13_exclusion": "= hmut (kernel-shaped)",
     "primes_557_1023": len(primes_557_1023),
     "primes_542_1023": len(primes_542_1023),
     "m_factor_542_1023": "OPEN - residue profile",
     "five_dvd_n": "OPEN - L5-type mod-5 rigidity (t146 sibling)"},
  "conclusion": "product-bound gap DECOMPOSES: numerator AUTOMATIC in all branches (exact margins); sole remaining condition = coverage profile A subset-of W"
}
out["coverage_A_subset_W"]["primes_557_1023"] = len(primes_557_1023)
json.dump(out, open(ROOT + r"\.oma\scratch\t314_product_bound.json", "w"), indent=1)
print("t314_product_bound OK:")
print("  Pu == Bs/P0 exact; P0 identity exact; W=90, E13 =", E13_recomputed)
print("  MAIN n_min =", n_min_main, "margin", margin_main, "| TWIN n_min =", n_min_twin)
print("  13/36 > Bs exact (m-world obstruction); r=547: prime, %13=1, only prime in gap")
print("  primes in [557,1023]:", len(primes_557_1023), "| [542,1023]:", len(primes_542_1023))
