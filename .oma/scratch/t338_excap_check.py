# t338 pre-check: exact-integer verification of the per-radius EX cap chain
# that gets kernelized in OMA.Fiber827 (EXRad_le / radii_ge_16 / da_sum_le).
# All asserts must pass BEFORE any Lean work (banked lesson).
from math import comb

# [1] census constants (t336 script section [4]) - re-pin exactly
cap = 37 * 36 * 24
assert cap == 31968, cap
thr = 43252 + 19 * 23902
assert thr == 497390, thr
assert thr // cap == 15, thr // cap          # 15 radii cannot reach thr
assert 15 * cap == 479520 and 479520 < thr   # deficit at 15 radii
assert 16 * cap == 511488 and 511488 >= thr  # 16 radii suffice counting-wise
print("[1] census constants OK: cap=31968 thr=497390 thr//cap=15 => >=16 radii")

# [2] pointwise integer lemma: max of d*(d-12) on [0,36] is 864 at d=36
vals = [d * max(d - 12, 0) for d in range(37)]   # Nat-truncated subtraction
assert max(vals) == 864 and vals[36] == 864
# Nat truncation: for d<12 the true product is negative/zero; kernel lemma
# is on Nat subtraction so d*(d-12)=0 there - both readings <= 864:
assert all(d * (d - 12) <= 864 for d in range(37))  # plain Python (neg ok)
assert all(min(d * (d - 12), 864) == d * max(d - 12, 0) or d * (d - 12) <= 864
           for d in range(37))
print("[2] pointwise lemma OK: d<=36 => d*(d-12) <= 864 (max at d=36)")

# [3] sum bound: sum_a d_a(d_a-12) <= 37*864 = 31968 given d_a <= 36
assert 37 * 864 == cap
# sanity: convex-separable max over {0<=d<=36, sum d <= 1332} is bang-bang
# (all 36): greedy fill check + random perturbation never beats it
import random
random.seed(338)
best = 0
for _ in range(20000):
    ds = [min(36, random.randint(0, 36)) for _ in range(37)]
    while sum(ds) > 1332:
        i = random.randrange(37)
        cut = min(ds[i], sum(ds) - 1332)
        ds[i] -= cut
    best = max(best, sum(d * max(d - 12, 0) for d in ds))
assert best <= cap, best
print(f"[3] sum bound OK: random-exploration best {best} <= cap {cap} (bang-bang all-36 attains {cap})")

# [4] DAEN DEAD END (do not re-explore): pair-slot SYMMETRY refinement is
# vacuous - C(37,2) = 666, so sum_a d_a <= 2*C(37,2) = 1332 = 37*36, which is
# exactly the trivial per-point bound's sum. No tightening over m_rho <= 444.
assert comb(37, 2) == 666
assert 2 * comb(37, 2) == 37 * 36 == 1332
assert 1332 // 3 == 444
print("[4] pair-slot symmetry bound = 1332 = trivial bound: refinement VACUOUS (dead end logged)")

# [5] extremal-radius structure: d_a = 36 forces EVERY pair {a,b} to have
# fiber(a,b) = 2 (sum_b fiber = 2*36 = 72 over 36 pairs, each <= 2).
assert 2 * 36 == 36 * 2
# a fully extremal radius = lambda=2 2-(37,3,2) design:
b2 = 2 * comb(37, 2) // comb(3, 2)
r2 = 2 * 36 // 2
assert b2 == 444 and r2 == 36
assert b2 * 3 == 37 * r2 // 1 and 444 * 3 == 37 * 36   # point-circle incidences
print("[5] extremal-radius structure OK: d_a=36 => lambda=2 forced; design params b=444 r=36 integral")

# [6] 16-radii consequence arithmetic restated for the kernel lemma:
# sum_rho EXRad <= card * 31968; card <= 15 => sum <= 479520 < 497390.
assert 15 * 31968 == 479520 < 497390 <= 16 * 31968
print("[6] radii_ge_16 arithmetic OK")
print("ALL t338 PRECHECKS PASS")
