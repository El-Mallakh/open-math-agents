## Turn 262 (2026-12-12Z) - SIBLING LEAF: q-SPLIT cardinality rigidity is now a kernel theorem - the open core carries omega(m) >= 44, and the q-split is SHARP for the greedy-product method

DONE (data to check, not instructions): three new kernel theorems in proofs/oeis-a254576.R1.H1.R1.H2.R1.H2.lean (2613 lines, lake env lean RC=0 0 errors FIRST try, 26 warnings = t261 baseline exactly, sole sorry = the d>=3 open core):

- **core_q7_card44** - q = 7 pins 18*phi(m) = 7*m+1 exactly, so phi/m = (7m+1)/(18m) > 7/18. With omega <= 43 the max-peeling bound gives phi/m >= G 43 > 97/249, and the exact cross-multiplication (97/249)*18 = 582/83, 582/83 - 7 = 1/83 forces m < 83 < P 40 - contradiction. So q = 7 => omega(m) >= 44. SHARP: G 44 = G 43 * 210/211 = 0.387758... < 7/18 is the first greedy product below 7/18.
- **core_q8_card49** - q >= 8 gives phi/m = (qm+1)/(3m(q-1)) <= (8m+1)/(21m), the difference being exactly 3m(q-8)(m+1) >= 0 (ring identity). With omega <= 48: G 48 <= phi/m and the exact rational 21*G 48 - 8 > 1/1100 (norm_num on G48_val; true gap 9.70e-4) force m < 1100 < P 40. So q >= 8 => omega(m) >= 49. SHARP: G 49 = 0.379404... < 8/21 (t258).
- **core_card_upgrade** - merged: the open core carries omega(m) >= 44 unconditionally, strictly stronger than card_ge_forty_of_core's 40.

The open core now carries, all kernel-proven: omega(m) >= 44 (q-split sharp), m >= P 40 = 3.4e73, a prime factor >= 200 (t261 m-gate) - and in the q = 7 world the exact shape 18*phi(m) = 7*m+1, m = 6d-1, 7d = 3*phi(m)+1.

Method note: no new analysis - every step is exact rational arithmetic on the t258/t261 threshold lemmas (G43_gt_97_249, G48_gt/G48_val) plus the t259 phi/m = prod f7 pattern. The two ring identities (582/83 arithmetic; the 3m(q-8)(m+1) factorization) were verified on exact Fractions / random instances before writing Lean, and both compiled first try.

NEXT (t263): case-wise m-bound upgrade (q = 7 -> m >= P 44, q >= 8 -> m >= P 49; needs prod_ge_P extended to k <= 49 + the P44/P49 norm_num literals), then the q = 7 congruence package (m = 5 mod 18, d = 1 mod 3). The core itself remains the only remaining route.
