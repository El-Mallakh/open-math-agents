## Turn 265 (2026-12-13Z) - SIBLING LEAF: THE SHARP CARDINALITY JUMP IS A KERNEL THEOREM - q >= 239 => omega(m) >= 94, and the greedy-product method SATURATES at 94 (G 94 is the first greedy product below 239/714)

**core_q239_card94**: the descent identity 3*phi(m)*(q-1) = q*m+1 gives phi/m = (qm+1)/(3m(q-1)) <= (239m+1)/(714m) via the exact ring identity 3*(q-1)*(239m+1) - 714*(qm+1) = 3*(q-239)*(m+1) >= 0. With omega(m) <= 93, prod_ge_G over the extended primeList100 (first 100 primes >= 7, 7..563) gives phi/m >= G 93, and G93_gt proves 239/714 + 1/(714*P 49) < G 93 (G 93 as an exact 158-digit reduced fraction, norm_num + Python Fraction cross-check, margin +6.3e-4) - contradiction with m >= P 49. So omega(m) >= 94.

**SHARPNESS - saturation**: G 94 (primes 7..509) = 0.334709... is the FIRST greedy product below 239/714 = 0.334733... (margin -2.4e-5, exact arithmetic), and the 1/(714m) correction shrinks as m grows, so NO prod_ge_G argument can reach omega >= 95. The greedy-product method is exhausted - the next gate must be Diophantine.

**P94_val + prod_ge_P94_of_card_ge**: P 94 = product of the 94 smallest primes >= 7 (7..509) = 1.0654...e211 (211 digits, norm_num-verified); omega >= 94 => m >= P 94, wired into the branch.

**core_two_adic_95 - the first rigidity input BEYOND the greedy product**: omega >= 94 makes every p-1 even, so 2^94 | phi(m); q >= 239 is odd, hence **2^95 | q*m+1**. The surviving cofactor now lives in a single residue class mod 2^95 ~ 3.2e28 - exactly the kind of constraint the saturation analysis says the core needs next.

**Infrastructure**: primeList49 -> primeList100 (7..563); the ENTIRE G-table toolkit generalized to k <= 100 (G, G_succ, prod_ge_G, prod_ge_P, list_minimal, card_take_toFinset, G_anti_le, all index bounds). Header STATUS + descent_id/sibling_kill_n docstrings updated.

Leaf 3133 lines, lake env lean RC=0 0 errors (r1: 3 errors - a stray extra trailing zero in the pasted 158-digit G93 numerator [lesson: never hand-transcribe 150-digit literals - replace programmatically from the computation], the docstring-before-set_option parse bug RECURRED at G93_gt [t263 lesson, second occurrence], and a redundant ring after field_simp), warning classes = baseline exactly (+2 instances of the existing push_neg-deprecation class), sole sorry = the d >= 3 open core (tactic line 3109). Log: .oma/scratch/compile_t265.log.

**The open core now carries**: q >= 239, omega(m) >= 94 (sharp/saturating), m >= P 94 ~ 1.07e211, a prime factor of m >= 234, 2^95 | q*m+1, q odd, the descent identities with 3 <= d, and every n-world gate.

**NEXT (t266)**: Diophantine rigidity - (a) maximality of q over m's factors (every factor <= q; a factor equal to q is excluded by squarefreeness of k = q*m; the largest factor r of m satisfies 239 <= r < q - the descent on (r, k/r) re-enters at a smaller q); (b) mod-3/9 structure of q*m+1 = 3*phi(m)*(q-1) (q mod 3 pins m mod 3); (c) iterating the 2-adic gate (v2(q*m+1) >= 95 + v2(q-1), m = -q^-1 mod 2^95, combined with d*(q-1) = m+1); (d) the honest Mertens-wall assessment for the desk stays queued.
