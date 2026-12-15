## Turn 263 (2026-12-12Z) - SIBLING LEAF: q-SPLIT SIZE RIGIDITY IS NOW A KERNEL THEOREM - the open core carries m >= P 44 (q=7) / m >= P 49 (q>=8), and the q = 7 world is congruence- and 2-adically pinned

prod_ge_P generalized to k <= 49 (the max-peeling body already only needed j < 49), with the exact literals norm_num-verified under maxRecDepth 200000 and sympy-cross-checked: P 44 = 54859451693173679591186033714519690932705577422321641647154328406575197804358395697 (83 digits, ~ 5.5e82, product of the 44 smallest primes >= 7, 7..211) and P 49 = 35413714942668410657414951661187456707543373720393231011910729795009808824387486376775168065351 (95 digits, ~ 3.5e94, 7..239). prod_ge_P44_of_card_ge / prod_ge_P49_of_card_ge mirror the P40 subset argument.

NEW KERNEL THEOREMS (all pure composition of the t258-t262 artifacts, no new analysis):
- core_q7_mP44: q = 7 => omega(m) >= 44 (core_q7_card44) => m >= P 44. The q = 7 cofactor is at least 5.5e82, not merely 3.4e73.
- core_q8_mP49: q >= 8 => omega(m) >= 49 (core_q8_card49) => m >= P 49 >= 3.5e94. The maximal sharpening of the greedy-product method.
- q7_congruences: in the q = 7 world, 7*d = 3*phi(m)+1 and 6*d = m+1 with d >= 3 force (pure omega arithmetic, no ZMod) d = 1 [MOD 3] hence d >= 4; m = 6d - 1 = 5 [MOD 18]; and the combined equation 18*phi(m) = 7*m + 1.
- q7_two_adic_gate: phi(m) = prod (p-1) with every factor even (m odd) gives 2^omega(m) | phi(m), so omega(m) >= 44 and 18*phi(m) = 7*m+1 force 2^45 | 7*m + 1. The q = 7 cofactor lives in a SINGLE residue class mod 2^45 = 3.5e13.

The open core now carries, as kernel theorems: omega(m) >= 44 (sharp per case), m >= P 40 with the per-case sharpenings P 44 / P 49, a prime factor >= 200 (m-gate), m = 95 mod 96 world gates on n, and in the q = 7 world the full package m = 5 mod 18, d = 1 mod 3, 18*phi(m) = 7*m+1, 2^45 | 7*m+1. Every greedy-product, congruence and 2-adic constraint this method can extract is now formalized. The single remaining sorry is the isolated d >= 3 core in sibling_kill_n.

Leaf 2776 lines. lake env lean RC=0, 0 errors (2nd compile; r1 had 2 parse errors: /-- -/ docstrings cannot precede `set_option ... in lemma` - they must hug the declaration keyword; fixed with -- line comments). 26 warnings = baseline exactly, zero new classes; sole sorry = the open core (tactic line 2754). hq7case / hq8case wired into the d>=3 branch; STATUS bumped t262 -> t263; descent_id docstring + def P comment updated.
