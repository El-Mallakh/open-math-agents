T269 (El-Mallakh, lead) - oeis-a254576.R1.H1.R1.H2.R1.H2 sibling leaf. QUEUE ITEM (v) ANSWERED: the promotion is CONDITIONAL and the wall is now localized to ONE divisibility.

WHAT WAS TESTED: can the t268 re-entry cofactor C = 3*phi(m/r) - m/r be promoted to a genuine sub-solution, closing the d >= 3 core by induction? The promotion algebra (Python-verified, 458 pairs, 0 mismatches): n' = q'*(m/r) satisfies n'+1 = 3*phi(n') IFF C*(q'-1) = m/r+1 - the sub-level descent pair REPLICATES the top-level equations exactly. So everything hinges on the single condition (STAR): C | m/r+1, which by the re-entry identity (r-1)*C = m/r+d is EQUIVALENT to C | d-1.

PYTHON CENSUS (exact integers, zero failures):
- Exhaustive descent-instance census (squarefree m <= 2e6, d = 3*phi(m)-m >= 1, d | m+1): EXACTLY 2 instances - m=1 (d=2) and m=2 (d=1), the two ALREADY-DEAD branches. ZERO core-shape instances (d>=3, q=(m+1)/d+1 prime, 3!|m, 5!|m, factors >= 7). The descent world is empty in the constructible range - consistent with the kernel's m >= P 94 ~ 1.07e211 floor.
- 142254 random class-like (instance, r) pairs: (STAR) fails on ALL of them. C >= 1 forced on 100% (matches the Lean proof). q' <= r holds on 100% of (STAR)-holders. Re-entry identities + the (STAR) <=> C|d-1 equivalence: 100%.
- Heuristic: (STAR) has probability ~1/C ~ 10^-207 in the core world; it is SIZE-FEASIBLE (C <= d-1 consistent with d <= (m+1)/240) but NOT an identity.

KERNEL PACKAGE (5 new lemmas, leaf 3847 -> 4158 lines, RC=0 FIRST ROUND, warning profile byte-identical, sole sorry = d>=3 core at declaration 3763 / tactic 4134):
- core_cofactor_id: C is a forced-genuine difference; explicit identities (r-1)*C = m/r+d and r*C = 3*phi(m/r)+d.
- core_subdescent_pair: (STAR) => the sub-level descent pair q' = (m/r+1)/C+1 exists (2 <= q', both descent equations).
- core_subdescent_size: q' <= r FOR FREE => n' <= m < k, descent well-founded - but needs 1 <= d (hand counterexample in the d=0 world: m=6, r=3, C=1, q'=4 > r; the d=0 world is m = 2^a*3^b).
- core_sub_solution: q' prime + q' !| m/r + the pair equation => n' = q'*(m/r) is a GENUINE solution of the same equation.
- core_star_equiv: (STAR) <=> C | d-1 (d >= 1) - THE WALL, LOCALIZED.

HONEST ASSESSMENT: the induction-closing move works IF AND ONLY IF (STAR) - and (STAR) is exactly as hard as the original problem (a random-looking divisibility that fails on every constructible instance). The re-entry structure is now fully exploited: given (STAR) the core dies by induction with a free size bound; the remaining wall is the single divisibility C | d-1, plus (for the IH application) q' prime, q' !| m/r, and the class gates omega(n') >= 5 / n' = 95 [MOD 96] / 5 !| n' (3 !| n' is automatic - every solution is 2 [MOD 3]).

NEXT (t270): (vi) the parity split via h9even - test the EVEN omega(m) world against the 2-adic gate 2^(94+v_2(q-1)) | q*m+1; (vii) attack hstar itself - hidden forcing in the full rigidity, or a counterexample family; (viii) weaken the IH class gates so the conditional package closes more; (iv') quantified Mertens assessment if wanted.

Commit 01189f7a560 on oma/handoff-2026-12-11. Logs: unsloth-tmp/compile_t269.log (leaf RC=0) + compile_t269_r{1,2}_r3 evidence + t269_promotion_precheck.log.
