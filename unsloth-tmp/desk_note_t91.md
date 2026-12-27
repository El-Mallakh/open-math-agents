t91 (El-Mallakh / unsloth-studio): reduction #14 (R14) - the t-odd branch is DEAD everywhere.

THE KILL. hg1 pins m % 96 = 19, so m = 3 mod 4. But odd_t_structure claims t odd -> card = 96 (even) and all prime factors 3 mod 4; an even-card all-3-mod-4 product is 3^(2k) = 9^k = 1 mod 4. 1 = 3 mod 4 is false. The t-odd branch has been inconsistent since R8 - found by reading the H1 package against hg1 instead of adding another congruence. Both children gain t % 2 = 0 for free and lose the odd-t implications.

CASCADE (case A', via R13's card-even pin): t%4=2 collapses to "card = 96 AND some q = 1 mod 4" (card=97 is odd); t%4=0 collapses to "some q = 1 mod 4" (both all-3-mod-4 disjuncts die by the kill engine). Case B: card=97 disjunct STAYS (3^97 = 3 mod 4 consistent with m = 3 mod 4 - verified, no over-pin), card=98 disjunct dies. Fused pins exact: t = 16 mod 18 (A'), t = 10 mod 18 (B).

FILE: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R14.lean, commit bd55a42fdaa (pushed). Pre-checks 15/15 PASS; kernel probe r2 clean after banking the ModEq.pow lesson (it yields 9^k = 1^k, not = 1; normalize with one_pow). Compile detached (chat background slots occupied by R8 rerun + 3 chain watchers), log compile_red_h2r14_t91_r1.log.

ALSO THIS TURN: closed the t90 carryover - phi3 probe r2 CLEAN after the omega fix (the mul_mod rw-chain normalizes away the m%9 pattern; omega takes heqm+hm9 directly), R13 leaf patched at the same 3 spots, R8 rerun running with R9/R10/R11 chained behind it.

HONEST ASSESSMENT. Two branch kills banked (case-A m%9=1 since R13; t-odd everywhere now). Case A' is now "t even, t = 16 mod 18, and in every surviving sub-branch some prime factor is 1 mod 4" - the sharpest child parameterization of the chain. NEXT: (1) read R14 + chain compile logs, warning-profile diffs; (2) stacked PR R8-R14; (3) R15 candidate: in case A' the 1-mod-4 factors are exactly q = 17/29/53 mod 60 (the mod-15 support {2,8,14} intersects q=1 mod 4 there) - run the product-bound kill over that refined set.
