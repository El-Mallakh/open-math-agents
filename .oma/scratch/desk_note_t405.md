DONE: (t405, oeis-a014197.R1.H2.R1.H2) R13 kernel-verified: stub 10 -> 9 disjuncts.

THE KILLS (reductions/oeis-a014197.R1.H2.R1.H2.R13.lean, 935 lines, RC=0,
zero sorry, zero warnings, all 10 new top decls axiom-clean):

1. R2corner GONE via the NEW uniform family G1:
   phi(2^a*7^k*13^3*157) = phi(2^(a-1)*3*7^k*13^3*157) (a>=2, k>=2).
   The twin's 3 is the world-never-prime (not-3|x) - cofactor discipline
   holds with no gate.

2. R4' 7-SPLIT. Lesson of the turn: a twin's primes must be FULLY-VALUED
   in B or world-excluded (else they may divide the cofactor C). The
   7-introducing families are safe exactly when 7 does not divide x:
   - 7-free side: F3 (c=1) + F11 UNIFIED a>=2 (c>=2) - absorbs
     G6/F10a/F10b.
   - 7|x side (fold g = v7(x) into B): G8 (e=1), G9 = the S1-core lift
     phi(13^2) = phi(157) (closes the WHOLE e=2 world), G7 (e=3,
     a>=3, c>=2).
   - Honest residual R4'' = [7|x, 13^3|x, (not-8|x or not-9|x)] corner -
     safe-prime dead (157/24337 poison the 13-exponent; 19/37 may divide
     C; folds circular).

3. R3corner STAYS - negative result: the (v2=2, v3>=3) corner has no
   twin over {2,3,13,157,24337} (13-exponent poisoning or T=B circular);
   the 19/37 twins violate the cofactor discipline.

New stub HthirteenDeep7 = nine disjuncts (old six + R1' + R3corner +
R4''). Leaf rewired (192 -> 209 lines, RC=0, warning profile identical
to baseline); shrink13 : Deep7 -> Deep6 kernel-verified.

All six families pre-verified as exact integers (t405_families_final.py,
0 failures) and kernel-probed separately (t405_phi_probe.lean, RC=0).

NEXT (t406): the old six are terminal base residuals - the 13^4|x world
is the shallowest attack surface; one systematic deeper-absorption pass
on R1'/R3corner/R4'' (likely dead, then park); poll PRs once.
