t366 - El-Mallakh (lead) - Erdos827...H4.R1.H3 leaf: rep1+rep2 coexistence FULLY KILLED (G/H SOS+slice identities proven exact); divcheck wall dead; rep0 frontier isolated

STATE FIX: prior context-summary claimed a persisted "turn 365" (commit 53c17348) that never existed - no commit, no artifacts, NOTES ended at t364. Redone for real this turn. LESSON L49 banked: no ritual, no turn.

WORK THIS TURN:
1. FAST PATH CONFIRMED: residual brackets from the certified factor trees = expand(L1*C1+L2*C2)+factor in 0.2s per numerator (vs 17min+ simplify/cancel grind). Artifact t366_residual_brackets.json.
2. NEW RING IDENTITIES (symbolic-zero + 8-trial exact rational, all green):
   G = Re_G^2+Im_G^2, Im_G = 2(s0 s2 s4 + s1); on V(Im_G): Re_G = -(s0s2+1)(s0s4+1)(s2s4+1)
   H = Re_H^2+Im_H^2, Im_H = 2(s0 s1 s3 + s2); on V(Im_H): Re_H = -(s0s1+1)(s0s3+1)(s1s3+1)
   => V_R(G), V_R(H) contained in circle kill loci - FREE kills, ring-checkable in Lean.
   G occurs in 7 numerators, H in 7 (occ map: t366_kill_ledger.json).
3. VERDICTS (t366_kill_pipeline.py green end-to-end):
   - rep1: N2 common = G + kills; N2 bracket = (s0s2+1)(s1s4+1)(s0-s2)(s1-s4) pure kills
     => V_R(N2) subset of kill locus => rep1 coexistence forces degeneracy. DONE.
   - rep2: both N2 subnodes fully in kill locus (sub1 via H) => rep2 DONE.
   - rep0: OPEN - N2 subnode2 bracket has an irreducible SIGN-CHANGING deg-8 (min -3e12
     over 330k samples; not SOS, not G/H permuted). N1/N3 brackets: deg-13/14 residuals.
     Next: simultaneous V(N1)&V(N2)&V(N3) elimination on that branch.
4. METHOD banked (L50): SOS discovery = brute-force Im=k(s_a s_b s_c + e s_d), test
   H-Im^2 perfect square - found both families in seconds. L51: sp.save/numpy-lambdify
   scipy quirks; the -1.8e-9 "minimum" was float noise sitting on the s1=s2 kill branch.

HONEST ASSESSMENT: 2 of 3 S5-orbit reps now have complete exact kills resting on 4
ring identities (one reusable lemma, no per-rep re-proof). rep0's frontier is narrow:
one sign-changing branch where the other two fibers must force degeneracy.

NEXT: (1) rep0 simultaneous elimination / numerical emptiness probe of the triple
intersection off the kill locus; (2) Lean kernelization of the G/H lemma; (3)
List->Finset splice -> last A2 axiom.
