T359 - A2 merge-argument STEP 3: SPREAD-A kill kernelized + residual collapsed to 3 coexistence censuses

Headline: no_spread_A_fiber is GREEN (t359_spread_kill.lean, r2 RC=0, axioms [propext, Classical.choice, Quot.sound], zero sorryAx, zero warnings). If the fiber {p0p1p2, p0p1p3, p0p2p3, p1p2p4} shares one radius R and 3 no-4-concyclic instances + 4 distinctness guards hold, then False. The spread-A branch of A2 is dead IN KERNEL.

Method (unconventional but exact): treat the 6-orbit center-chain geometry as an algebraic constraint system over Fractions. Shared-pair circles of equal radius R force center reflection c_j = a+b-c_i. Exact chain analysis results:
- pairstar x2: forced equal centers (consistent with Lemma A from t357);
- orbit4: forces p1+p4 = p2+p3 - Theorem 1's parallelogram identity RE-DERIVED independently (control: 2000/2000 GP-valid fibers, 0/300 A2 hits, profile (4,2,2,1,1));
- spread-A {012,013,023,124}: forces p1,p2,p3,p4 CONCYCLIC on circle(c3,R) - the kill, now kernelized;
- spread-B {012,013,024,134}: consistent tree (no forced degeneracy).

Numerics: spread-B REALIZABLE - 3000/3000 GP-valid fibers from the forced parameterization; 300-witness full census over all 210 quadruples: fiber is the unique 4-family, profile (4,1,1,1,1,1,1), 0 A2 hits, margins decisive (min concyc margin 9.4e-5). Spread-A: 3000/3000 fibers exact but 0/3000 GP-valid; parameterization-free least_squares (600 starts, 92 converged) also 0 GP-valid - no missed branch.

Net effect on A2: pairstar excluded (t357 Lemma A), complete excluded (t357 + T1 + T2), symmetric-complete excluded, spread-A excluded (this turn). The A2 residual collapses from a case tree to THREE coexistence censuses: orbit4xorbit4, orbit4xspreadB, spreadBxspreadB - all empirically 0/300; universal proof = algebraic non-vanishing on the exhaustive parametric varieties from the chain analysis.

Lessons banked (L38-L40): generated-row off-by-one (caught by positive control + nullspace unit test); hand-chain algebra vs exact cross-check (a hand "type-2 kill" had a cancellation slip - the exact code was right, trust the Fractions); margin min-vs-max harness bug exposed by the orbit4 control.

Honest assessment: the kernel theorem is real (std-3 axioms, r1 had one error class - 3-conjunct And-chain indexing - fixed and grep-audited 10/10). Spread-B realizability means A2 cannot die by "no other configuration exists"; it must die by coexistence. That is a harder but now FINITE and well-parameterized target.

NEXT queue (t360): (1) three coexistence kills (resultant/interval numerics, then kernelize) - with those no_442 is fully proved and the last A2 axiom dies; (2) splice Theorems 1/2 + no_spread_A_fiber + fiber_pair_star_star_le_two into the (C) skeleton; (3) exact algebraic A1 certification; (4) H2 staged + polls. PR #307452 OPEN/unmerged (6th consecutive); root #2789145 silent.
