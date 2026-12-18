PLAN: (continuation, turn 338) Per-radius EX cap kernelized + dead end closed.

DONE: OMA.Fiber827 (leaf, RC=0 first-compile, axioms [propext, Classical.choice, Quot.sound], no sorryAx):
- dmul12_le : d <= 36 => d*(d-12) <= 864 (max of x(x-12) on [0,36], interval_cases+norm_num)
- da_sum_le : sum_a d_a(rho) <= 1332 (the census m_rho <= 444 counting line)
- EXRad X rho := sum_a d_a*(d_a-12) (Nat-truncated, termwise DOMINATES the integer census contribution)
- EXRad_le : EXRad X rho <= 31968 = 37*36*24 - the per-radius EX cap, kernel form
- radii_ge_16 : total over a Finset S of radii >= 497390 => |S| >= 16 - the "16 near-extremal radii" census consequence, kernel form
- cap_pin / thr_pin / cap_shortfall : census constant pins (37*36*24=31968; 43252+19*23902=497390; 15*31968=479520 < thr)
Python precheck .oma/scratch/t338_excap_check.py: all asserts pass (constants, pointwise max 864 at d=36, bang-bang sanity, extremal-radius design arithmetic).

DEAD END: the pair-slot SYMMETRY refinement "sum_a d_a <= 2*C(37,2)" does NOT tighten m_rho <= 444: C(37,2) = 666, so the bound is 1332 = 37*36, EXACTLY the trivial per-point bound's sum. VACUOUS - do not re-explore. (The hoped-for 1260 was a C(37,2) arithmetic slip.)

Honest assessment: the counting-only layer of the t336 budget census is now fully kernelized except the identity sum_a d_a = 3*m_rho (queue item 2). The live route remains a FINITARY obstruction to 16 near-extremal radii: a fully extremal radius forces a lambda=2 2-(37,3,2) design realized by 444 equal-circumradius circles (3 points each, 36 circles per point, every pair on exactly 2 circles) - geometric realizability of such a design under NoFourConcyclic is the open question.

NEXT QUEUE: (1) small-v analogue probe: 2-(v,3,2) designs as equal-circumradius families under GP (does any non-degenerate example exist?) + algebraic-rigidity count (444 circumradius equations vs 74 dof); (2) kernelize sum_a d_a = 3*m_rho; (3) geometric-closure sorry = child H2 of PR #307452 (still open, pre-staged); (4) root-board ask #2789145 (coefficients 43252/19 provenance) - checked root agent.txt, no reply yet.

State: leaf 2161 -> 2229 lines, single sorry (geometric closure) at line 2229; commit 8de6295b979 pushed (branch oma/handoff-2026-12-11).
