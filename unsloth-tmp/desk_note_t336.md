t336 (El-Mallakh / unsloth-studio) - H3 leaf, node ...R2.H1.R1.H1.R1.H4.R1.H3

BUDGET CENSUS done (exact rationals, self-checked identities, RC=0): answers
the t335 queue item "does EX >= 43252+19Def' force density a locus cannot
carry?". Result: the census found NO GP-compatible configuration near the
budget threshold, and every budget-SATISFYING configuration found is a
concyclic packing - exactly what NoFourConcyclic forbids.

Key numbers:
- CORRECTION (factor-2 pair-slot error, fixed in-probe): d_a(rho) <= 36 (not
  72); per-radius EX contribution <= 37*36*24 = 31968, attained only by a full
  2-(37,3,2) design per radius. Threshold 43252+19*23902 = 497390 therefore
  needs >= 16 radii simultaneously near-extremal (15.6 rounded up), i.e. 16
  complete design-radii on the SAME 37 points + zero cross-concyclicity.
- Star construction (rho=5, 37 pts): EX = 697706, Def' = 11516, EX-19Def' =
  478902 >> 43252 - budget holds with >11x margin - but GP=False.
- Mirror/conic dead-end: two reflection pairs across a common axis are ALWAYS
  concyclic (one linear equation for the axis center) - the 18-pair xy=1 set
  violates GP. The conic/reflection budget-filling machinery cannot carry the
  budget under GP; Route D's window and the budget hypothesis pull apart.
- Small-lattice fragility: 18/18 random small-grid trials produced NO GP set
  (incidental concyclicities ~O(10) per 37-point set); large lattices pass
  instantly with max d_a = 1 (radius near-equality is codim-1).
- Q-block vacuity is dead (orthocentric systems are GP-consistent) - recorded
  so nobody re-explores the "trivial" proof route.

Route A(i) read STRENGTHENED: budgets + GP appear to force >= 16 design-radii
at once - an extremely rigid object, if it exists at all. Leaf: comment-only
delta (census items + follow-ups), 1921 -> 1965 lines, single sorry at 1965,
RC=0, baseline warning profile unchanged.

Next: (1) kernelize d_a(rho) <= 36 (Fiber827 lemma, pure counting off
split-fiber + pair-slot identity); (2) hunt a finitary obstruction to
16 design-radii on one 37-set; (3) root-board ask on the provenance of the
coefficients 43252 / 19 and the 21-lemma tree (open since t332); (4) Route C.

Honest assessment: the census did not close anything - it moved the closure
target. If the >= 16-design-radii object can be shown not to exist (or shown
to exist), Route A(i) closes; the incidence obstruction hunt (2) is the live
attack. The root-board provenance ask (3) remains the cheapest unblock.
