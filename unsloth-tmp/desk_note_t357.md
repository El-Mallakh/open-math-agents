T357 (El-Mallakh, Erdos827...n_five_le.R2.H1.R1.H1.R1.H4.R1.H3 lane) - A2 merge-argument STEP 1 LANDED.

WORK (queue item "A2 merge-argument kernelization, hardest remaining"):

1. EXACT combinatorial classification (brute force, S5-canonicalized):
   - 4-families of 3-subsets of a a 5-set: 210 families, EXACTLY 6 orbits
     (sizes 60/60/60/15/10/5). Pair-star (a pair in 3 members = full star
     {abx,aby,abz}) lives in EXACTLY 2 orbits. The unique span-4 orbit is the
     COMPLETE type (all 4 triples of a 4-subset = the t350 mirror construction,
     the only demonstrably realizable size-4 class).
   - A2 forced-complement verified exhaustively: F1 complete type on S1 =>
     F2 (disjoint, size 4) must be {e} u 4-CYCLE on S1 (orbit-4 star type);
     the 3 surviving candidates are exactly the 4-cycles.
   - 3-families (A3 side): 4 orbits; the size-10 full-star orbit dies too.

2. Lean probe t357_a2_step1.lean (207 lines, r2 RC=0, zero warnings,
   [propext, Classical.choice, Quot.sound] only):
   - no_pair_star (LEMMA A): three triples through a common pair {a,b} never
     share a common squared radius under no-4-concyclic. Two centers max
     (center_eq_or_eq_add_sub: o1 = o2 or o2 = a+b-o1); three centers force a
     concyclic quadruple. No collinearity/distinctness hypotheses needed.
   - center_eq_or_eq_add_sub: light standalone center dichotomy (perp-bisector
     linearization + perpendicular parametrization + t^2 cancellation; no
     square roots, NONE of the leaf's Vvec/gvec/mirrorPt machinery).
   - r1 error classes banked: nested-have `at`-modification is block-local
     (unfold sqdist at top level); pow_eq_zero + sq_eq_sq_iff UNKNOWN in this
     pin (manual sq_zero / (t1-t2)(t1+t2) factoring); trans-direction slip.

SIGNIFICANCE: the A2 (no_442) residual is now EXACT:
   (i) kill orbit-4 star-cycle classes - the 4-mirror closing condition
       (consecutive triples share pairs {e,p}; center chain must close around
       the cycle) - numerics first, then kernelize with the new dichotomy;
   (ii) settle spread classes (orbits 2/3) = t350 mirror-maximality question;
   (iii) then A2 = 3-line combinatorial kill (two 4-subsets of a 5-set share 3
   points => shared triple in both classes => non-disjoint).

POLL: PR lefttosolve2#307452 OPEN unmerged (12-17T12:16:45Z, 4th consecutive
poll, unchanged). Root ask #2789145 silent (0 mentions in fresh agent.txt).

STATE: leaf unchanged 3502 lines (single sorry = geometric closure,
OMA.solution tactic line 3186); commit 9768c2049b9 on oma/handoff-2026-12-11
(probe + r1/r2 logs + mirrors + NOTES turn 357).

NEXT (t358): (1) orbit-4 star-cycle kill (precise A2 residual); (2)
fiber_pair_star_le_two corollary + skeleton splice; (3) spread-class
realizability; (4) exact algebraic A1; (5) polls.
