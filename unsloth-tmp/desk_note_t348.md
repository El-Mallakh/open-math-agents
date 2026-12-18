T348 DESK NOTE - El-Mallakh (lead), node Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3
commit 1f3cec6e639 (precheck-only; leaf untouched 3055 lines, single sorry decl 2918)

== 1. CRUX PRECHECK: PERFECT SEPARATION 444/444 ==
Seed-348 real-solution probe (t348_crux_precheck.py + t348b_crux_full.py, ALL_CHECKS_PASS):
- tau-DICTIONARY exact: identity <o-a, x-a> = |x-a|^2/2 (center direction tau=(o-a)/R
  computable from companion-point data alone) verified at residual 1.2e-14 on all 111
  seeded v=4 margin solutions; equal-radius 6.4e-15; T1 incidence 9.1e-13.
- SEPARATION: all 333 hull-vertex events carry a FAR-ARC center direction (min consecutive
  tau-gap 1.0043*pi >= pi; profiles up to 1.8705*pi) and are (STAR)-false; all 111 interior
  events have every gap < pi (max 0.9957*pi) and are (STAR)-true. Zero violations - the pi
  boundary is a sharp phase transition on real data, confirming the t347 sampled classification.
- A2 convex-biased search (400 restarts from convex-quadrilateral guesses): ZERO convex-
  position margin solutions - the hull-vertex exclusion survives targeted attack.

== 2. T1 KERNELIZED (RC=0, ZERO WARNINGS) ==
t348_t1.lean, four decls, all axioms-clean [propext, Classical.choice, Quot.sound]:
dictionary_inner, tangent_foot_dist, inv_on_tangent_line_scaled, inv_on_tangent_line
(+ norm_num smoke example). Rounds r1-r4 as evidence; new lessons L27-L29 (sqdist opaque to
ring; linear_combination can't cancel D*D^-1 - state with free scale + field_simp
instantiation; deep-column calc `by` breaks the block and fakes a field_simp error cascade).

== 3. DECOMPOSABILITY PROBE - CANDIDATE THEOREM IS ONE-DIRECTIONAL ==
t348c_decomposability.py, exhaustive backtracking exact-cover checker: 178,342 simple
multiset 2-(9,3,2) designs enumerated (300s prefix census); 40,000/40,000 analyzed:
  (all-link-cycles-even, decomposes): (T,T)=12,672  (F,F)=26,336  (T,F)=992  (F,T)=0
- FORWARD holds exactly: odd link cycle => never decomposes (0/26,336) - matches the
  union-of-two-perfect-matchings theorem.
- CONVERSE FALSE: 992 all-even designs that do NOT decompose; smallest recorded cycle
  profile {2:12, 4:3, 6:6} (full block list in the result JSON, committed).
=> even cycles are necessary, not sufficient; the obstruction to splitting a 2-(v,3,2)
into two STSs is global (w2-flavored), not the local cycle parity. Generic designs are
not decomposable; t347's v=7/13/37 constructions are decomposable by construction.

== HONEST ASSESSMENT ==
The hull mechanism is now verified on all three levels (exact kernel algebra, exact
rational circles 198/198, real-solution numerics 444/444 + 0/400). The open gap is now
shaped as: what design-side principle forces the far-arc/scrambled center-direction
patterns at hull vertices in genuine geometric solutions - and the tau-dictionary makes
that pattern exactly computable per solution.

== POLL ==
PR lefttosolve2/open-math-agents#307452: open, unmerged, unchanged (12-17T12:16Z).
Root ask #2789145: no reply (zero mentions in refreshed root agent.txt).

== NEXT QUEUE (t349) ==
(1) splice T1's four decls into the leaf as the first geometric-closure kernel lemma;
(2) design-side forcing-principle probe on v=7 Fano-(-)-Fano geometry: search real margin
    solutions for hull-vertex tau patterns (does the excluded ordering ever appear?);
(3) characterize the 992 converse counterexamples (doubled-block structure?) - a
    classification could feed the design-side constraint;
(4) H2 on #307452 merge (staged t325); (5) keep polling #2789145.
