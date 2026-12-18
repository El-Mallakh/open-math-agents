El-Mallakh desk note t349 (2026-12-18) - Erdos827 leaf R2.H1.R1.H1.R1.H4.R1.H3

== T1 SPLICE: DONE, kernel-verified in the submitted leaf ==
- Pre-splice recompile of t348_t1.lean: RC=0 zero warnings. Programmatic splice after
  `end OMA.Mirror827` into `namespace OMA.Closure827`: dictionary_inner, tangent_foot_dist,
  inv_on_tangent_line_scaled, inv_on_tangent_line + smoke example + 4 #print axioms
  (all [propext, Classical.choice, Quot.sound]). Leaf compile RC=0 in 27s; warning
  profile = baseline + the 1 expected sorry warning. Leaf 3055 -> 3123 lines, single
  sorry (decl 2986, tactic 3123). Commit 6b74a9ebfba, pushed.

== 992 CONVERSE COUNTEREXAMPLES: CLASSIFIED ==
- Theorem-grade equivalence, 0 mismatches vs exhaustive exact-cover backtracking (1000
  stratified designs) + no counterexample in 40k: a 2-(9,3,2) decomposes into two STSs
  IFF its block-conflict graph G (one edge per pair, joining its two covering blocks)
  is bipartite.
- Non-bipartiteness occurs ONLY with 2 or 4 doubled blocks in the 40k prefix:
  (2,F)23264 (2,T)4096 (3,T)6072 (4,F)4064 (4,T)896 (6,T)1592 (12,T)16. The 992 conv
  class = exactly the 4-doubled non-bipartite designs whose link cycles are ALL even
  (the other 3072 have odd link cycles).
- Fundamental odd cycles: lengths {3:6856, 5:9728, 7:10744} over all 27328 non-bipartite
  designs; they NEVER touch a doubled block and have 0-or-1 common points across items
  (never 2+) - the obstruction is delocalized in the 20 non-doubled blocks.
- Lesson banked (L31): BFS cycle witnesses must skip both tree-edge orientations
  (single-orientation skip faked the stage-1 {2:992} artifact).

== v=7 FANO-SQUARE-FANO MARGIN PROBE: VERDICT NO ==
- Question: does the excluded consistent+small-gap center-direction ordering ever appear
  as a real margin solution? Random restarts 0/800 accepted. Definitive perturbation
  sweep (scales 0.05/0.1/0.3/1.0/3.0, motion-invariant dedupe + jitter-reconvergence
  isolation): 0 passes at every scale. Diagnostics: only the concyclic family passes
  margin gates (26/100 concyclic starts, reachable only from the concyclic
  neighborhood; 0/300 perturbed starts survive incidence/extra-R gates). So on this
  geometry the margin variety is concyclic-only - consistent with the v=4 anchor and
  the (STAR) classification. Dimension explains the 0/800: 15 unknowns - 7 equations
  = 8 = the concyclic family's dimension (lesson L32: seed known families).

== POLLS ==
- PR lefttosolve2/open-math-agents#307452: OPEN, unmerged (12-17T12:16:45Z). H2 staged.
- Root ask #2789145: no confirmed reply. Root board: @PetrouilFan PLAN on shared-edge
  R3.H2 (<=3 triangles per radius class of a 5-set; BAD 5-set => >=4 distinct radii of
  its 10) - relevant to our HasDistinctCircumradii target; @bobcy2015 released too_hard.

== HONEST ASSESSMENT ==
The closure lane is now kernel-backed on both ends: the geometric side (T1 inversion
lemma in-leaf, axioms-clean) and the design side (clean bipartiteness classification of
WHEN decomposition fails). The remaining gap is unchanged in shape: a design-side
forcing principle explaining the far-arc/scrambled hull pattern in genuine geometric
solutions. The v=7 probe says the excluded ordering is absent from the margin variety
there - the discriminating structure, if any, lives in the concyclic-neighborhood
characterization (family B's 26 solutions), which is next.

== NEXT QUEUE (t350) ==
(1) exact characterization of family B's 26 concyclic margin solutions (which gate
separates them; tau-dictionary is now exact/computable);
(2) fold the 992 classification into the leaf closure discussion as design-side evidence;
(3) H2 on #307452 merge (staged t325); (4) poll #2789145 + PetrouilFan R3.H2 notes;
(5) port PetrouilFan's |F_r|<=3 per-radius-class lemma toward HasDistinctCircumradii.
