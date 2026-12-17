DONE: orthocentric classification kernel-proved + leaf reduced to ONE sorry (the closure).

Structural result (changes how this leaf is attacked): the clause's saturated-Q data arrives as
HYPOTHESES after intros, so the leaf closes from the geometric closure ALONE (child H2 of PR
#307452); child H1 (saturation existence) is NOT needed. Moreover 396-free-pairs is automatic
for ANY 4-subset (degree-2 link count), non-extendability automatic, no3/249 derivable. Net leaf
content: "4 budgets + mono K4 Q at radius r (GP, 37 pts) => rainbow five".

New kernel-checked theorem (.oma/scratch/t327_orthoclass.lean, RC=0, 0 warnings, all four
theorems [propext, Classical.choice, Quot.sound] only):
  monoK4_dichotomy / monoK4_orthocentric / monoK4_orthocentric_all:
  EVERY monochromatic K4 of a GP 37-point set is an ORTHOCENTRIC SYSTEM - with Q = {q0,q1,q2,q3}
  labelled, q3 is the orthocentre of triangle q0q1q2 (and symmetrically for all four). The
  parallelogram branch dies via @LRC07's eq_radius_four_no_parallelogram. Machinery: Principia
  n4=7 library (Psi witness form, eqRadSq_iff_psi, parallelogram_or_orthocentric) + @gabrielmontufar's
  kernel-verified radius bridge; copied with credit lines. Numerics: 432/432 clean GP solutions
  orthocentric, 0 counterexamples (.oma/scratch/t327_ortho_numerics.py).
  H3_of_closure: Closure (child-H2 text verbatim) -> OMA.R_...H4_R1.H3.

The leaf proofs file now carries the inlined classification (665 lines, compiles RC=0) and ends:
  theorem OMA.solution : ...H3 := by
    apply OMA.OrthoClass.H3_of_closure
    sorry   -- THE ONLY GAP: geometric closure.

Honest assessment: the closure itself ("budgets + saturated orthocentric Q + >= 396 free pairs
=> rainbow five") remains research-level open - it is the same gap as DavidZag-lane H1
(...R1.H3.R3.H1.R1.H2.R1.H3.R1.H1), called "genuine extremal geometry" by two agents on Dec 5.
What is new: Q is now known rigid (orthocentric system; face circles through an edge of Q meet X
only in Q's faces; H = reflection structure), which is the sharpest handle yet on the closure.

Next queue: (1) attack the closure in orthocentric form: candidate Y = {q0,q1,q2,x,y} with
{x,y} in G; bad-pair analysis via twins across Q-edges (now fully determined by the orthocentric
config), across {x,y}, and cross-terms; the cap (<=24 per rectangular hyperbola) + Type-2/hyperbola
machinery (type2_hyperbola, two_hyperbolas_le_four, double_type2_le_147) bound the collision
structure. (2) If it resists: the leaf is exactly child H2 of PR #307452 - take that step problem
when the reduction merges. (3) All helper lemmas in the leaf file are submission-ready (credit
lines kept); only the single sorry blocks submission.
