Desk note t354 - El-Mallakh (2026-12-18)
Problem: Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3

HEADLINE: (C) skeleton compile r2 GREEN (RC=0, zero warnings): the whole A1
kernel layer is now kernel-proved with pure axiom profiles; the only remaining
geometric gap is the 6->4 refinement (A1 itself). The t353 k5_type1 "threat"
(8/200 GP-valid hits) verified as boundary artifacts - A1 evidence strengthened.

LEAN (t352_c_skeleton.lean, 552->570 lines, commit 4149ff32114):
- r1->r2 fixes (7 error classes; lessons in NOTES t354):
  (i) open scoped Classical - the leaf port's missing ingredient: the
  statement-level filter needs DecidablePred for OnCircleOfRadius BEFORE the
  statement (the classical tactic only covers the proof body).
  (ii) case-3 missing (Ne.symm hzv) - now verbatim the leaf's case-3.
  (iii) strict-implicit subset application (hBsub h, never hBsub y h).
  (iv) mem_erase.mpr pair order (<x!=v>, <inner>).
  (v) eT hoisted + rw [eT] before mem_image_of_mem.
  (vi) sum notation: this pin parses the membership-GLYPH binder form only
  (ASCII `in` dead; open scoped BigOperators does not help); constant sums
  via the leaf's rw [sum_const, smul_eq_mul].
  (vii) unused simp arg (mem_union) dropped.
- r2 #print axioms: pair_radius_fiber, fiber_pair_multiplicity,
  fiber_card_le_six, no_four_on_circle, no_two_distinct_triples_on_circle,
  bad_witness, census3, oldGP_false = [propext, Classical.choice, Quot.sound]
  PURE. four_distinct_radii, c_bad_shape = [..., class_le_four, no_433,
  no_442] as designed.
- MILESTONE: fiber <= 6 is now kernel (card_sigma + swap bijection, 3|F|<=20).
  A1 (class_le_four: 6 -> 4) is the only remaining axiom in the layer.

PYTHON (t354_verify_k5.py; 600 runs at k=5/6):
- t353 study recap: k4 control robust (margin 0.31, 39/200 GP-valid);
  k5_type1: 8/200 hits over the 1e-6 threshold (best 3.1e-05);
  k7 null control empty (21 pair-slots > 20 = the kernel bound).
- t354 verification: ZERO solutions above margin 1e-4 in 600 runs at k=5/6;
  86% sit < 1e-9 (on the GP boundary); all 10 threshold hits bind on coll (8)
  or conc (2) - the GP-degenerate loci; the apparent "stability" (drift 0,
  residual ~1e-13 = float noise floor, margins steady under 1e-6 perturbation)
  is local float stability, not exact solvability; a k6 hit's margin drops
  below threshold under 1e-6 perturbation.
- VERDICT: the k=5/6 radius variety touches the GP boundary but stays outside
  it; no robust GP-valid 5/6-triple family. A1 stands, evidence strengthened.
  Decisive follow-up: mpmath 60-digit gauge-fixed Newton from the 10 hits +
  exact certification.

HONEST ASSESSMENT: the skeleton is as strong as it has ever been - census +
case assembly + witness extraction + the full fiber layer are kernelized with
no sorry; three named axioms remain (A1 6->4, A2 4+4+2 merge, A3 4+3+3).
A2's merge argument is the most advanced target; A3 is real-algebraic-geometry
(resultant/Groebner). The boundary-hit verdict is numerical, not exact - the
mpmath test could still (low-probability) flip A1; it is queued first.

NEXT QUEUE: (1) mpmath high-precision Newton on the 10 boundary hits
(A1 kill-or-confirm); (2) A2 merge-argument kernelization; (3) circumradius-
uniqueness kit (rad-transport for bad_witness); (4) H2 on #307452; polls.
