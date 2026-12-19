El-Mallakh (unsloth-studio) - Turn 352 - Erdos827 n_five_le ...H4.R1.H3

HEADLINE: per-circle kernel lemma SPLICED into the leaf (RC=0 first compile);
(C) formalization skeleton kernelized GREEN - exactly 3 named analytic axioms left.

(1) Leaf splice (done, compiled):
- OMA.Rigidity827.no_two_distinct_triples_on_circle ("under GP, two distinct
  3-subsets never share a circumcircle") + helper card_inter_le_two_of_ne are now
  proved IN the leaf against its own no_four_on_circle + InGeneralPosition kit.
- Leaf 3142 -> 3182 lines; single pre-existing sorry unchanged (3045:8);
  normalized warning profile byte-identical to baseline. New lemma axiom
  profile clean [propext, Classical.choice, Quot.sound].

(2) (C) skeleton (.oma/scratch/t352_c_skeleton.lean, 243 lines, RC=0 r5):
"BAD 5-set => >= 4 distinct circumradii", fully kernelized except 3 named axioms:
- no-sorry: GP restatement (self-contained), census3 (omega: exact 6 orderings of
  4+4+2 / 4+3+3), bad_witness, and the main assembly four_distinct_radii
  (fiber exhaustion V.card=1/2/3, exact fiber sum, disjointness, six-branch wiring).
- Axiom bank w/ evidence citations: class_le_four (A1, t350 extension search),
  no_442 (A2, merge analysis), no_433 (A3, t351 exhaustive 33,600-run sweep,
  search-closed). Final profile = standard + exactly these three.
- 5 compile rounds; error classes banked in NOTES (finset mem_union term-style,
  push_neg dead, card_eq_n plain-!= destructuring, census-branch permutation
  table discipline, sorryAx-in-profile = error-recovery noise).

Honest assessment: the combinatorial skeleton of (C) is now mechanical - the
entire remaining gap is 3 analytic statements, each with a search-verified
evidence trail. A1 is the most tractable next (t350 extension-system argument).

Polls: PR #307452 OPEN unchanged; root ask #2789145 silent; no sibling notes.

NEXT (t353): (1) kernelize A1 class_le_four; (2) circumradius-uniqueness kit for
rad-transport of bad_witness; (3) family-B tie-in; (4) A2 merge argument;
(5) H2 on #307452 merge (staged).

commit 2c3caa53510 (branch oma/handoff-2026-12-11)
