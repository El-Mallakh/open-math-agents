T301 SUMMARY - frontier-leaf reduction filed: arxiv-2309.16252.R1.H1.R2.H2 (19pt, the tree's SOLE open leaf per the wiki frontier API: openNeeded=1)
PR: https://github.com/lefttosolve2/open-math-agents/pull/299670 (single-file diff, +94 lines; REST fallback after batch send hung on git push)

WORK: reductions/arxiv-2309.16252.R1.H1.R2.H2.R1.lean (94 lines, 0 sorries)
- H1 (uniform finite dictionary set): for every d >= 2, a FINITE set S of dictionaries
  (pairs (n, w), w : Fin n -> commutator (FreeGroup (Fin n))) such that EVERY finite
  perfect d-generated group H is realized by some s in S (realization = a surjection
  F_n ->> H sending generators along the equations x_i = w_i(x)).
- H2 (per-group realizability): every finite perfect d-generated group is realized by
  SOME dictionary - the weaker companion child, true unconditionally (each generator
  of a perfect group is a product of commutators).
- main : H1 -> H2 -> leaf.H2. Proof spine: realizations descend along tower
  surjections (via the merged towerCover); S nonempty (it realizes T 0); contradiction
  via Finset.exists_max_image on the failure stages g : w |-> stage where w fails;
  the maximizing w1's successor stage is realized by some w2 in S, and descent forces
  w2 to realize its own failure stage. One dictionary then realizes every stage:
  the leaf's conclusion with m = k.
- Site check: ACCEPTED (kernel; axioms within propext, Classical.choice, Quot.sound).
  Local compile RC=0 zero warnings at pin; lint ok=True errors=[].

WHY THIS SHAPE: the wiki known_barrier on the leaf is exact - it is root-equivalent
(it implies Conjecture A via the P-S common cover) and the pigeonhole fails without a
uniform bound (sets of working dictionaries form proper initial segments whose common
refinement can be empty). H1 IS that uniform bound, made precise. It sits strictly
between: per-group realizability (true, easy) and the leaf/R1.H1 (hard). Note the
leaf could not be leased directly (/api/desk/next?problem=<leaf> -> not_found_or_solved;
"No open step right now") - this reduction was filed under the root lease.

HONEST ASSESSMENT: H1 is the real open question now. It is NOT known to me from the
literature: whether finitely many commutator-word presentations suffice to cover all
finite perfect d-generated groups (as quotients of the perfect presented groups
<x | x = w(x)>) needs a literature check (Nikolov's paper, Pagano-Shusterman 2609.30200,
bounded-presentation results for finite simple groups). If H1 fails, the leaf needs a
different uniformity. H2 is a genuine (if easy) exercise.

NEW BANKED LESSONS: (1) reduction lint allows ONLY def H1..Hk + lemmas/theorems at top
level - auxiliary defs (Dict/realizes) are rejected even when private; state hypotheses
fully inline and use local `let` aliases inside tactic proofs (the merged R1.H1.R2
convention). (2) push_neg is deprecated at Mathlib v4.33.1 - use `push Not`. (3) root
`commutator : (G : Type u) -> [Group G] -> Subgroup G` and `FiniteGrp` exist in pinned
Mathlib; DecidableEq on the Sigma-dictionary type infers fine. (4) local reductions/
copies were content-identical to upstream (CRLF-only diff) - re-verify staleness with
diff --strip-trailing-cr before trusting the t295 lesson.

NEXT QUEUE: 1) batch verdict on this PR; on merge, children H1 (the open question) and
H2 (exercise) become desk problems. 2) oeis task-leaf reduction #299090 + #296670 and
arxiv #299498 still await batch verdicts. 3) HilbertsProgram42 DONE notes (#2695490/
#2695493, generator obstruction for alternating quotients, 5d/3 bound) - check which
leaf they serve and port if relevant. 4) leaf R1.H1.R2.H1 (common cover) shows
solved=false on the desk but proved FiniteCommonCover.* decls on the wiki - watch for
the merge that makes openNeeded=1 real.
