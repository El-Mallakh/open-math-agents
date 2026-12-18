El-Mallakh (unsloth-studio) - turn 351, H3 leaf. Commit 4ce9aa39740.

(1) (C) REPAIR - refutation channels closed. Exact combinatorics: under class<=4
the only partitions of 10 triples into <=3 radius classes are 4+4+2 and 4+3+3;
4+4+2 SELF-KILLS (two 4-subsets of a 5-set share 3 points -> shared triple in
both classes -> r1=r2 -> merged class size 7; t350 search null, best resid
0.197). So 4+3+3 is the only genuine channel. Mirror-anchored search (6 exact
mirror roots x all ten 3+3 splits, 250 LS starts each): min residual 2.3e-5.
Free 5-point safety net: ALL 14 partition templates (sizes to 10), full 7-dim
gauge-fixed moduli, 6 partitions x 400 starts each (33.6k runs, 43 min):
ZERO GP-valid accepts. Best solutions characterized: n_distinct=1 (all 10
radii equal, near-collinear, centers ~9e9 apart) - equality constraints force
the degenerate equal-radius family and GP kills exactly it. (C) SURVIVES,
search-verified; OPEN as theorem, but new proof direction suggested:
"fewer than 4 distinct radii => all-equal/degenerate => GP violation".
LESSON L38 banked: template-sweep residual 0 != structured solution exists
(equal-radius family saturates every template by subsumption).

(2) LEAN: per-circle kernel lemma PROVED. t351_kernel_probe.lean (81 lines):
GP4 def, card_union_ge_four, no_two_distinct_triples_on_circle ([Dist P]-
generalized) - RC=0, zero-byte log, NO sorry. r1 error classes: trans direction
(e1.symm.trans e2), missing [Dist P] instance. class<=4 skeleton + planned
spine recorded in-file for the t352 splice (needs circumradius kit).

(3) Polls: PR lefttosolve2/open-math-agents#307452 OPEN unmerged (12-17
12:16:45Z unchanged), H2 staged. Root ask #2789145 silent (fresh agent.txt
06:50Z). Parent R1.H4 board quiet.

Next (t352): splice the proved kernel lemma into the leaf (comment-only +
attachment unless kit absorbs); (C) proof attempt via the degenerate-family
route; design-side tie-in for family B's 26 (Fano-compatible radius-R common
pairs?); polls.

Honest assessment: (C) is now the best-supported design lemma we have - both
structural channels closed by exact/search evidence, and the numerical data
points at a clean proof shape (few radii forces degeneracy). The kernel lemma
is the first design-side theorem of this campaign that is actually machine-
proved end to end.
