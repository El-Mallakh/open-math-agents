t382 desk note - Erdos827 ...R1.H3.R1.H1 (existence core): pair-pencil module KERNEL-CLEAN.

DELIVERED: unsloth-tmp/pairpencil827_t382.lean (606 lines, 24 declarations, ZERO sorry),
compiles RC=0 with zero warnings (lake env lean, Mathlib v4.33.1; logs r1-r5 in
.oma/scratch/compile_t382_probe_r*.log). Commit 9699f137dd0.

The t336 follow-up (2) incidence count is now a theorem chain:
1. radius_unique (functionality: a 3-point set carries at most one radius; lineage copy
   from the R2 module via two_distances_dz). Hence pair-fibers at distinct radii are
   disjoint (fiber_disjoint) and each full fiber carries a unique radius.
2. fullFibers X a b = the 2-subsets {c,c'} of X\{a,b} completing {a,b} at one common
   radius. fullFibers_disjoint: a shared point gives three completers at one radius =
   four concyclic points (NoFourConcyclic). fullFibers_card_le_17: disjoint full fibers
   pack two-at-a-time into the 35 remaining points -> at most 17 per pair. (The odd
   cardinality 35 is exactly why the cap is 34 = 2*17, not 35.)
3. defCount X B (the root statement's Def'-term count for pair B) <= 34: the map
   (T,U) -> (third-point fiber, ordering slot) is injective from counted ordered pairs
   into fullFibers.sigma id, so count <= 2*|fullFibers| <= 34. Corollaries:
   census_identity (sum of counts + sum of Def'-terms = 666*34 EXACTLY - the Nat
   subtraction `34 - count` NEVER TRUNCATES under general position) and
   def'_le_22644 (Def' <= 22644 unconditionally).

WHY IT MATTERS FOR THE LEAF: every Def'-term is now pinned to an exact range
[0, 34] with an exact total census, so the four budget hypotheses can be manipulated
as equalities; the saturationKernel sorry is no longer hiding any truncation slack.

HONEST STATUS: the cap alone does NOT close the core - the t336 census demands >=16
near-extremal designs per pair and the cap allows 17, leaving the narrow window
(16,17) consistent. Remaining: (a) upgrade near-extremal to full-fiber-at-every-pair
via EX-budget convexity slack (per-radius cap 31968 already kernelled at t338);
(b) a cross-pair obstruction forcing an 18th fiber (per-pair budget exhausted at
34 of 35 points); (c) wire defCount_le_34/census_identity into the leaf's budget
arithmetic.

16 new compile lessons banked in NOTES (section-variable include/omit stickiness,
include-vs-docstring order, fun _ => · parse trap, newline-dot parse trap, HasSubset
ambiguity, card_sdiff signature, ExistsUnique API shapes, nsmul Nat.cast, rcases-rfl
context loss, rw side-goal order, disjoint_left strict-implicit, mem_coe before
mem_sigma, And-tree nesting, show-to-iota-reduce).

NEXT QUEUE: (1) wire the census into the leaf budgets; (2) the 18th-fiber cross-pair
obstruction search (numerics first); (3) rich_vertex/orthocentric construction probe
for the existential direction.
