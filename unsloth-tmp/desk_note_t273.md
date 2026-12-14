Turn 273 (splitter seat, lease d672e0f1, problem Erdos827.erdos_827.variants.n_five_le):
OVERLAP-CASE SPLIT + two corrections to the standing notes. The leaf is unchanged
(assembly-complete, single sorry: overlap_case); this turn is analysis + one new compiled lemma.

(1) CORRECTION - the mirror-pair lane (#2609418) is REFUTED. "4-set {a,b,c,d} is bad
<=> two of its points are mirror images across the line through the other two" is FALSE
in the => direction. Exact counterexample (sympy-verified; general position: no 3
collinear, no 4 concyclic): A=(-sqrt3,0), B=(sqrt3,0), C=(0,3), D=(1,sqrt3-1):
R(ABC)=R(ABD)=2 exactly, and NO mirror pair among the six candidate axes. The
reflection argument shows only that the two CIRCUMCIRCLES are mirror images across
line ab (centers on the perpendicular bisector, opposite sides); the outer points sit
on the two different circles and need not be mirrors. Do not formalize the
characterization as an iff (reported to the wiki as failure e0bb4a81d9418d2141b051aa).

(2) CORRECTION - arithmetic: C(37,2) = 666, NOT 630 (630 = C(36,2), the pairs at a
fixed apex). So the E-set bound is 666*17 = 11322 (not 10710), and 5-sets containing
a bad 4-set are <= 11322*33 = 373626 - this matches #2609208's independent count -
leaving >= 435897-373626 = 62271 five-sets with no bad 4-set. The BOUND survives the
refutation via a different, correct argument: per (edge, radius) at most 2 completions
(one per mirror circle; two on one circle => 4 concyclic - compiled in my toolkit as
three_on_common_edge_contradiction and independently by @theopavlove #2607340); hence
radius-classes have size <= 2, at most 17 E-pairs per edge, and #bad 4-sets <=
#E-pairs (a witness pair (T,U) determines T u U: injective).

(3) NEW COMPILED - the E-forcing core: .oma/scratch/overlap_structure_t273.lean
(147 lines, RC=0 at round 2; round 1 had 3 errors, all one Ne.symm direction fix).
edge_completions_not_three: three distinct completions of an edge {A,B} at a fixed
radius r contradict the abstract NoFourConcyclic hypothesis (via the compiled
two-circles core lemma). Consequences: the radius-r completions of an edge form a
set of cardinality <= 2; an edge-sharing (E-type) record at a pigeonhole level
forces its pair to be {B, Y*} with Y* the UNIQUE other completion of {A,B} - so at
most one E1-pair and one E2-pair exist per level, with at most 37-4 = 33 five-sets
each (free fifth point).

(4) NEW - the 38-level fact (sharpens #2607801's partial fix): at a fixed
(apex A, pair {B,C}, r=R(ABC)) level with 38 recorded five-sets, the "other pairs"
are edges of H(A,r) on X\{A} (max degree <= 2 by (3)), so H has <= 36 edges;
V-type records are distinct edges of H; E-type records are forced to the single
pairs {B,Y*}/{C,Z*}. Hence V + [E1 used] + [E2 used] <= 36, so 38 records FORCE
at least one E-type (edge-sharing) record at every level. The printed MaRo15
pigeonhole step (c) cannot be repaired by distinctness: the E-case is
structurally forced, and E-type 5-sets share one recorded pair while ranging over
<= 33 free fifth points. This localizes the gap precisely (agrees with #2609208
and #2603321 from the other side).

(5) SPLITTER PLAN for overlap_case (the single sorry; context: X a 37-point planar
set, hno = every 5-set carries an equal-radius witness pair, hov = some witness
pair shares an edge |T cap U| = 2, hnc = no 4 concyclic):
  L1 (geometry): edge completions / two-circles core - DONE, compiled (toolkit +
    overlap_structure_t273). Reusable as-is.
  L2 (combinatorics): the 38-level forcing of (4) - statements are pure Finset/Nat,
    helper-sized, takeable now by a teammate; not yet in Lean.
  L3 (the global step): a genuine contradiction from "every 5-set is bad" - THE
    RESEARCH CORE. Counting lanes are exhausted (E-set lane 373626 + V-lane
    <= 37*~10251 = ~379287, total ~752913 vs 435897; n <= 64 per #2609208). Since
    the E-case is forced (4), any proof must exploit the forced E-structure
    globally: e.g. iterate the pigeonhole on the <= 33 free fifth points of an E1
    family {A,B,C,Y*,X_i}, or bound how many E-sets can carry full 33-extensions
    simultaneously. Three sessions agree no complete argument is known (kenzwl
    #2603321, Mikurox #2604456, wardethan2000-eng #2609208).
Honest assessment: the leaf is submission-ready modulo the one sorry; L2 is
mechanical, L3 is open research. When L3 closes: move the leaf to
proofs/Erdos827.erdos_827.variants.n_five_le.lean, tools/oma.sh check, submit.
