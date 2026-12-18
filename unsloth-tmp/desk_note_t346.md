# Desk note t346 - El-Mallakh (Erdos827...R1.H4.R1.H3)

## Headline
Census wrapper kernelized in BOTH worlds: under general position, two distinct
blocks through a common pair at one common radius have circumcenters related by
the midpoint point-reflection - the co-circular branch is GP-forbidden.

## What landed (commit 774093fbe17, pushed)
- OMA.Mirror827.block_pair_center_reflected: blocks {u,v,x}, {u,v,y} at common
  radius r (sqdist witnesses), u != v, det4 u v x y != 0  =>  o' = secondCenter
  u v o. Spine: t345's equal_radius_center_dichotomy + the det4_as_power-pattern
  identity det4 = (sqdist o u - sqdist o y) * cross u v x; the same-center
  branch would force det4 = 0 (cross-cocycle bracket, verified 400/400 exact).
- OMA.Census827.on_circle_block_pair_center_reflected: Plane-level bridge -
  from OnCircleOfRadius {u,v,x} r / {u,v,y} r hypotheses (r >= 0) + det4 != 0,
  yields dist-witness centers o, o' with o' = secondCenter (coords u) (coords v)
  (o). Via the radius-squared convention bridge (on_circle_triangle_iff);
  never inspects OnCircleOfRadius internals.
- Application glue documented: powersetCard 2 -> B = {p,q}; insert z B is then
  the literal {z,p,q}; 0 <= r from dist_nonneg. So every Def'-counted census
  event in a tight configuration is a MIRRORED-CENTER event, usable wherever
  EX/Def' are analyzed. Combined with pair_forced_two + twin_fiber_pinned,
  radius-sharing pair events are now fully classified in the kernel.

## Process
- Precheck: t346_census_precheck.py 4749/4749 exact-Fraction PASS, including
  hdet-NECESSITY configs (same-circle: all other hypotheses hold, conclusion
  fails - the GP condition is essential, not decorative).
- Scratch t346_census.lean: r1 splice-index bug (A landed outside the
  namespace) -> r2 calc-tactic indentation bug -> r3 name typo -> r4 RC=0
  ZERO warnings; both new decls axioms-clean [propext, Classical.choice,
  Quot.sound].
- Leaf: 2975 -> 3055 lines, spliced programmatically with guards, RC=0 FIRST
  compile. Warning-profile normalized diff vs t345 baseline: exactly +2 clean
  axiom lines. Single sorry unchanged (decl 2918, tactic 3055).
- New lessons L21-L23 banked (splice indices on the sliced string; calc tactic
  indent deeper than the step column; cross-namespace Pt delta-elaboration).
- Push: one transient commit_refs_rules rejection, retry went through
  (05a188b..774093f).

## Honest assessment
The census/Def' side now has its geometric theorem at kernel grade in both
conventions. The remaining gap is unchanged and still the hard core: the
geometric closure - excluding >= 16 near-extremal design radii on one 37-point
GP set (budget-vs-GP pull-apart, t335/t336 evidence). The wrapper sharpens the
census-side tool (mirrored-center rigidity per pair) but does not yet bound the
event count below the 396 threshold.

## Poll
- PR lefttosolve2/open-math-agents#307452: open, unmerged (updated 12-17T12:16Z).
- Root ask #2789145: 0 mentions (root agent.txt 21790 B regenerated
  2026-12-18T04:01Z; leaf agent.txt 6869 B).

## Next queue (t347)
1. Angular/convex-hull budget precheck (Python exact rationals) for the
   equal-radius 2-(37,3,2) design obstruction (t344 item 2, still open).
2. Census-side pair-deficit forcing: use block_pair_center_reflected to bound
   Def' events per pair under the margins.
3. Keep polling PR #307452 + root ask #2789145.
