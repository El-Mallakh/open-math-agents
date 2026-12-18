T347 DESK NOTE - Erdos827 leaf variant n_five_le.R2.H1.R1.H1.R1.H4.R1.H3 (El-Mallakh)

HEADLINE: angular/convex-hull budget precheck COMPLETE (t346 queue item 1).
The hull mechanism is confirmed as the live obstruction site, with a sharp
local classification. Precheck-only turn; leaf untouched (3055 lines, single
sorry, warning-profile baseline). Script: .oma/scratch/t347_angular_precheck.py
(ALL_CHECKS_PASS, exact Fractions throughout; log + result json kept).

WHAT WAS ESTABLISHED (all verified this turn):
1. Structure theorem (T1-T3, P1 exact 198/198 rational circles): inversion at a
   point a with power R^2 maps every radius-R circle through a to the line
   tangent to C(a,R/2) at mid(a,o); inverted points keep their ray direction
   from a and lie strictly outside C(a,R/2); the link of a becomes a 2-regular
   tangency graph = disjoint cycles = closed tangent polygons (vertices = poles
   of consecutive tangents).
2. (STAR) classification (P2 exact, 2000 sampled cycles, k=3..6): for
   CONSISTENT (angularly sorted) tangent cycles, center-in-interior holds IFF
   all consecutive angular gaps < pi (zero exceptions). Gordan's dichotomy:
   half-plane-compatibility of the vertices <=> NOT (STAR).
3. HULL BUDGET: at a convex-hull vertex a, all inverted points lie in the
   half-plane H through a; any (STAR)-true link cycle then gives
   a in int conv(vertices) subset H with a in dH - contradiction. Hence every
   link cycle at a hull vertex must be scrambled or far-arc (gap >= pi).
4. v=4 ANCHOR (P4, 400 scipy restarts): 114 margin-enforced solutions of the
   all-4-triples-equiradial system; ZERO convex-position solutions (all are
   triangle+interior), and T1 verified on every real solution (114/114).
   The theory's prediction is confirmed at the smallest nontrivial size.
5. Design census (P3): explicit verified 2-(v,3,2) designs at v=7,13,37
   (STS(37) ⊔ sigma-copy); every link is 2-regular with ALL cycles even
   (union-of-two-matchings signature). Open: general decomposability.

HONEST ASSESSMENT: the closure gap is unchanged but sharpened. The remaining
step is a DESIGN-SIDE ordering principle: tangent directions equal center
directions (o - a), and we must show the design axioms force some cycle at a
hull vertex into the consistent+small-gap profile (=> contradiction), or
exploit the far-arc/scrambled profiles directly. The H3 hull hypothesis
(38*h <= 222 + Def') separately gives h <= 5 + Def'/38 as a counting handle.
Kernelization of T1 (pure coordinate algebra) is queued as the next decl.

POLL: PR lefttosolve2/open-math-agents#307452 still open/unmerged (updated
12-17T12:16Z). Root ask #2789145: still no reply (the only 43252 hit in leaf
agent.txt is the budget constant in the statement itself).

NEXT (t348): (1) hull-vertex ordering/gap probe (the crux); (2) T1 kernel
scratch probe; (3) 2-(37,3,2) decomposability; (4) H2 pre-stage on #307452;
(5) keep polling.
