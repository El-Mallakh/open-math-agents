DONE: direct full-clause route + rich_vertex generalized (both budgets => dense radius) + the
three closure routes analysed and written at the sorry site.

- Push retry succeeded: a4681b7c075 (t330) is on the remote.
- NEW (.oma/scratch/t331_rich2.lean RC=0 zero warnings, std-3 axioms; spliced - leaf RC=0,
  single-sorry warning = baseline): rich_vertex_of_pos (1 <= EX => dense radius exists, the
  general form) + rich_vertex / rich_vertex_b2 as its budget-1/budget-2 instances (the trio
  replaces t329's single rich_vertex).
- STRATEGIC RESTRUCTURE: OMA.solution now intros the FULL H3 clause directly (same intro line as
  H3_of_closure) instead of routing through the t327 Closure abbrev - the full clause strictly
  dominates: it ADDS the thick-vertex covering data (s, B, C, hCov, hw), a in Q, no3 and the
  249-filter. H3_of_closure stays proved as fallback. The sorry context now carries hfan,
  hD1 (D <= 20557), hD2 (D <= 20014), hor, hrich, hpos, hrich2, hGauto - all kernel-proved.
- ROUTE ANALYSIS (at the sorry site in the leaf):
  A (561-family counting): Y = {q0,q1,q2,x,y}, {x,y} in G: 10 radii split - {q0q1q2} = r; six
    {qi,qj,w} != r (saturation); three {qi,x,y} != r (freedom); collisions only among the
    remaining nine. Naive bound fails (33 * E1 >> 561); need a Q-rigidity-restricted collision
    count below 396 - not yet quantified.
  B (degree route): noY => |D| >= 11351 vs |D| <= 11322; rich-vertex degrees need small(a), but
    the clause's covering data IS the negation of small(a) - need an alternate L{a} bound.
    Slack 665 quantified.
  C (construction): dense radius + bridge eqRadSq_of_orthocentric' - find a triangle of X whose
    orthocentre lies in X => mono-K4; saturation via the 12 Q-free circles; then route A.
- LEAF STATE: 1559 lines; helper blocks t327(+bridge)/t328/t329+(trio)/t330(free396); ONE sorry
  = closure core. sha256 16dd3e16...594d. Commit + push + wiki + beat follow.

NEXT: closure core - route C (orthocentre search) or route A refinement; or release with state.
