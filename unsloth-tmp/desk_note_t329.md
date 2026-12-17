DONE: rich_vertex kernel-proved (budget => dense radius) + the closure sorry now sits in a fully
enriched proof context.

NEW (.oma/scratch/t329_rich.lean RC=0 zero warnings, std-3 axioms; spliced into the leaf -
leaf RC=0, single-sorry warning = baseline):
  OMA.Rich827.rich_vertex : (43252 + 19 Def' <= EX) => exists a in X, r with
  F_a(r) = {B in (X-a)^2 : {a} cup B on a circle of radius r} of card >= 13.
  (Every class size <= 12 would zero all EX terms under Nat truncation; class sizes compared
  through the importable radius colouring; U |-> U.erase a injects into (X-a)^2.)
  OMA.solution enriched: the closure context now carries hfan (EX + 18 Def' <= 803862, t328),
  hD1 (Def' <= 20557), hD2 (Def' <= 20014), and hor (Q orthocentric, t327 classification
  applied to the closure's Q data) - all kernel-proved inside the proof state.

HANDOFF BRIDGE (in the leaf file + NOTES t329): a mono K4 under GP is an orthocentric system =
{triangle, its orthocentre}; all four face circumradii are then AUTOMATICALLY equal (sine rule:
angle BHC = 180 - A gives BC / sin(BHC) = 2R). Finding the closure's Q = finding a triangle of X
whose orthocentre lies in X; rich_vertex is the kernel-proved entry point (the dense radius where
the search must start). DEGREE-ROUTE SLACK quantified: the noY contradiction |D| >= 11351 vs
|D| <= 11322 tolerates Sigma_a (L{a}).card up to 128870 vs the uniform 128205 - slack 665.

LEAF STATE: 1328 lines; three proved helper blocks (t327 classification + H3_of_closure, t328
fan interlock, t329 rich_vertex); ONE sorry = the geometric closure core. sha256 3444f068...ff51fc.

NEXT: closure core (triangle+orthocentre search from the dense-radius structure, or the degree
route using the 665 slack), or release with this state. 5 compile lessons banked in NOTES
(camelCase Mathlib names notMem_erase/card_insert_of_notMem, beta-redex ascription, congr 1 +
filter_congr, filter_congr intro shape, elementwise erase-subset proofs).
