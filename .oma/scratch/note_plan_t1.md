PLAN: H3' of reduction ...H4.R1 (high-excess core + rectangular-hyperbola cap).

Structure mapped (this turn): H3' = (h1: 43252+19Def' <= EX) -> (cap: every rectangular-hyperbola
section of X has <= 24 pts) -> (hd: 23310+21Def' <= EX) -> (hull: 38k <= 222+Def') ->
(∀ a ∈ X, [saturated-local-data clause] → ∃Y rainbow). Siblings H1' (four-cycle count) and H2'
(conic sections) are SOLVED by @LRC07 (r/35548, r/35549); their proofs are copyable with credit.
Importable from the reduction chain: OMA.CircumradiusHyperbola.{no_three_equal_outer,
type2_hyperbola, eq_radius_four_no_parallelogram, two_hyperbolas_le_four, double_type2_le_147},
OMA.CircumradiusOverlap.radius_coloring, ConicBudget.envelope, HyperbolaEight.rectangular25.

Subgoals:
1. Step-0 literature check (erdosproblems 827 forum + formal-conjectures issue #8736 + arXiv
   1402.6276): confirm no published proof of THIS clause-level statement; map MaRo15 Thm 1.2
   high-excess argument onto the clause.
2. Route A (direct): show h1 (+cap, hd, hull) alone forces a rainbow 5-set, making the clause
   irrelevant. Key lemma candidate: EX terms are (N_a(r_T) - 12) with N_a(s) = (F_a s).card;
   EX >= 43252 forces dense radii somewhere. Open question: does it force them at EVERY a?
3. Route B (clause route): intro a; derive 13 <= (F_a s).card for a dense s at a (pigeonhole
   from h1 restricted to a? needs an upper bound on EX in terms of local data); instantiate D, C;
   build saturated non-extendable Q at r ∈ {s} ∪ C with |G| >= 396; close with
   double_type2_le_147 + no_three_equal_outer + the 249-filter bound (mechanical, parent-main
   template exists) and the fan geometry (Type-2/hyperbola lemmas).
4. If both stall after honest attempts: reduce H3' further (split clause instantiation vs
   geometry closure) via tools/oma.sh reduce.

Notes: DavidZag's R1.H3.R3.H1.R1.H2.R1.H3.R1.{H1,H2} are the same clause shape with TWO dense
radii (13 <= F a r, 13 <= F a s, r != s) and are ALSO open - cross-pollination candidate.
Forecast: success 0.15, 240 min (last open leaf of the tree; LRC07 proved siblings, left this).
