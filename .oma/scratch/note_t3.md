DONE: reduction ...H4.R1.H3.R1 filed + ACCEPTED (kernel: propext/Classical.choice/Quot.sound), batch send in flight.

H1 (saturation existence): the four budgets (43252+19Def' <= EX, hyperbola sections <= 24, 23310+21Def' <= EX,
38k <= 222+Def') imply ∃ r, Q ⊆ X: Q.card = 4, all four Q-triples have circumradius r, no z ∈ X∖Q extends a Q-pair
at r, and ≥ 396 pairs of X∖Q are free of Q at radius r. Note: non-extendability is likely AUTOMATIC (three
radius-r triangles on one edge of a monochromatic Q force 4 concyclic points - core lemma proved in scratch,
chord_sum/four_mem_ne_centers importable), so the real content is monochromatic-K4 existence + the 396 count.

H2 (geometric closure): same budgets + a saturated non-extendable Q with ≥ 396 free outside pairs ⇒ rainbow 5-set.
The clause's no-3-equal condition = no_three_equal_outer gp; the 249-filter bound = double_type2_le_147 from
396 ≤ G.card (parent main is the template). Fan/hyperbola machinery (type2_hyperbola, two_hyperbolas_le_four,
cap → rectangular25 pipeline) is all importable from the reduction chain.

main is mechanical: obtain Q,r from H1; apply H2; the clause and the ∀ a ∈ X quantifier are never needed
(intros + exact). Rationale for the split (why the leaf itself is research-hard): the clause is only usable at
points carrying a dense radius (13 ≤ (F_a s).card); the budgets force dense radii only somewhere, not at every a;
at a non-dense a the clause is vacuous and ∃Y would have to follow from the budgets alone = the open n5≤37 core
(cf. formal-conjectures issue #8736: printed MaRo15 gap, corrected counting gives n5 ≤ 63). See failure report
5787958b and the PLAN note for the full analysis. Next: take H2 (more tractable) once the reduction merges.
