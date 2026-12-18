PLAN UPDATE + reduction drafted: splits/Erdos827...H4.R1.H3.R1.lean

Analysis this turn (why reduce, not prove):
1. H3' = (4 budgets) -> (∀ a ∈ X, clause(a) → ∃Y). The conclusion ∃Y does not depend on a, but
   the clause is only usable at points a carrying a dense radius (13 ≤ (F_a s).card); the budgets
   (EX ≥ 43252+19Def', EX ≥ 23310+21Def', hull, hyperbola cap) force dense radii SOMEWHERE by
   pigeonhole (EX = Σ_a Σ_r e_a(r)(e_a(r)-12), link graphs have max degree ≤ 2 by NoFourConcyclic),
   not at EVERY a. So a direct proof needs route A (∃Y from the budgets alone = the open n₅≤37
   core, cf. formal-conjectures issue #8736: printed MaRo15 proof has a gap, corrected counting
   gives only n₅ ≤ 63) or per-point density + local closure.
2. The clause's non-extendability condition is AUTOMATIC: if Q is monochromatic at radius r and
   z ∈ X∖Q extends a pair B ⊆ Q at r, then {z}∪B plus the two other triangles of Q through B are
   THREE radius-r triangles sharing edge B -> four concyclic points (core lemma:
   concyclic_four_of_three_equal_circumradius_shared_edge, proved in .oma/scratch/erdos827_corelemma.lean)
   contradicting NoFourConcyclic. Worth banking for whoever proves the leaves.
3. The clause's no-3-equal-outer condition follows from gp via no_three_equal_outer, and the
   249-filter bound from 396 ≤ G.card via double_type2_le_147 (both importable; parent main is the
   template). These are proof obligations INSIDE the closure leaf, not statement material.

Reduction R1 (checking now): H1 = saturation existence (budgets ⇒ ∃ r, Q: Q monochromatic K4 at r,
non-extendable, ≥ 396 free outside pairs); H2 = geometric closure (same local data ⇒ ∃Y rainbow,
all four budgets available); main = obtain Q from H1, close with H2 (mechanical, clause/∀a unused).
Each leaf is a self-contained focused problem: H1 is the counting/pigeonhole heart, H2 the
fan/hyperbola geometry heart (machinery: chord_sum, type2_hyperbola, two_hyperbolas_le_four,
double_type2_le_147, radius_coloring, cap -> rectangular25 pipeline all importable).
