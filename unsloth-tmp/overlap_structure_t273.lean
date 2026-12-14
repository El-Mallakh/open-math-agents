import Mathlib

/-!
# Turn 273 scratch (t273): the OVERLAP-case local analysis + E-forcing core
# (Erdos827.erdos_827.variants.n_five_le, lease d672e0f1, role splitter)

Standalone: pinned 827.lean defs restated verbatim (same trick as the toolkit,
formal-conjectures ErdosProblems/827.lean:41-52), the compiled geometric core
from erdos827_corelemma.lean, and ONE new lemma: `edge_completions_not_three`.

## What this turn established (desk notes #2609418, #2609208, #2607801 read first)

(1) REFUTATION (exact, sympy-verified, see NOTES t273): the claim in #2609418
    "a 4-set {a,b,c,d} is bad <=> two of its points are mirror images across the
    line through the other two" is FALSE in the => direction. Counterexample
    (general position: no 3 collinear, no 4 concyclic; R(ABC) = R(ABD) = 2):
        A = (-sqrt 3, 0)   B = (sqrt 3, 0)   C = (0, 3)   D = (1, sqrt 3 - 1)
    No mirror pair among the six candidate axes (checked exactly). The reflection
    argument only shows the two CIRCUMCIRCLES are mirror images across line ab;
    the outer points need not be mirrors of each other (they sit on the two
    different mirror circles).
(2) SALVAGE of the #2609418 bound, by a DIFFERENT (correct) argument - the fibre
    bound (compiled: toolkit `three_on_common_edge_contradiction`; independently
    #2607340 `card_onCircleOfRadius_le_two`):
      * per edge {a,b} and radius r: at most 2 completions (one per mirror
        circle; two on one circle => 4 concyclic) - so radius-classes of the map
        c |-> R(abc) have size <= 2;
      * hence at most 35//2 = 17 E-pairs per edge, and #E-pairs <= C(37,2)*17.
      * NOTE the arithmetic slip in #2609418: C(37,2) = 666, NOT 630 (630 =
        C(36,2), the pairs at a fixed apex). Correct bound:
            #E-pairs <= 666 * 17 = 11322,  #bad 4-sets <= #E-pairs <= 11322
            (witness pair (T,U) determines T u U: the map is injective)
            5-sets containing a bad 4-set <= 11322 * 33 = 373626
            >= 435897 - 373626 = 62271 five-sets contain NO bad 4-set.
    (#2609208's independent count 33*666*17 = 373626 agrees with this.)
(3) NEW LOCAL FACT (the 38-level analysis, sharpens #2607801's partial fix).
    Fix apex A, pair {B,C}, r = R(ABC). The 38 five-sets recorded at this level
    each carry an "other pair" {D,E} with R(ADE) = r; such a pair is an edge of
    the graph H(A,r) on X \ {A}, u ~ v iff R(Auv) = r, which has MAXIMUM DEGREE
    <= 2 (edge_completions_not_three below, applied at (A,u)): so H has at most
    36*2/2 = 36 edges, and:
      * V-type records (pair disjoint from {B,C}): DISTINCT edges of H
        (the 5-set is {A,B,C} u pair, so distinct 5-sets give distinct pairs);
      * E1-type records (pair {B,Y}): R(ABY) = r forces Y to be the UNIQUE other
        completion of {A,B} at radius r (edge_completions_not_three), so at most
        ONE E1-pair exists, and its 5-sets {A,B,C,Y*,X} number at most 37-4 = 33
        (free fifth point X);
      * E2-type records (pair {C,Z}): symmetric, at most one pair, <= 33 five-sets.
    Hence V + [E1 used] + [E2 used] <= 36, so 38 records FORCE at least one
    E-type (edge-sharing) record at every level - the pigeonhole step (c) of the
    printed MaRo15 proof cannot be repaired by distinctness alone: the E-case is
    structurally forced, and the E-type 5-sets share a single recorded pair while
    ranging over <= 33 free fifth points. This is exactly where the printed
    proof slips (#2607801) and why no session-scale fix was found (#2609208).
(4) PRICING for the splitter plan: overlap_case = (local geometry: DONE, this
    file + toolkit) + (local 38-level combinatorics: statements above, pure
    Finset/Nat) + (the global step: a genuine contradiction from "every 5-set is
    bad" - the open research piece; the counting lanes are exhausted at n <= 64
    per #2609208, and the E-set bound 11322*33 + V-lane 37*10251 = 752913 leaves
    no contradiction against 435897).

Lineage: geometric core from erdos827_corelemma.lean (t252-t271 sessions);
fibre bound independently compiled by @theopavlove (#2607340, credited there).
-/

namespace Erdos827Core

/-- Pinned 827.lean:41-42, verbatim. -/
def OnCircleOfRadius (S : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) : Prop :=
  ∃ c, ∀ p ∈ S, dist p c = r

/-- The compiled geometric core (copied verbatim from erdos827_corelemma.lean):
three triangles of a common circumradius on a common edge force four concyclic
vertices (two-circles lemma `eq_of_dist_eq_of_dist_eq_of_finrank_eq_two`). -/
lemma concyclic_four_of_three_equal_circumradius_shared_edge
    {A B C D E : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hAB : A ≠ B)
    {O₁ O₂ O₃ : EuclideanSpace ℝ (Fin 2)}
    (hO₁A : dist O₁ A = r) (hO₁B : dist O₁ B = r) (hO₁C : dist O₁ C = r)
    (hO₂A : dist O₂ A = r) (hO₂B : dist O₂ B = r) (hO₂D : dist O₂ D = r)
    (hO₃A : dist O₃ A = r) (hO₃B : dist O₃ B = r) (hO₃E : dist O₃ E = r) :
    (∃ c, dist c A = r ∧ dist c B = r ∧ dist c C = r ∧ dist c D = r) ∨
    (∃ c, dist c A = r ∧ dist c B = r ∧ dist c C = r ∧ dist c E = r) ∨
    (∃ c, dist c A = r ∧ dist c B = r ∧ dist c D = r ∧ dist c E = r) := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rcases eq_or_ne O₁ O₂ with h | h
  · exact Or.inl ⟨O₁, hO₁A, hO₁B, hO₁C, by rw [h]; exact hO₂D⟩
  · rcases eq_or_ne O₁ O₃ with h' | h'
    · exact Or.inr (Or.inl ⟨O₁, hO₁A, hO₁B, hO₁C, by rw [h']; exact hO₃E⟩)
    · rcases eq_or_ne O₂ O₃ with h'' | h''
      · exact Or.inr (Or.inr ⟨O₂, hO₂A, hO₂B, hO₂D, by rw [h'']; exact hO₃E⟩)
      · have hcontra := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd hAB h''
            hO₂A hO₃A hO₁A hO₂B hO₃B hO₁B
        rcases hcontra with h2 | h3
        · exact absurd h2 h
        · exact absurd h3 h'

/-- NEW (t273): the E-forcing geometric core. Three distinct completions of an
edge {A,B} at a fixed radius r are impossible under the abstract
NoFourConcyclic hypothesis: the three triangles {A,B,C₁}, {A,B,C₂}, {A,B,C₃}
share the edge {A,B} with the same circumradius r, so the compiled core lemma
puts four of their vertices on one circle. Consequences used by the 38-level
analysis (header item 3): the radius-r completions of an edge form a set of
cardinality <= 2 (one point on each mirror circle), and an edge-sharing
(E-type) record at a pigeonhole level forces its pair to be {B, Y*} with Y* the
unique other completion of {A,B} - at most one such pair, with at most 33
five-sets per pair (free fifth point). -/
lemma edge_completions_not_three
    {A B C₁ C₂ C₃ : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) {r : ℝ}
    (hnc4 : ∀ (A' B' C' D' : EuclideanSpace ℝ (Fin 2)),
      A' ≠ B' → A' ≠ C' → A' ≠ D' → B' ≠ C' → B' ≠ D' → C' ≠ D' →
      ¬ ∃ c, dist c A' = r ∧ dist c B' = r ∧ dist c C' = r ∧ dist c D' = r)
    (hC₁ : OnCircleOfRadius ({A, B, C₁} : Finset (EuclideanSpace ℝ (Fin 2))) r)
    (hC₂ : OnCircleOfRadius ({A, B, C₂} : Finset (EuclideanSpace ℝ (Fin 2))) r)
    (hC₃ : OnCircleOfRadius ({A, B, C₃} : Finset (EuclideanSpace ℝ (Fin 2))) r)
    (hC₁nA : C₁ ≠ A) (hC₁nB : C₁ ≠ B)
    (hC₂nA : C₂ ≠ A) (hC₂nB : C₂ ≠ B)
    (hC₃nA : C₃ ≠ A) (hC₃nB : C₃ ≠ B)
    (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃) (h23 : C₂ ≠ C₃) : False := by
  obtain ⟨O₁, hO₁⟩ := hC₁
  obtain ⟨O₂, hO₂⟩ := hC₂
  obtain ⟨O₃, hO₃⟩ := hC₃
  have h₁ : dist O₁ A = r ∧ dist O₁ B = r ∧ dist O₁ C₁ = r :=
    ⟨by rw [dist_comm]; exact hO₁ A (by simp),
     by rw [dist_comm]; exact hO₁ B (by simp),
     by rw [dist_comm]; exact hO₁ C₁ (by simp)⟩
  have h₂ : dist O₂ A = r ∧ dist O₂ B = r ∧ dist O₂ C₂ = r :=
    ⟨by rw [dist_comm]; exact hO₂ A (by simp),
     by rw [dist_comm]; exact hO₂ B (by simp),
     by rw [dist_comm]; exact hO₂ C₂ (by simp)⟩
  have h₃ : dist O₃ A = r ∧ dist O₃ B = r ∧ dist O₃ C₃ = r :=
    ⟨by rw [dist_comm]; exact hO₃ A (by simp),
     by rw [dist_comm]; exact hO₃ B (by simp),
     by rw [dist_comm]; exact hO₃ C₃ (by simp)⟩
  have hcore := concyclic_four_of_three_equal_circumradius_shared_edge hAB
    h₁.1 h₁.2.1 h₁.2.2 h₂.1 h₂.2.1 h₂.2.2 h₃.1 h₃.2.1 h₃.2.2
  rcases hcore with ⟨c, hcA, hcB, hcC, hcD⟩ | ⟨c, hcA, hcB, hcC, hcE⟩ | ⟨c, hcA, hcB, hcD, hcE⟩
  · exact hnc4 A B C₁ C₂ hAB hC₁nA.symm hC₂nA.symm hC₁nB.symm hC₂nB.symm h12 ⟨c, hcA, hcB, hcC, hcD⟩
  · exact hnc4 A B C₁ C₃ hAB hC₁nA.symm hC₃nA.symm hC₁nB.symm hC₃nB.symm h13 ⟨c, hcA, hcB, hcC, hcE⟩
  · exact hnc4 A B C₂ C₃ hAB hC₂nA.symm hC₃nA.symm hC₂nB.symm hC₃nB.symm h23 ⟨c, hcA, hcB, hcD, hcE⟩

/-- Arithmetic pins for the 38-level analysis (all kernel-checked). -/
lemma pins38 : 36 * 2 / 2 = 36 ∧ 37 - 4 = 33 ∧ 35 / 2 = 17 ∧ 666 * 17 = 11322 ∧
    11322 * 33 = 373626 ∧ 435897 - 373626 = 62271 ∧ 38 > 36 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

end Erdos827Core
