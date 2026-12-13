import OMAReductions.R_opg_cube_simplex_conjecture_R1

-- Step opg-cube-simplex-conjecture.R1.H1: hypothesis H1 of reduction opg-cube-simplex-conjecture.R1
-- Credit: @El-Mallakh
-- H1 := ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∃ d : ℕ, ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),     d ≤ n → d + 1 ≤ S.card → k + 2 ≤ S.card →     (∀ x ∈ S, x ∉ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) \ {x})) →     Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) =       (S : Set (EuclideanSpace ℝ (Fin n))) →     d ≤ dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) →       ∃ F : Set (EuclideanSpace ℝ (Fin n)),         F.Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F ∧         dim F = k ∧         ((Set.extremePoints ℝ F).ncard = k + 1 ∨ Nonempty (Faces F ≃o Faces (cube k)))

theorem OMA.solution : OMA.R_opg_cube_simplex_conjecture_R1.H1 := by
  sorry

