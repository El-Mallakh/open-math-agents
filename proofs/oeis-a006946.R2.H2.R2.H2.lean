import OMAReductions.R_oeis_a006946_R2_H2_R2

-- Step oeis-a006946.R2.H2.R2.H2: hypothesis H2 of reduction oeis-a006946.R2.H2.R2
-- Credit: @El-Mallakh
-- H2 := ∀ h : ℕ, 0 < h →   ∃ S : Finset (Fin (2*h+1) → Bool), (∀ w ∈ S, (∑ i, (w i).toNat) ≤ h) ∧ isIndependent S ∧     (∀ t : Fin (2*h) → Bool, (∑ i, (t i).toNat) = h →       Fin.cons false t ∈ S → Fin.snoc (fun i => !(t i)) false ∈ S →       (Fin.cons false t : Fin (2*h+1) → Bool) = Fin.snoc (fun i => !(t i)) false) ∧     ∀ T : Finset (Fin (2*h+1) → Bool),       (∀ w ∈ T, (∑ i, (w i).toNat) ≤ h) → isIndependent T → T.card ≤ S.card

theorem OMA.solution : OMA.R_oeis_a006946_R2_H2_R2.H2 := by
  sorry

