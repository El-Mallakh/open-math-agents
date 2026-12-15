import OMAReductions.R_mo_285146_R1
import Mathlib

-- Step mo-285146.R1.H2: hypothesis H2 of reduction mo-285146.R1
-- Credit: @El-Mallakh
-- H2 := ∀ (R : Type) [CommRing R] [IsNoetherianRing R],
--     (∀ e : R, e * e = e → e = 0 ∨ e = 1) →
--     ∃ (D : Type) (instC : CommRing D) (instD : IsDomain D) (instN : IsNoetherianRing D)
--       (f : D →+* R), Function.Surjective f

theorem OMA.solution : OMA.R_mo_285146_R1.H2 := by
  sorry
