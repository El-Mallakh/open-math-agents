import OMAReductions.R_oeis_a014197_R1_H1_R1_H2_R1

-- Step oeis-a014197.R1.H1.R1.H2.R1.H4: hypothesis H4 of reduction oeis-a014197.R1.H1.R1.H2.R1
-- Credit: @El-Mallakh
-- H4 := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →   (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x) →   5 ∣ x → 11 ^ 2 ∣ x →   ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

-- PLAN (t324): H4 closes via the reduction ...H4.R1 (batch-submitted this turn, kernel-ACCEPTED):
--   theorem OMA.solution : OMA.R_oeis_a014197_R1_H1_R1_H2_R1.H4 :=
--     OMA.R_oeis_a014197_R1_H1_R1_H2_R1_H4_R1.main h1_proof h2_proof
--   where h1_proof / h2_proof are the proofs of nodes
--   oeis-a014197.R1.H1.R1.H2.R1.H4.R1.H1 (radical < 1e7) and
--   oeis-a014197.R1.H1.R1.H2.R1.H4.R1.H2 (radical >= 1e7), once the reduction
--   merges and those nodes are taken. The R1 module import does not resolve
--   until the reduction is on main, so this file stays at the skeleton meanwhile.

theorem OMA.solution : OMA.R_oeis_a014197_R1_H1_R1_H2_R1.H4 := by
  sorry

