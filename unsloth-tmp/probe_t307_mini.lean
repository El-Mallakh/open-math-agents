import Mathlib

-- M1: Nat.Prime decidability at a variable + through a def
example (x : ℕ) : Decidable (Nat.Prime x) := inferInstance

def VP (p : ℕ) : Prop := Nat.Prime p ∧ 541 < p ∧ p % 13 ≠ 1

example : Decidable (VP 557) := inferInstance

-- M2: sum notation forms
example : (∑ i ∈ Finset.range 3, (i : ℚ)) = 3 := by norm_num
example : (∑ i in Finset.range 3, (i : ℚ)) = 3 := by norm_num

-- M3: minFac decide + prime_def_minFac
example : (557 : ℕ).minFac = 557 := by decide
example : Nat.Prime 557 := Nat.prime_def_minFac.mpr ⟨by decide, by decide⟩

-- M4: bounded decide forms + depth
example : ∀ i ∈ Finset.range 5, i ≤ 10 := by decide
example : ∀ i ∈ Finset.range 34, i < 100 := by decide
set_option maxRecDepth 200000 in
example : ∀ q ∈ Finset.range 773, q < 1000 := by decide
example : ∀ i : Fin 34, (i : ℕ) < 100 := by decide

-- M5: range_subset_range
example (a b : ℕ) (hab : a ≤ b) : Finset.range a ⊆ Finset.range b :=
  Finset.range_subset_range.mpr hab

-- M6: card_image_of_injOn membership handling
example : ((Finset.range 2).image (fun x => x + 1)).card = 2 := by
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range 2
  · intro x hx y hy hxy
    simp only [Finset.mem_range] at hx hy
    omega

-- M7: DecidablePred via tactic form
instance : DecidablePred VP := by
  intro p
  show Decidable (Nat.Prime p ∧ 541 < p ∧ p % 13 ≠ 1)
  infer_instance

-- M8: minFac-form bounded decide (rank-fact shape, small scale)
def nthVS (k : ℕ) : ℕ := match k with | 0 => 557 | 1 => 563 | _ => 0
example : ∀ i ∈ Finset.range 2, 2 ≤ nthVS i ∧ (nthVS i).minFac = nthVS i := by decide
set_option maxRecDepth 200000 in
example : ∀ q ∈ Finset.range 570, (2 ≤ q ∧ q.minFac = q) →
    ∀ k ∈ Finset.range 2, q < nthVS k → q ∈ (Finset.range k).image nthVS := by decide
