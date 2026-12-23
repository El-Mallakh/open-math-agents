import Mathlib
-- t352 probe: extraction machinery for the per-circle triple uniqueness splice.

open Finset

private theorem card_inter_le_two_of_ne {P : Type} [DecidableEq P] (T1 T2 : Finset P)
    (h1 : T1.card = 3) (h2 : T2.card = 3) (hne : T1 ≠ T2) : (T1 ∩ T2).card ≤ 2 := by
  by_contra hc
  have hc3 : 3 ≤ (T1 ∩ T2).card := by omega
  have e1 : T1 ∩ T2 = T1 := eq_of_subset_of_card_le inter_subset_left (by omega)
  have e2 : T1 ∩ T2 = T2 := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact hne (e1.symm.trans e2)

theorem union_ge_four {P : Type} [DecidableEq P] (T1 T2 : Finset P)
    (h1 : T1.card = 3) (h2 : T2.card = 3) (hne : T1 ≠ T2) : 4 ≤ (T1 ∪ T2).card := by
  have hunion : (T1 ∪ T2).card + (T1 ∩ T2).card = T1.card + T2.card :=
    card_union_add_card_inter T1 T2
  have hle2 : (T1 ∩ T2).card ≤ 2 := card_inter_le_two_of_ne T1 T2 h1 h2 hne
  omega

-- extraction: 4-element subset -> 4 distinct points (probe the rcases shape)
theorem extract_four {P : Type} [DecidableEq P] (U : Finset P) (hU : U.card = 4) :
    ∃ (w x y z : P), w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ U = {w, x, y, z} := by
  obtain ⟨w, x, y, z, hwx, hwy, hwz, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_four.mp hU
  exact ⟨w, x, y, z, hwx, hwy, hwz, hxy, hxz, hyz, rfl⟩

-- also check exists_subset_card_eq availability
theorem sub_of_card {P : Type} [DecidableEq P] (S : Finset P) (h : 4 ≤ S.card) :
    ∃ U ⊆ S, U.card = 4 := Finset.exists_subset_card_eq h

#print axioms extract_four
