import Mathlib

def primeList49 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239]

-- risky tactic tests
example : primeList49.Nodup := by decide
example : ∀ q ∈ Finset.Ico 114 127, ¬ Nat.Prime q := by decide
example : (8:ℚ)/21 < ∏ i ∈ Finset.range 48, (1 - 1 / (primeList49.getD i 239 : ℚ)) := by decide
example : ∀ (i : ℕ), i < 3 → ∀ q ∈ Finset.Ico (primeList49.getElem i (by omega) + 1) (primeList49.getElem (i+1) (by omega)), ¬ Nat.Prime q := by
  intro i hi
  interval_cases i <;> decide

#check @List.getD_eq_getElem
#check @Finset.prod_range_succ
#check @Finset.mul_prod_sdiff
#check @List.mem_toFinset
#check @Finset.card_insert_of_notMem
#check @Nat.prime_of_mem_primeFactors
#check @Finset.prod_le_one
#check @Finset.card_le_card
#check @Nat.lt_trichotomy
#check @Finset.card_pos
#check @Finset.max'_mem
#check @Finset.card_erase_of_mem
#check @Finset.mem_of_mem_erase
#check @List.length_take
#check @List.Nodup.take
#check @List.prod_append
#check @List.mem_append
#check @Finset.prod_insert
#check @Finset.not_mem_erase
#check @Nat.cast_sub
#check @div_le_div_iff₀
#check @List.take_subset_take
#check @Finset.coe_subset
