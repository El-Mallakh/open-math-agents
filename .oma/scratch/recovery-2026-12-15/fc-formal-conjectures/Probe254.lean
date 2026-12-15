import Mathlib
open Finset

-- the 43 primes 7..199 (same as bridge PX)
def PX : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

-- Q1: List.filter signature / Prop predicate
#check @List.filter
example : List ℕ := (List.range 43).filter (fun i => PX.getD i 0 ∈ ({7,11} : Finset ℕ))

-- Q2: List.nodup_range
#check @List.nodup_range

-- Q3: Finset.sum_bij
#check @Finset.sum_bij

-- Q4: log_three_gt_d9
#check @Real.log_three_gt_d9

-- Q5: List.mem_toFinset
#check @List.mem_toFinset

-- Q6: totient product
#check @Nat.totient_mul_prod_primeFactors
#check @Nat.prod_primeFactors_of_squarefree

-- Q7: log_prod / log_le_sub_one / log_div
#check @Real.log_prod
#check @Real.log_le_sub_one_of_pos
#check @Real.log_div
#check @Real.log_mul

-- Q8: prod_div_distrib
#check @Finset.prod_div_distrib

-- Q9: decide-based PX injectivity + membership (the two data facts)
example : ∀ i j, i < 43 → j < 43 → PX.getD i 0 = PX.getD j 0 → i = j := by decide

example : ∀ q, 7 ≤ q → q < 200 → Nat.Prime q → q ∈ PX := by
  intro q h7 hlt hq
  have : q ∈ (List.range 200).toFinset := by
    rw [List.mem_toFinset, List.mem_range]; omega
  -- reduce to a finite check
  revert q h7 hlt hq
  decide

-- Q10: norm_num numerical bound
example : (711118419473773 / 1000000000000000 : ℝ) < Real.log 3 - 1/16807 := by
  have := Real.log_three_gt_d9
  norm_num at this ⊢
  linarith
