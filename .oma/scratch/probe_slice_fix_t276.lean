import Mathlib

#check @div_le_div_iff
#check @div_le_div_iff₀

-- T2: norm_num direct on concrete real division inequality
example : (3571912452947051:ℝ)/(44625082743521280:ℝ) ≤ (80042707673538:ℝ)/1000000000000000 := by
  norm_num

-- T3: exact_mod_cast from Q
example : (3571912452947051:ℝ)/(44625082743521280:ℝ) ≤ (80042707673538:ℝ)/1000000000000000 := by
  exact_mod_cast (show (3571912452947051:ℚ)/44625082743521280 ≤ (80042707673538:ℚ)/1000000000000000 from by norm_num)

-- T4: real-form sum evaluation directly
example : (∑ k ∈ Finset.range 13, (-1:ℝ)^k * ((1:ℝ)/(12:ℝ))^(k+1) / (k+1)) = (3571912452947051:ℝ)/(44625082743521280:ℝ) := by
  norm_num [Finset.sum_range_succ]

-- T5: Q-form cast + norm_num closer
example : ((3571912452947051 / 44625082743521280 : ℚ) : ℝ) = (3571912452947051:ℝ)/(44625082743521280:ℝ) := by
  norm_num
