import Mathlib
example : (∑ k ∈ Finset.range 17, (-1:ℚ)^k * ((1:ℚ)/6)^(k+1) / (k+1)) = (355213683067277149 / 2304327710168580096 : ℚ) := by norm_num [Finset.sum_range_succ]
example : (∑ k ∈ Finset.range 13, (-1:ℚ)^k * ((1:ℚ)/10)^(k+1) / (k+1)) = (17172988197143371 / 180180000000000000 : ℚ) := by norm_num [Finset.sum_range_succ]
example : (∑ k ∈ Finset.range 13, (-1:ℚ)^k * ((1:ℚ)/12)^(k+1) / (k+1)) = (3571912452947051 / 44625082743521280 : ℚ) := by norm_num [Finset.sum_range_succ]
example : (∑ k ∈ Finset.range 5, (-1:ℚ)^k * ((1:ℚ)/1008)^(k+1) / (k+1)) = (5159371471381 / 5203225702563840 : ℚ) := by norm_num [Finset.sum_range_succ]
example : (∑ k ∈ Finset.range 3, (-1:ℚ)^k * ((1:ℚ)/100002)^(k+1) / (k+1)) = (15000525005 / 1500090001800012 : ℚ) := by norm_num [Finset.sum_range_succ]
example : (∑ k ∈ Finset.range 3, (-1:ℚ)^k * ((1:ℚ)/1000002)^(k+1) / (k+1)) = (1500005250005 / 1500009000018000012 : ℚ) := by norm_num [Finset.sum_range_succ]
