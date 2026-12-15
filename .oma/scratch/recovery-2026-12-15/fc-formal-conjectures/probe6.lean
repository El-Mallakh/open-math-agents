import Mathlib

-- exact same rationals as the data file, but compared with the DECIMAL-EXACT values
def a : ℚ := (15415068583 / 100000000000 : ℚ)          -- lhs at node 0 (12-dec rounded up)
def b : ℚ := (1541506798272583 / 10000000000000000 : ℚ) -- U_7 (18-dec ceiling)
#eval a <= b
#eval b <= a
-- the ACTUAL U_7 18-decimal ceiling from the json:
def b2 : ℚ := (1541506798272583000 / 10000000000000000000 : ℚ)
#eval a <= b2
#eval b2 <= a
