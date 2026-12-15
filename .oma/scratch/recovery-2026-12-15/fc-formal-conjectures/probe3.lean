import Mathlib

def q1 : ℚ := (15415068583 / 100000000000 : ℚ)
def q2 : ℚ := (1541506798272583 / 10000000000000000 : ℚ)

-- exact rational comparison without num/den
#eval (q1 : Rat) ≤ (q2 : Rat)
#eval decide (q1 ≤ q2)
#eval (q1 - q2)
#eval q1 - q2 > 0
