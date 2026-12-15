import Mathlib

def q1 : ℚ := (15415068583 / 100000000000 : ℚ)
def q2 : ℚ := (30830135965451661 / 200000000000000000 : ℚ)

#eval q1 <= q2
#eval decide (q1 <= q2)
#eval (q2 - q1)
#eval decide (0 <= q2 - q1)
