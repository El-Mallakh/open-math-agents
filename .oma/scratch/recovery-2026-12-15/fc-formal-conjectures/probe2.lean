import Mathlib

def q1 : ℚ := (15415068583 / 100000000000 : ℚ)
def q2 : ℚ := (1541506798272583 / 10000000000000000 : ℚ)

def rle (a b : ℚ) : Bool :=
  (a.num * b.den : ℤ) ≤ (b.num * a.den : ℤ) && (0 : ℤ) < a.den && (0 : ℤ) < b.den

#eval q1.num
#eval q1.den
#eval q2.num
#eval q2.den
#eval (q1.num * q2.den : ℤ) ≤ (q2.num * q1.den : ℤ)
#eval rle q1 q2
#eval q1 ≤ q2
