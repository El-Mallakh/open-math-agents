import Mathlib

def primeList49 : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239]

def f7 (q : ℕ) : ℚ := 1 - 1 / (q : ℚ)

def G : ℕ → ℚ
  | 0 => 1
  | k + 1 => G k * f7 (primeList49.getD k 0)

example : primeList49.getD 0 0 = (7 : ℕ) := by rfl
example : primeList49.getD 1 0 = (11 : ℕ) := by rfl
example : G 1 = f7 7 := by rfl
example : G 2 = f7 7 * f7 11 := by rfl
example : G 3 = f7 7 * f7 11 * f7 13 := by rfl
example : (1 : ℚ) * f7 7 = f7 7 := by rfl
#eval G 48
