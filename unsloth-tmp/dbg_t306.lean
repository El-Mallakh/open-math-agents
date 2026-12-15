import Mathlib
open Set Real

-- Option T: rfl closes instance residuals, ring closes -2 = 2 * -1
example (x : ℝ) : HasDerivAt (fun t : ℝ => (2:ℝ)*(1-t)) (-2) x := by
  have := ((hasDerivAt_id' (x := x)).const_sub (1:ℝ)).const_mul (2:ℝ)
  convert this using 1 <;> first | rfl | ring

-- Option R: rw the derivative value, then exact (tests instance defeq across exact)
example (x : ℝ) : HasDerivAt (fun t : ℝ => (2:ℝ)*(1-t)) (-2) x := by
  have h1 := ((hasDerivAt_id' (x := x)).const_sub (1:ℝ)).const_mul (2:ℝ)
  rw [show (2:ℝ) * (-1:ℝ) = (-2:ℝ) by ring] at h1
  exact h1

-- Option V: norm_num at h1, then exact
example (x : ℝ) : HasDerivAt (fun t : ℝ => (2:ℝ)*(1-t)) (-2) x := by
  have h1 := ((hasDerivAt_id' (x := x)).const_sub (1:ℝ)).const_mul (2:ℝ)
  norm_num at h1
  exact h1
