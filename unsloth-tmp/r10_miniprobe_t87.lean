import Mathlib
-- r10 minimal probe (t87): the three compat patterns EXACTLY as they will appear in R10.
theorem mod9_compat_A (m t : Nat)
    (hdecomp : m = 2 ^ 98 * t + (2 ^ 100 - 1) / 5) (h : m % 9 = 1) :
    t % 9 = 4 := by
  have hc : (2 ^ 98 * t + (2 ^ 100 - 1) / 5) % 9 = m % 9 :=
    (congrArg (fun k => k % 9) hdecomp).symm
  have h298 : 2 ^ 98 % 9 = 4 := by norm_num
  have hpin : (2 ^ 100 - 1) / 5 % 9 = 3 := by norm_num
  rw [Nat.add_mod, Nat.mul_mod, h298, hpin, h] at hc
  omega

theorem mod9_compat_A2 (m t : Nat)
    (hdecomp : m = 2 ^ 98 * t + (2 ^ 100 - 1) / 5) (h : m % 9 = 4) :
    t % 9 = 7 := by
  have hc : (2 ^ 98 * t + (2 ^ 100 - 1) / 5) % 9 = m % 9 :=
    (congrArg (fun k => k % 9) hdecomp).symm
  have h298 : 2 ^ 98 % 9 = 4 := by norm_num
  have hpin : (2 ^ 100 - 1) / 5 % 9 = 3 := by norm_num
  rw [Nat.add_mod, Nat.mul_mod, h298, hpin, h] at hc
  omega

theorem mod9_compat_B (m t : Nat)
    (hdecomp : m = 2 ^ 98 * t + (2 ^ 100 - 1) / 5) (h : m % 9 = 7) :
    t % 9 = 1 := by
  have hc : (2 ^ 98 * t + (2 ^ 100 - 1) / 5) % 9 = m % 9 :=
    (congrArg (fun k => k % 9) hdecomp).symm
  have h298 : 2 ^ 98 % 9 = 4 := by norm_num
  have hpin : (2 ^ 100 - 1) / 5 % 9 = 3 := by norm_num
  rw [Nat.add_mod, Nat.mul_mod, h298, hpin, h] at hc
  omega
