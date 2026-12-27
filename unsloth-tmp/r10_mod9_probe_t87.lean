import Mathlib
-- r10 mod-9 probe r3 (t87): omega steps + norm_num literal evals + reversed chain
-- (r2 lesson: `decide` TIMES OUT on 2^98/2^100-scale literals - use norm_num, R9's r0_ident pattern)
theorem keyA_fwd (x : Nat) (h : x % 9 = 4) : (4 * x + 3) % 9 = 1 := by omega
theorem keyA_bwd (x : Nat) (h : (4 * x + 3) % 9 = 1) : x % 9 = 4 := by omega
theorem keyB_fwd (x : Nat) (h : x % 9 = 7) : (4 * x + 3) % 9 = 4 := by omega
theorem keyB_bwd (x : Nat) (h : (4 * x + 3) % 9 = 4) : x % 9 = 7 := by omega
theorem keyC_fwd (x : Nat) (h : x % 9 = 1) : (4 * x + 3) % 9 = 7 := by omega
theorem keyC_bwd (x : Nat) (h : (4 * x + 3) % 9 = 7) : x % 9 = 1 := by omega
theorem keyS1 (x : Nat) (h : (4 * x) % 9 = 4) : x % 9 = 1 := by omega
theorem keyS2 (x : Nat) (h : (4 * x) % 9 = 7) : x % 9 = 4 := by omega
theorem keyS3 (x : Nat) (h : (4 * x) % 9 = 1) : x % 9 = 7 := by omega
theorem pin9 : 2 ^ 98 % 9 = 4 := by norm_num
theorem pinP : (2 ^ 100 - 1) / 5 % 9 = 3 := by norm_num
-- r4 lesson: rw [Nat.add_mod, Nat.mul_mod] hits the FIRST matching occurrence -
-- state the goal with the big-mod-expression on the LEFT (congrArg .symm) so the
-- rewrites land there and omega closes the residual nested-mod identity.
theorem chain (m t : Nat)
    (hdecomp : m = 2 ^ 98 * t + (2 ^ 100 - 1) / 5) :
    (2 ^ 98 * t + (2 ^ 100 - 1) / 5) % 9 = m % 9 := by
  exact (congrArg (fun k => k % 9) hdecomp).symm
theorem compat (m t : Nat)
    (hdecomp : m = 2 ^ 98 * t + (2 ^ 100 - 1) / 5) (h : m % 9 = 7) : t % 9 = 1 := by
  have h298 : 2 ^ 98 % 9 = 4 := by norm_num
  have hpin : (2 ^ 100 - 1) / 5 % 9 = 3 := by norm_num
  have hc := chain m t hdecomp
  rw [Nat.add_mod, Nat.mul_mod, h298, hpin] at hc
  rw [h] at hc
  omega
