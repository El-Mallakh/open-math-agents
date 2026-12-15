import Mathlib

namespace ProbeQ

lemma gate_mod5_case (x : ℕ) (h1 : 1 = (4 * x) % 5) (hx : x < 5) : x = 4 := by
  omega

lemma q_hL (r : ℕ) : (5 * r + 1) % 5 = 1 := by
  rw [Nat.add_mod, Nat.mul_mod]
  simp

lemma key_full_gate (r j : ℕ) (hr : r < 2^98) (hj : 5 * r + 1 = 2^98 * j) : j = 4 := by
  have hpow : (2 : ℕ) ^ 98 = 316912650057057350374175801344 := by norm_num
  rw [hpow] at hr hj
  have hP5 : (316912650057057350374175801344 : ℕ) % 5 = 4 := by norm_num
  have hL : (5 * r + 1) % 5 = 1 := q_hL r
  have h1 := congrArg (· % 5) hj
  rw [Nat.mul_mod, hP5] at h1
  rw [hL] at h1
  have hmod : j % 5 = 4 := gate_mod5_case (j % 5) h1 (Nat.mod_lt j (by norm_num))
  have H : ∀ (a : ℕ), a % 5 = 4 → a ≤ 4 → a = 4 := by
    intro a ha hb
    omega
  have hle : j ≤ 4 := by
    sorry
  exact H j hmod hle
end ProbeQ
