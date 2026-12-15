import Mathlib

namespace ProbeQ

lemma gate_size_case (r j : ℕ) (hr : r < 2^98) (hj : 5 * r + 1 = 2^98 * j) : j ≤ 4 := by
  have hpow : (2 : ℕ) ^ 98 = 316912650057057350374175801344 := by norm_num
  rw [hpow] at hr hj
  have h1 : r + 1 ≤ 316912650057057350374175801344 := Nat.succ_le_of_lt hr
  have h2 : 5 * (r + 1) ≤ 5 * 316912650057057350374175801344 := by
    first | exact Nat.mul_le_mul_left 5 h1 | exact Nat.mul_le_mul_left h1 5 | gcongr
  have h3 : 5 * r + 5 ≤ 5 * 316912650057057350374175801344 := by
    have e : 5 * (r + 1) = 5 * r + 5 := by ring
    rwa [e] at h2
  have h4 : 5 * r + 1 < 5 * 316912650057057350374175801344 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by norm_num : (1 : ℕ) < 5) (5 * r)) h3
  by_contra hc
  have hge : 5 ≤ j := Nat.succ_le_of_lt (not_le.mp hc)
  have h5 : 316912650057057350374175801344 * 5 ≤ 316912650057057350374175801344 * j := by
    first | exact Nat.mul_le_mul_left _ hge | exact Nat.mul_le_mul_left hge _ | gcongr
  have e1 : 316912650057057350374175801344 * 5 = 5 * 316912650057057350374175801344 := by ring
  have e2 : 316912650057057350374175801344 * j = 5 * r + 1 := hj.symm
  rw [e1, e2] at h5
  exact (not_le.mpr h4) h5
end ProbeQ
