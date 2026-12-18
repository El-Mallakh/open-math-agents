import Mathlib

/-!
# t311 probe - PROOF PATTERNS for the r=13 slice corollary + uniform identity.
# Kit signatures stubbed as AXIOMS (pattern-probe lesson: never proved bodies).
# Candidates: (1) slice13_36phi via omega from pinned_D_id_1 (r=13)
# (2a/2b) congruence corollaries phi % 13 = 4, m % 36 = 11 via omega
# (3) uniform identity over Q: field_simp + linear_combination (cast pinned_D_id_2).
# Math: 13*D = 3*phi(m)+1 and D*12 = m+1 (D := 3*phi(m)-m) => 13*(3phi-m) = 3phi+1
#   => 39phi - 13m = 3phi + 1 => 36phi = 13m + 1 (omega: linear, Nat-sub truncation).
# Uniform identity: 3*phi*(r-1) - m*r - 1 = (3phi - m)(r-1) - (m+1) = 0 by pinned_D_id_2.
# 0 < m is an explicit hypothesis here (wall usage has m >= 1667; final file derives it).
-/

open Nat

axiom pinned_D_id_1 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    r * (3 * m.totient - m) = 3 * m.totient + 1

axiom pinned_D_id_2 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (3 * m.totient - m) * (r - 1) = m + 1

axiom pinned_three_phi_gt (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : m < 3 * m.totient

-- (1) r = 13 slice: 36*phi(m) = 13*m + 1
lemma probe_slice13 (m : ℕ) (hrn : ¬ (13 : ℕ) ∣ m)
    (heq : 13 * m + 1 = 3 * (13 * m).totient) :
    36 * m.totient = 13 * m + 1 := by
  have i1 := pinned_D_id_1 13 m (by decide) hrn heq
  omega

-- (2a) congruence corollary: phi(m) = 4 mod 13 (36 = 10 mod 13, 10*4 = 40 = 1 mod 13)
lemma probe_slice13_mod13 (m : ℕ) (h : 36 * m.totient = 13 * m + 1) :
    m.totient % 13 = 4 := by omega

-- (2b) congruence corollary: m = 11 mod 36 (13*25 = 325 = 1 mod 36, -25 = 11 mod 36)
lemma probe_slice13_mod36 (m : ℕ) (h : 36 * m.totient = 13 * m + 1) :
    m % 36 = 11 := by omega

-- (3) uniform identity over Q
lemma probe_uniform (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m) (hm : 0 < m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (m.totient : ℚ) / (m : ℚ)
      = (r : ℚ) / (3 * ((r : ℚ) - 1)) + 1 / (3 * (m : ℚ) * ((r : ℚ) - 1)) := by
  have hlt := pinned_three_phi_gt r m hr hrn heq
  have hle : m ≤ 3 * m.totient := by omega
  have hr1n : 1 ≤ r := by have := hr.two_le; omega
  have i2 := pinned_D_id_2 r m hr hrn heq
  have key : (3 * (m.totient : ℚ) - (m : ℚ)) * ((r : ℚ) - 1) = (m : ℚ) + 1 := by
    have e1 : ((3 * m.totient - m : ℕ) : ℚ) = 3 * (m.totient : ℚ) - (m : ℚ) := by
      rw [Nat.cast_sub hle, Nat.cast_mul]; push_cast; ring
    have e2 : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
      rw [Nat.cast_sub hr1n, Nat.cast_one]
    have kc := congrArg (fun n : ℕ => (n : ℚ)) i2
    rw [Nat.cast_mul, e1, e2, Nat.cast_add, Nat.cast_one] at kc
    exact kc
  have hm0 : (m : ℚ) ≠ 0 := by
    have h0 : (0 : ℚ) < m := by exact_mod_cast hm
    linarith
  have hr1 : (r : ℚ) - 1 ≠ 0 := by
    have h2 : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr.two_le
    linarith
  field_simp
  linear_combination key
