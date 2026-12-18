/-!
# t311 SECTION - r = 13 SLICE corollaries + UNIFORM phi/m identity (kernelized).
# t310 wall-analysis NEXT item 1. All four proof patterns probe-validated FIRST
# (probe_t311.lean, RC=0 zero warnings, compile_probe_t311_r2.log; kit stubbed
# as axioms there per the pattern-probe lesson). Real kit proofs below via the
# verbatim t290 pinned lemmas (pinned_D_id_1/2).
# Math (exact, t310): D := 3*phi(m) - m; pinned_D_id_1: r*D = 3*phi(m)+1;
# pinned_D_id_2: D*(r-1) = m+1. r = 13 => 13*(3phi - m) = 3phi + 1
#   => 39phi - 13m = 3phi + 1 => 36phi = 13m + 1. Consistency: then
#   D = 3phi - m = (m+1)/12 (pinned_D_id_2 slice), so the r=13 slice forces
#   12 | m+1 - a rigid surface the wall census (t310: D | m+1 kills ALL
#   999,999 candidates) intersects: 12 | m+1 AND D = (m+1)/12 AND 3*phi(m) = m+D.
# Congruences (omega): 36 = 10 mod 13, 10*4 = 40 = 1 mod 13 => phi(m) = 4 mod 13;
# 13*25 = 325 = 1 mod 36 => m = -25 = 11 mod 36.
# Uniform identity over Q (valid for ALL r >= 2 including r = 13): cross-multiplied,
#   3*phi(m)*(r-1) - m*r - 1 = (3*phi(m) - m)*(r-1) - (m+1) = 0   [pinned_D_id_2],
# i.e. phi(m)/m = r/(3(r-1)) + 1/(3*m*(r-1)) = 1/3 + D/(3m). The t310 branch
# windows (phi(m)/m <= 1670/5001 for r > 541) rest on this identity.
# hm : 0 < m is a hypothesis (denominator); the wall context has m >= 1667.
-/

open Nat

lemma slice13_36phi (m : ℕ) (hrn : ¬ (13 : ℕ) ∣ m)
    (heq : 13 * m + 1 = 3 * (13 * m).totient) :
    36 * m.totient = 13 * m + 1 := by
  have i1 := pinned_D_id_1 13 m (by decide) hrn heq
  omega

lemma slice13_D_dvd (m : ℕ) (hrn : ¬ (13 : ℕ) ∣ m)
    (heq : 13 * m + 1 = 3 * (13 * m).totient) :
    (12 : ℕ) ∣ m + 1 := by
  have i2 := pinned_D_id_2 13 m (by decide) hrn heq
  exact ⟨3 * m.totient - m, by omega⟩

lemma slice13_phi_mod13 (m : ℕ) (h : 36 * m.totient = 13 * m + 1) :
    m.totient % 13 = 4 := by omega

lemma slice13_m_mod36 (m : ℕ) (h : 36 * m.totient = 13 * m + 1) :
    m % 36 = 11 := by omega

lemma slice_uniform_identity (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m) (hm : 0 < m)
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
