-- probe_t313.lean : t313 pattern validation (mod-3 elimination + D-split).
-- Kit signatures stubbed as axioms per the pattern-probe lesson.
import Mathlib

open Nat

axiom pinned_D_dvd_s (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (3 * m.totient - m) ∣ m + 1 ∧ (3 * m.totient - m) ∣ 3 * m.totient + 1

axiom pinned_D_id_2_s (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (3 * m.totient - m) * (r - 1) = m + 1

axiom pinned_three_phi_gt_s (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : m < 3 * m.totient

axiom pinned_D_odd_s (m : ℕ) (hle : m ≤ 3 * m.totient) (hphi : 2 ∣ m.totient)
    (hmodd : m % 2 = 1) : (3 * m.totient - m) % 2 = 1

axiom wall_D_not3_s (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    ¬ (3 : ℕ) ∣ 3 * m.totient - m

-- P1: 3 never divides m on the wall surface (3|m => 3|D => 3|3phi+1 => 3|1)
lemma p1 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : ¬ 3 ∣ m := by
  intro h3m
  obtain ⟨t, ht⟩ := h3m
  have h3D : 3 ∣ 3 * m.totient - m := ⟨m.totient - t, by omega⟩
  have h3d : 3 ∣ 3 * m.totient + 1 :=
    Nat.dvd_trans h3D (pinned_D_dvd_s r m hr hrn heq).2
  obtain ⟨k, hk⟩ := h3d
  omega

-- P2: m % 3 in {1, 2} (disjunctive omega from ne-zero)
lemma p2 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : m % 3 = 1 ∨ m % 3 = 2 := by
  have h := p1 r m hr hrn heq
  have h0 : m % 3 ≠ 0 := by intro hc; apply h; exact ⟨m / 3, by omega⟩
  omega

-- P3: D % 6 in {1, 5} (odd + D%3 != 0 => disjunctive omega)
lemma p3 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hm3 : 3 ≤ m) (hmodd : m % 2 = 1) :
    (3 * m.totient - m) % 6 = 1 ∨ (3 * m.totient - m) % 6 = 5 := by
  have hgt := pinned_three_phi_gt_s r m hr hrn heq
  have hle : m ≤ 3 * m.totient := by omega
  have h2m : 2 < m := by omega
  have hphi : 2 ∣ m.totient := even_iff_two_dvd.mp (totient_even h2m)
  have hdodd : (3 * m.totient - m) % 2 = 1 := pinned_D_odd_s m hle hphi hmodd
  have hD3 : (3 * m.totient - m) % 3 ≠ 0 := by
    intro hc
    exact wall_D_not3_s r m hr hrn heq ⟨(3 * m.totient - m) / 3, by omega⟩
  omega

-- P4: unconditional split D = 1 or D >= 5
lemma p4 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hm3 : 3 ≤ m) (hmodd : m % 2 = 1) :
    3 * m.totient - m = 1 ∨ 5 ≤ 3 * m.totient - m := by
  have hgt := pinned_three_phi_gt_s r m hr hrn heq
  have hle : m ≤ 3 * m.totient := by omega
  have h2m : 2 < m := by omega
  have hphi : 2 ∣ m.totient := even_iff_two_dvd.mp (totient_even h2m)
  have hdodd : (3 * m.totient - m) % 2 = 1 := pinned_D_odd_s m hle hphi hmodd
  have hne : 3 * m.totient - m ≠ 3 := by
    intro hD3
    exact wall_D_not3_s r m hr hrn heq ⟨1, by omega⟩
  have hpos : 1 ≤ 3 * m.totient - m := by omega
  omega

-- P5: D = 1 forces r = m + 2, 3phi = m + 1, m = 2 mod 3
lemma p5 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient)
    (hD1 : 3 * m.totient - m = 1) :
    r = m + 2 ∧ 3 * m.totient = m + 1 ∧ m % 3 = 2 := by
  -- LESSON (probe r1): omega abstracts the PRODUCT (3phi-m)*(r-1) as an opaque
  -- atom, so hD1 : 3phi-m = 1 cannot be substituted inside it. Rewrite first,
  -- then one_mul, then omega is linear.
  have i2 := pinned_D_id_2_s r m hr hrn heq
  rw [hD1] at i2
  simp only [one_mul] at i2
  have hgt := pinned_three_phi_gt_s r m hr hrn heq
  have h3phi : 3 * m.totient = m + 1 := by omega
  have hm3 : m % 3 = 2 := by omega
  exact ⟨by omega, h3phi, hm3⟩

-- P6: D = -m mod 3 unconditionally (given hle for the Nat subtraction)
lemma p6 (m : ℕ) (hle : m ≤ 3 * m.totient) :
    (3 * m.totient - m) % 3 = (3 - m % 3) % 3 := by omega

-- P7: m + 1 >= 5 * (r - 1) from D >= 5 (NONLINEAR step: mul_le_mul_right,
-- omega only rewrites the shared atom (3*phi - m) * (r - 1))
lemma p7 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient)
    (hd5 : 5 ≤ 3 * m.totient - m) : m + 1 ≥ 5 * (r - 1) := by
  have i2 := pinned_D_id_2_s r m hr hrn heq
  have h := Nat.mul_le_mul_right (r - 1) hd5
  omega
