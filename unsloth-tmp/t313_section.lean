/-!
# t313 SECTION - MOD-3 ELIMINATION + UNCONDITIONAL D-SPLIT (kernelized).
# All 7 patterns probe-validated FIRST (probe_t313.lean RC=0 zero warnings r2;
# compile_probe_t313_r1.log preserves the one error class: omega abstracts the
# PRODUCT (3*phi-m)*(r-1) as an opaque atom, so hD1 : D = 1 must be REWRITTEN
# into pinned_D_id_2 before omega sees it - rewrite, one_mul, then linear).
# Math: D := 3*phi(m) - m; wall context (r prime, r not-dvd m, r*m+1 = 3*phi(r*m)).
# (1) D = -m (mod 3) always (3*phi = 0 mod 3), so 3 | m => 3 | D => (pinned_D_dvd).2
#     3 | 3*phi+1 => 3 | 1: contradiction. Hence m not= 0 mod 3 - NEW, kills the
#     3 | m sub-branch of the wall surface outright (wall_m_not_dvd_3).
# (2) D odd (pinned_D_odd) + D >= 1 (pinned_three_phi_gt) + D != 3 (wall_D_not3)
#     => UNCONDITIONAL dichotomy D = 1 or D >= 5 (wall_D_split; t312's
#     wall_D_ge_5 needed hd3 : 3 <= D as a hypothesis - now discharged).
# (3) D = 1 => r = m + 2 AND 3*phi(m) = m + 1 AND m = 2 mod 3 (wall_D_eq_1_forces):
#     the rigid TWIN branch (r = m+2 prime, phi(m) = (m+1)/3). Census: zero D = 1
#     for odd m <= 2e8 (t313_census.py); ratio argument (t313_twin_bound.py, exact
#     Fractions): twin branch forces m >= 111,546,435 (odd primorial-8: <= 7
#     distinct odd prime factors => phi/m >= 0.34205 > 1/3 + 1/(3m) for m >= 39).
# (4) D >= 5 => m + 1 = D*(r-1) >= 5*(r-1) (wall_D_ge_5_m_lower, via
#     Nat.mul_le_mul_right; omega only rewrites the shared product atom):
#     m >= 5r - 6 for EVERY wall solution (t312 had this only as a hand note
#     at r >= 557).
# (5) Congruence closure: D % 6 in {1, 5} (wall_D_mod6_cases) and m % 6 in {1, 5}
#     (wall_m_mod6_cases) - the general form of t312's mod36_D_mod6 / slice facts.
# wall_dichotomy is the merge-ready normal form of the wall surface:
#   TWIN branch (D = 1, r = m+2, 3phi = m+1, m = 2 mod 3)
#   OR MAIN branch (D >= 5, m >= 5(r-1)-1, D = 1/5 mod 6, m = 1/5 mod 6).
-/

lemma wall_three_phi_eq_m_add_D (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    3 * m.totient = m + (3 * m.totient - m) := by
  have hgt := pinned_three_phi_gt r m hr hrn heq
  omega

lemma wall_D_dvd_mplus1 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (3 * m.totient - m) ∣ m + 1 :=
  (pinned_D_dvd r m hr hrn heq).1

lemma wall_m_not_dvd_3 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : ¬ 3 ∣ m := by
  intro h3m
  obtain ⟨t, ht⟩ := h3m
  have h3D : 3 ∣ 3 * m.totient - m := ⟨m.totient - t, by omega⟩
  have h3d : 3 ∣ 3 * m.totient + 1 :=
    Nat.dvd_trans h3D (pinned_D_dvd r m hr hrn heq).2
  obtain ⟨k, hk⟩ := h3d
  omega

lemma wall_m_mod3_cases (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : m % 3 = 1 ∨ m % 3 = 2 := by
  have h := wall_m_not_dvd_3 r m hr hrn heq
  have h0 : m % 3 ≠ 0 := by intro hc; apply h; exact ⟨m / 3, by omega⟩
  omega

lemma wall_m_mod6_cases (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hmodd : m % 2 = 1) :
    m % 6 = 1 ∨ m % 6 = 5 := by
  have h3 := wall_m_not_dvd_3 r m hr hrn heq
  have h0 : m % 3 ≠ 0 := by intro hc; apply h3; exact ⟨m / 3, by omega⟩
  omega

lemma wall_D_mod3_eq (m : ℕ) (hle : m ≤ 3 * m.totient) :
    (3 * m.totient - m) % 3 = (3 - m % 3) % 3 := by omega

lemma wall_D_mod6_cases (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hm3 : 3 ≤ m) (hmodd : m % 2 = 1) :
    (3 * m.totient - m) % 6 = 1 ∨ (3 * m.totient - m) % 6 = 5 := by
  have hgt := pinned_three_phi_gt r m hr hrn heq
  have hle : m ≤ 3 * m.totient := by omega
  have h2m : 2 < m := by omega
  have hphi : 2 ∣ m.totient := even_iff_two_dvd.mp (totient_even h2m)
  have hdodd : (3 * m.totient - m) % 2 = 1 := pinned_D_odd m hle hphi hmodd
  have hD3 : (3 * m.totient - m) % 3 ≠ 0 := by
    intro hc
    exact wall_D_not3 r m hr hrn heq ⟨(3 * m.totient - m) / 3, by omega⟩
  omega

lemma wall_D_split (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hm3 : 3 ≤ m) (hmodd : m % 2 = 1) :
    3 * m.totient - m = 1 ∨ 5 ≤ 3 * m.totient - m := by
  have hgt := pinned_three_phi_gt r m hr hrn heq
  have hle : m ≤ 3 * m.totient := by omega
  have h2m : 2 < m := by omega
  have hphi : 2 ∣ m.totient := even_iff_two_dvd.mp (totient_even h2m)
  have hdodd : (3 * m.totient - m) % 2 = 1 := pinned_D_odd m hle hphi hmodd
  have hne : 3 * m.totient - m ≠ 3 := by
    intro hD3
    exact wall_D_not3 r m hr hrn heq ⟨1, by omega⟩
  have hpos : 1 ≤ 3 * m.totient - m := by omega
  omega

lemma wall_D_eq_1_forces (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient)
    (hD1 : 3 * m.totient - m = 1) :
    r = m + 2 ∧ 3 * m.totient = m + 1 ∧ m % 3 = 2 := by
  have i2 := pinned_D_id_2 r m hr hrn heq
  rw [hD1] at i2
  simp only [one_mul] at i2
  have hgt := pinned_three_phi_gt r m hr hrn heq
  have h3phi : 3 * m.totient = m + 1 := by omega
  have hm3 : m % 3 = 2 := by omega
  exact ⟨by omega, h3phi, hm3⟩

lemma wall_D_ge_5_m_lower (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient)
    (hd5 : 5 ≤ 3 * m.totient - m) : m + 1 ≥ 5 * (r - 1) := by
  have i2 := pinned_D_id_2 r m hr hrn heq
  have h := Nat.mul_le_mul_right (r - 1) hd5
  omega

lemma wall_dichotomy (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hm3 : 3 ≤ m) (hmodd : m % 2 = 1) :
    (3 * m.totient - m = 1 ∧ r = m + 2 ∧ 3 * m.totient = m + 1 ∧ m % 3 = 2) ∨
      ((5 ≤ 3 * m.totient - m ∧ m + 1 ≥ 5 * (r - 1)) ∧
        ((3 * m.totient - m) % 6 = 1 ∨ (3 * m.totient - m) % 6 = 5) ∧
        (m % 6 = 1 ∨ m % 6 = 5)) := by
  rcases wall_D_split r m hr hrn heq hm3 hmodd with h1 | h5
  · obtain ⟨hr2, h3phi, hm3'⟩ := wall_D_eq_1_forces r m hr hrn heq h1
    exact Or.inl ⟨h1, hr2, h3phi, hm3'⟩
  · exact Or.inr ⟨⟨h5, wall_D_ge_5_m_lower r m hr hrn heq h5⟩,
      wall_D_mod6_cases r m hr hrn heq hm3 hmodd,
      wall_m_mod6_cases r m hr hrn heq hmodd⟩
