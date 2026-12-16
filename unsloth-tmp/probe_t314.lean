-- probe_t314.lean - PATTERN PROBE for the t314 section (r=547 hmut exclusion
-- + 541->557 bridge + branch-window n >= 10^6 facts + coverage corollaries).
-- Kit signatures stubbed as AXIOMS (skill lesson). r1 log preserved
-- (compile_probe_t314_r1.log, 3 classes: decide-recursion x14 on the P2b
-- variant - dropped; Nat.prime_eq_two_or_odd unknown constant - the real name
-- is Nat.Prime.eq_two_or_odd via dot notation; rcases cascade downstream
-- noise; push_neg DEPRECATED - replaced by omega-derived bound for the
-- zero-warning section). r2 = this file.

import Mathlib

-- ==== kit stubs (real proofs live in the merged wall file) ====
axiom pinned_D_id_2 (r m : Nat) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (3 * m.totient - m) * (r - 1) = m + 1

axiom wall_m_not_dvd_3 (r m : Nat) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : ¬ 3 ∣ m

-- ==== P1: r=547 excluded by hmut (547 = 42*13+1 ≡ 1 mod 13) ====
lemma wall_r_ne_547 (n r : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ a ∈ n.primeFactors, ∀ b ∈ n.primeFactors, b % a ≠ 1)
    (hrF : r ∈ n.primeFactors) : r ≠ 547 := by
  intro h
  subst h
  exact hmut 13 h13 547 hrF (by decide)

-- ==== P2: bridge via interval_cases + norm_num (decide variant DROPPED:
-- r1 hit maximum recursion depth x14 - the banked 3-digit-compositeness
-- lesson; push_neg replaced by omega-derived bound: zero warnings) ====
lemma wall_r547_bridge (r : ℕ) (hr : r.Prime) (h541 : 541 < r) (hne : r ≠ 547) :
    557 ≤ r := by
  by_contra h
  have hle : r ≤ 556 := by omega
  interval_cases r
  all_goals first
    | exact hne rfl
    | exact absurd hr (by norm_num)

-- ==== P3: assembly - the t310 "r >= 557 since 547 excluded by L1" note, kernelized ====
lemma wall_r_ge_557 (n r : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ a ∈ n.primeFactors, ∀ b ∈ n.primeFactors, b % a ≠ 1)
    (hrF : r ∈ n.primeFactors) (hr : r.Prime) (h541 : 541 < r) : 557 ≤ r :=
  wall_r547_bridge r hr h541 (wall_r_ne_547 n r h13 hmut hrF)

-- ==== P4: MAIN branch m lower bound (feeds off kernel wall_D_ge_5_m_lower) ====
lemma wall_main_m_ge_2779 (r m : ℕ) (hr557 : 557 ≤ r) (hlow : m + 1 ≥ 5 * (r - 1)) :
    2779 ≤ m := by
  omega

-- ==== P5: MAIN branch n >= 10^6 (mass_upper numerator condition, exact margin
-- 1,547,903 - 1,000,000 = 547,903; t314_product_bound.json) ====
lemma wall_main_n_ge_million (r m : ℕ) (hr557 : 557 ≤ r) (hm : 2779 ≤ m) :
    1000000 ≤ r * m :=
  le_trans (by norm_num : 1000000 ≤ 557 * 2779) (Nat.mul_le_mul hr557 hm)

-- ==== P6: TWIN branch n >= 10^6 (m >= 111,546,435 from t313 exact Fractions) ====
lemma wall_twin_n_ge_million (m : ℕ) (hm : 111546435 ≤ m) :
    1000000 ≤ (m + 2) * m := by
  have h1 : 111546437 ≤ m + 2 := by omega
  exact le_trans (by norm_num : 1000000 ≤ 111546437 * 111546435) (Nat.mul_le_mul h1 hm)

-- ==== P7: coverage fact (a1): m odd in the MAIN branch (2 ∤ n = r*m) ====
lemma wall_main_m_odd (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hr557 : 557 ≤ r) : m % 2 = 1 := by
  have i2 := pinned_D_id_2 r m hr hrn heq
  have hro : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with h2' | hodd
    · omega
    · exact hodd
  have hd2 : 2 ∣ r - 1 := by omega
  have h2prod : 2 ∣ (3 * m.totient - m) * (r - 1) := hd2.mul_left _
  rw [i2] at h2prod
  omega

-- ==== P8: coverage fact (a2): 3 ∤ r*m (NO side condition - r2 linter exposed
-- hr557 unused: omega kills 3 = r via heq mod 3 alone: r = 3 => 3m+1 = 3phi =>
-- 1 = 0 mod 3. Dropped the binder => stronger lemma, zero warnings.) ====
lemma wall_main_prod_not_dvd_3 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : ¬ 3 ∣ r * m := by
  intro h
  have h3m : ¬ 3 ∣ m := wall_m_not_dvd_3 r m hr hrn heq
  have h3r : ¬ 3 ∣ r := by
    intro h3r
    have := (Nat.dvd_prime hr).mp h3r
    omega
  rcases (Nat.prime_three.dvd_mul).mp h with h3r' | h3m'
  · exact h3r h3r'
  · exact h3m h3m'

-- axiom profile (evidence): P7/P8 show the two stub axioms; the merged
-- section replaces them with the real kit proofs.
#print axioms wall_r_ne_547
#print axioms wall_r547_bridge
#print axioms wall_r_ge_557
#print axioms wall_main_m_ge_2779
#print axioms wall_main_n_ge_million
#print axioms wall_twin_n_ge_million
#print axioms wall_main_m_odd
#print axioms wall_main_prod_not_dvd_3
