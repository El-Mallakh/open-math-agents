import Mathlib

namespace T268Scratch

lemma phi_eq_prod_pred (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

lemma core_mod3_cases (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hq3 : q % 3 ≠ 0) (hm3 : m % 3 ≠ 0) :
    (q % 3 = 1 ∧ m % 3 = 2 ∧ 9 ∣ q * m + 1) ∨ (q % 3 = 2 ∧ m % 3 = 1) := by
  have h3 : q * m % 3 = 2 := by
    have hdvd : 3 ∣ q * m + 1 := ⟨m.totient * (q - 1), by
      rw [← heq]
      ring⟩
    obtain ⟨t, ht⟩ := hdvd
    have hmod : (3 * t) % 3 = 0 := Nat.mod_eq_zero_of_dvd ⟨t, rfl⟩
    omega
  have hq1 : q % 3 = 1 ∨ q % 3 = 2 := by omega
  have hm1 : m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hmul : (q % 3) * (m % 3) % 3 = 2 := by
    rw [← Nat.mul_mod]
    exact h3
  rcases hq1 with hqa | hqa <;> rcases hm1 with hma | hma
  · exfalso
    rw [hqa, hma] at hmul
    omega
  · left
    refine ⟨hqa, hma, ?_⟩
    have hq1' : 3 ∣ q - 1 := by
      have hmod : (q - 1) % 3 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero hmod
    obtain ⟨s, hs⟩ := hq1'
    refine ⟨m.totient * s, ?_⟩
    rw [← heq, hs]
    ring
  · right
    exact ⟨hqa, hma⟩
  · exfalso
    rw [hqa, hma] at hmul
    omega

lemma core_caseb_rigidity (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hq2 : q % 3 = 2) (hm1 : m % 3 = 1) (hm0 : m ≠ 0) (hmsq : Squarefree m) :
    (9 ∣ q * m + 1 ↔ 3 ∣ m.totient)
    ∧ (3 ∣ m.totient ↔ ∃ p ∈ m.primeFactors, p % 3 = 1)
    ∧ (¬ 3 ∣ m.totient → m.primeFactors.card % 2 = 0) := by
  have hq1 : ¬ 3 ∣ q - 1 := by
    intro h
    have hmod : (q - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
    have hdiv := Nat.mod_add_div q 3
    omega
  have hnorm : 3 * m.totient * (q - 1) = 3 * (m.totient * (q - 1)) := by ring
  rw [hnorm] at heq
  have hphi : m.totient = ∏ p ∈ m.primeFactors, (p - 1) := phi_eq_prod_pred m hm0 hmsq
  have hprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hmsq
  have hp0 : ∀ p ∈ m.primeFactors, p % 3 ≠ 0 := by
    intro p hp hz
    have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
    have h3m : 3 ∣ m := Nat.dvd_trans h3p (Nat.dvd_of_mem_primeFactors hp)
    have : m % 3 = 0 := Nat.mod_eq_zero_of_dvd h3m
    omega
  have h3sub : ∀ p ∈ m.primeFactors, p % 3 = 1 → 3 ∣ p - 1 := by
    intro p hp hp1
    have hmod : (p - 1) % 3 = 0 := by
      have hdiv := Nat.mod_add_div p 3
      omega
    exact Nat.dvd_of_mod_eq_zero hmod
  constructor
  · constructor
    · intro h9
      obtain ⟨t, ht⟩ := h9
      rw [← heq] at ht
      have hcancel : m.totient * (q - 1) = 3 * t := by omega
      have hdiv : 3 ∣ m.totient * (q - 1) := ⟨t, hcancel⟩
      rcases (Nat.prime_three.dvd_mul.mp hdiv) with h3φ | h3q1
      · exact h3φ
      · exact absurd h3q1 hq1
    · intro h3φ
      obtain ⟨t, ht⟩ := h3φ
      refine ⟨t * (q - 1), ?_⟩
      rw [← heq, ht]
      ring
  · constructor
    · constructor
      · intro h3φ
        by_contra hcon
        have hne1 : ∀ p ∈ m.primeFactors, p % 3 ≠ 1 :=
          fun p hp h1 => hcon ⟨p, hp, h1⟩
        have h2 : ∀ p ∈ m.primeFactors, p % 3 = 2 := by
          intro p hp
          have hne0 := hp0 p hp
          have hne1' := hne1 p hp
          omega
        have hφ3 : m.totient % 3 = 1 := by
          rw [hphi, Finset.prod_nat_mod]
          rw [Finset.prod_congr rfl (fun p hp => show (p - 1) % 3 = 1 from by
            have := h2 p hp
            have hdiv := Nat.mod_add_div p 3
            omega)]
          rw [Finset.prod_const_one]
          norm_num
        have hnd : ¬ 3 ∣ m.totient := by
          intro h
          have : m.totient % 3 = 0 := Nat.mod_eq_zero_of_dvd h
          omega
        exact hnd h3φ
      · intro hex
        obtain ⟨p, hp, hp1⟩ := hex
        have h3p1 : 3 ∣ p - 1 := h3sub p hp hp1
        rw [hphi]
        exact Nat.dvd_trans h3p1 (Finset.dvd_prod_of_mem _ hp)
    · intro h3φ
      by_contra hodd
      have hcard1 : m.primeFactors.card % 2 = 1 := by omega
      have h2 : ∀ p ∈ m.primeFactors, p % 3 = 2 := by
        intro p hp
        have hne0 := hp0 p hp
        have hne1 : p % 3 ≠ 1 := by
          intro h1
          have h3p1 : 3 ∣ p - 1 := h3sub p hp h1
          have : 3 ∣ m.totient := by
            rw [hphi]
            exact Nat.dvd_trans h3p1 (Finset.dvd_prod_of_mem _ hp)
          exact h3φ this
        omega
      have hmpow : m % 3 = (2 : ℕ) ^ m.primeFactors.card % 3 := by
        have h1 : (∏ p ∈ m.primeFactors, p) % 3
            = (2 : ℕ) ^ m.primeFactors.card % 3 := by
          rw [Finset.prod_nat_mod,
            Finset.prod_congr rfl (fun p hp => h2 p hp), Finset.prod_const]
        rwa [hprod] at h1
      have hpow2 : (2 : ℕ) ^ m.primeFactors.card % 3 = 2 := by
        have h4 : ∀ t : ℕ, (4 : ℕ) ^ t % 3 = 1 := by
          intro t
          induction t with
          | zero => norm_num
          | succ t ih =>
              rw [pow_succ', Nat.mul_mod, ih]
        obtain ⟨t, ht⟩ : ∃ t, m.primeFactors.card = 2 * t + 1 :=
          ⟨m.primeFactors.card / 2, by
            have := Nat.mod_add_div m.primeFactors.card 2
            omega⟩
        rw [ht, pow_succ']
        have h22 : (2 : ℕ) ^ (2 * t) = 4 ^ t := by
          rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
        rw [h22, Nat.mul_mod, h4]
      omega

lemma core_d_coprime (d m : ℕ) (hdpos : 0 < d) (hid1 : d ∣ m + 1)
    (hphi : m.totient ∣ m + d) : Nat.Coprime d m.totient := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hg1 : Nat.gcd d m.totient ∣ d := Nat.gcd_dvd_left d m.totient
  have hg2 : Nat.gcd d m.totient ∣ m.totient := Nat.gcd_dvd_right d m.totient
  have hm1 : Nat.gcd d m.totient ∣ m + 1 := Nat.dvd_trans hg1 hid1
  have hmd : Nat.gcd d m.totient ∣ m + d := Nat.dvd_trans hg2 hphi
  have heq : m + d = m + 1 + (d - 1) := by omega
  rw [heq] at hmd
  have hd1 : Nat.gcd d m.totient ∣ d - 1 := (Nat.dvd_add_iff_right hm1).mpr hmd
  have hg1' : Nat.gcd d m.totient ∣ d - 1 + 1 := by
    have hde : d - 1 + 1 = d := by omega
    rw [hde]
    exact hg1
  have h1 : Nat.gcd d m.totient ∣ 1 := (Nat.dvd_add_iff_right hd1).mpr hg1'
  exact Nat.dvd_one.mp h1

lemma core_reentry_congruences (m r d : ℕ) (hr : r ∈ m.primeFactors)
    (hmsq : Squarefree m) (heq : 3 * m.totient = m + d) :
    (r - 1) ∣ (m / r + d) ∧ r ∣ (3 * (m / r).totient + d) := by
  have hrpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrm : r ∣ m := Nat.dvd_of_mem_primeFactors hr
  have hr2 : 2 ≤ r := hrpr.two_le
  have hnd : ¬ r ∣ m / r := by
    intro h
    obtain ⟨t, ht⟩ := h
    have h1 : m = r * (m / r) := (Nat.mul_div_cancel' hrm).symm
    have hpp : r * r ∣ m := ⟨t, by rw [h1, ht]; ring⟩
    have hu := hmsq r hpp
    rw [Nat.isUnit_iff] at hu
    omega
  have hcr : Nat.Coprime r (m / r) := (hrpr.coprime_iff_not_dvd).mpr hnd
  have hphi : m.totient = (r - 1) * (m / r).totient := by
    have h1 : r * (m / r) = m := Nat.mul_div_cancel' hrm
    have h2 : (r * (m / r)).totient = m.totient := by rw [h1]
    rw [← h2, Nat.totient_mul hcr, Nat.totient_prime hrpr]
  constructor
  · have h1 : (r - 1) ∣ m + d := by
      refine ⟨3 * (m / r).totient, ?_⟩
      rw [← heq, hphi]
      ring
    have key : (r - 1) * (m / r) + (m / r) = m := by
      have h1 : r * (m / r) = m := Nat.mul_div_cancel' hrm
      have hr1 : (r - 1) + 1 = r := by omega
      have h2 : ((r - 1) + 1) * (m / r) = (r - 1) * (m / r) + (m / r) := by
        rw [add_mul, one_mul]
      rw [hr1] at h2
      omega
    have h2 : m + d = (r - 1) * (m / r) + (m / r + d) := by omega
    rw [h2] at h1
    have h3 : (r - 1) ∣ (r - 1) * (m / r) := ⟨m / r, rfl⟩
    exact (Nat.dvd_add_iff_right h3).mpr h1
  · have hphi' : 3 * (r - 1) * (m / r).totient = m + d := by
      have hrw : 3 * (r - 1) * (m / r).totient = 3 * ((r - 1) * (m / r).totient) := by ring
      rw [hrw, ← hphi]
      exact heq
    have h1 : m + (3 * (m / r).totient + d) = 3 * r * (m / r).totient := by
      have hr1 : (r - 1) + 1 = r := by omega
      have h3 : 3 * ((r - 1) + 1) * (m / r).totient
          = 3 * (r - 1) * (m / r).totient + 3 * (m / r).totient := by ring
      rw [hr1] at h3
      omega
    have h2 : r ∣ m + (3 * (m / r).totient + d) := by
      rw [h1]
      exact ⟨3 * (m / r).totient, by ring⟩
    exact (Nat.dvd_add_iff_right hrm).mpr h2

lemma core_nine_or_even (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hq3 : q % 3 ≠ 0) (hm3 : m % 3 ≠ 0) (hm0 : m ≠ 0) (hmsq : Squarefree m) :
    9 ∣ q * m + 1 ∨ m.primeFactors.card % 2 = 0 := by
  rcases core_mod3_cases m q heq hq3 hm3 with ⟨hq1, hm2, h9⟩ | ⟨hq2, hm1⟩
  · exact Or.inl h9
  · have hb := core_caseb_rigidity m q heq hq2 hm1 hm0 hmsq
    by_cases h3φ : 3 ∣ m.totient
    · exact Or.inl (hb.1.mpr h3φ)
    · exact Or.inr (hb.2.2 h3φ)

end T268Scratch
