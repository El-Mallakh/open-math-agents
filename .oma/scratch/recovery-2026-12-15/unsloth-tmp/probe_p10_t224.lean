import Mathlib

namespace ProbeT224
open Finset

lemma two_pow_dvd_prod (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ s, 2 ∣ f x) :
    2 ^ s.card ∣ ∏ x ∈ s, f x := by
  classical
  revert h
  refine Finset.induction_on s ?base ?step
  · intro _; simp
  · intro a s ha ih h
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ]
    have h2 : 2 ∣ f a := h a (Finset.mem_insert_self a s)
    have hrest : 2 ^ s.card ∣ ∏ x ∈ s, f x :=
      ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    obtain ⟨j, hj⟩ := h2
    obtain ⟨k, hk⟩ := hrest
    use j * k
    rw [hj, hk]
    ring

lemma phi_eq_prod_pred (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

-- omega CONTEXT HANG (t224 bisect): omega scans ALL local hypotheses; with
-- hj : 5*r+1 = P*j (P = 2^98 literal) in context, omega hangs even when the
-- goal is ground (P8/P9 evidence; P1 with ground P*4 is instant). Fix: derive
-- everything omega-free, confine omega to clean-context helper lemmas.
lemma gate_mod5_case (x : ℕ) (h1 : 1 = (4 * x) % 5) (hx : x < 5) : x = 4 := by
  omega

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

lemma key_full_gate (r j : ℕ) (hr : r < 2^98) (hj : 5 * r + 1 = 2^98 * j) : j = 4 := by
  have hpow : (2 : ℕ) ^ 98 = 316912650057057350374175801344 := by norm_num
  rw [hpow] at hr hj
  have hP5 : (316912650057057350374175801344 : ℕ) % 5 = 4 := by norm_num
  have hL : (5 * r + 1) % 5 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod]
    simp
  have h1 := congrArg (· % 5) hj
  rw [Nat.mul_mod, hP5] at h1
  rw [hL] at h1
  have hmod : j % 5 = 4 := gate_mod5_case (j % 5) h1 (Nat.mod_lt j (by norm_num))
  have hle : j ≤ 4 := gate_size_case r j hr hj
  have H : ∀ (a : ℕ), a % 5 = 4 → a ≤ 4 → a = 4 := by
    intro a ha hb
    omega
  exact H j hmod hle

lemma key_full_final (r : ℕ) (hr : r < 2^98) (hj : 5 * r + 1 = 2^98 * 4) :
    r = 253530120045645880299340641075 := by
  have hpow : (2 : ℕ) ^ 98 = 316912650057057350374175801344 := by norm_num
  rw [hpow] at hr hj
  omega

theorem g2_full_m_mod_2pow98 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m) (hodd : m % 2 = 1)
    (hbig : 96 ≤ m.primeFactors.card) (heq : 12 * m.totient = 5 * m + 1) :
    m % 2^98 = 253530120045645880299340641075 := by
  have h2 : ∀ q ∈ m.primeFactors, 2 ∣ q - 1 := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    rcases hqp.eq_two_or_odd with h2q | h2q
    · exfalso
      have hdm : 2 ∣ m := by
        rw [← h2q]
        exact Nat.dvd_of_mem_primeFactors hq
      rw [Nat.dvd_iff_mod_eq_zero] at hdm
      omega
    · exact Nat.dvd_of_mod_eq_zero (by omega)
  have h3 : 2 ^ m.primeFactors.card ∣ ∏ q ∈ m.primeFactors, (q - 1) :=
    two_pow_dvd_prod m.primeFactors (fun q => q - 1) h2
  have h4 : 2 ^ 96 ∣ ∏ q ∈ m.primeFactors, (q - 1) :=
    Nat.dvd_trans (pow_dvd_pow 2 hbig) h3
  rw [← phi_eq_prod_pred m hm0 hsq] at h4
  obtain ⟨k, hk⟩ := h4
  have h5 : 2 ^ 98 ∣ 5 * m + 1 := by
    refine ⟨3 * k, ?_⟩
    calc 5 * m + 1 = 12 * m.totient := heq.symm
      _ = 12 * (2 ^ 96 * k) := by rw [hk]
      _ = 2 ^ 98 * (3 * k) := by
        rw [show (2 : ℕ) ^ 98 = 2 ^ 96 * 4 by norm_num]
        ring
  have h7 : (5 * m + 1) % 2^98 = 0 := Nat.mod_eq_zero_of_dvd h5
  have e1 : 5 * m + 1 = 2^98 * (5 * (m / 2^98)) + (5 * (m % 2^98) + 1) := by
    have e2 : m = 2^98 * (m / 2^98) + m % 2^98 := (Nat.div_add_mod m (2^98)).symm
    conv_lhs => rw [e2]
    ring
  rw [e1] at h7
  have hz : (2^98 * (5 * (m / 2^98))) % 2^98 = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨5 * (m / 2^98), by ring⟩
  rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h7
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero h7
  have hj4 : j = 4 := key_full_gate (m % 2^98) j (Nat.mod_lt _ (by norm_num)) hj
  rw [hj4] at hj
  exact key_full_final (m % 2^98) (Nat.mod_lt _ (by norm_num)) hj

end ProbeT224
