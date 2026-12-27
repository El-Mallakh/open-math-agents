import Mathlib

/-! probe t92 (R15): refined support layer + the 2-adic phi pin.
    P1/P2: A' mod-60 support + witness refine (omega on nested moduli).
    P3: case-B mod-20 witness refine. P4: phi % 2^98 = 2^97 pin from
    12 phi = 5m+1 = 2^98 (5t+4), t = 2 mod 4, 3 | 5t+4. P5: 5-free-phi
    support (q % 5 in {2,3,4}) via the squarefree Euler product. -/

namespace ProbeR15T92

-- P1: A' witness refine: odd + 1 mod 4 + mod-15 support -> mod 60
lemma witness_mod60_probe (q : ℕ) (hodd : q % 2 = 1) (h4 : q % 4 = 1)
    (h15 : q % 15 = 2 ∨ q % 15 = 8 ∨ q % 15 = 14) :
    q % 60 = 17 ∨ q % 60 = 29 ∨ q % 60 = 53 := by omega

-- P2: global A' support refine
lemma support_mod60_probe (q : ℕ) (hodd : q % 2 = 1)
    (h15 : q % 15 = 2 ∨ q % 15 = 8 ∨ q % 15 = 14) :
    q % 60 = 17 ∨ q % 60 = 23 ∨ q % 60 = 29 ∨ q % 60 = 47 ∨
    q % 60 = 53 ∨ q % 60 = 59 := by omega

-- P3: case-B witness refine: odd + 1 mod 4 + 5-free -> mod 20
lemma witness_mod20_probe (q : ℕ) (hodd : q % 2 = 1) (h4 : q % 4 = 1)
    (h5 : q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4) :
    q % 20 = 9 ∨ q % 20 = 13 ∨ q % 20 = 17 := by omega

-- P4: the 2-adic phi pin. Inputs: equation, decomposition,
-- t = 2 mod 4, and 3 | 5t+4 (t = 7 or 1 mod 9 both give it).
lemma phi_v2_pin_probe (m t : ℕ) (heqm : 12 * m.totient = 5 * m + 1)
    (hdec : m = 2 ^ 98 * t + (2 ^ 100 - 1) / 5) (ht4 : t % 4 = 2)
    (h3s : (5 * t + 4) % 3 = 0) : m.totient % 2 ^ 98 = 2 ^ 97 := by
  have hkey : 12 * m.totient = 2 ^ 98 * (5 * t + 4) := by
    rw [hdec] at heqm
    omega
  have hso : (5 * t + 4) / 2 % 2 = 1 := by omega
  have hs3 : (5 * t + 4) / 2 % 3 = 0 := by omega
  obtain ⟨u, hu⟩ : ∃ u, (5 * t + 4) / 2 = 3 * u :=
    ⟨(5 * t + 4) / 2 / 3, by omega⟩
  have hu_odd : u % 2 = 1 := by omega
  have h3phi : 3 * m.totient = 2 ^ 97 * ((5 * t + 4) / 2) := by omega
  have hphi : m.totient = 2 ^ 97 * u := by omega
  omega

-- P5: 5-free-phi support. Squarefree Euler product + factor oddness.
lemma phi_eq_prod_pred_probe (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

lemma support_mod5_probe (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (hm2 : m % 2 = 1) (hphi5 : m.totient % 5 = 3) (h5m : ¬ 5 ∣ m)
    (q : ℕ) (hq : q ∈ m.primeFactors) :
    q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by
  have hphi : m.totient = ∏ p ∈ m.primeFactors, (p - 1) :=
    phi_eq_prod_pred_probe m hm0 hsq
  have hne0 : q % 5 ≠ 0 := by
    intro h
    have h5 : 5 ∣ q := Nat.dvd_of_mod_eq_zero h
    rcases (Finset.mem_primeFactors.mp hq) with ⟨_, hdvd, _⟩
    exact h5m (dvd_trans h5 hdvd)
  have hne1 : q % 5 ≠ 1 := by
    intro h
    have h5 : 5 ∣ q - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h5' : 5 ∣ ∏ p ∈ m.primeFactors, (p - 1) :=
      Finset.dvd_prod_of_mem (fun p => p - 1) hq
    have h5phi : 5 ∣ m.totient := by rw [hphi]; exact h5'
    omega
  have hlt : q % 5 < 5 := Nat.mod_lt q (by norm_num)
  omega

lemma factor_odd_probe (m : ℕ) (hm2 : m % 2 = 1) (q : ℕ)
    (hq : q ∈ m.primeFactors) : q % 2 = 1 := by
  rcases (Finset.mem_primeFactors.mp hq) with ⟨hp, hdvd, _⟩
  rcases hp.eq_two_or_odd with h | h
  · exfalso
    have h2 : 2 ∣ m := by rw [← h]; exact hdvd
    omega
  · exact h

end ProbeR15T92
