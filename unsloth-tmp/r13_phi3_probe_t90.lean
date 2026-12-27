import Mathlib

-- r13_phi3_probe_t90.lean - R13 pattern probe (Mathlib probe; needs ModEq API).
-- New content of R13:
--  (1) phi_mod3_struct: case-A structure (all prime factors 2 mod 3) forces
--      phi(m) = 1 mod 3 (product of (q-1) factors, each 1 mod 3).
--  (2) phi_mod3_eq_A1/A2/B: the equation 12*phi = 5m+1 forces phi % 3 =
--      2 / 1 / 0 in the m % 9 = 1 / 4 / 7 branches.
--  (3) caseA1_dead: (1) contradicts (2) at m % 9 = 1 -> FALSE. THE KILL.
--  (4) card_even: m % 3 = 1 with all factors 2 mod 3 forces even card
--      (m = prod factors = 2^card mod 3).
namespace ProbeR13T90

lemma phi_eq_prod_pred_probe (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

lemma phi_mod3_struct_probe (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (hst : ∀ p ∈ m.primeFactors, p % 3 = 2) : m.totient % 3 = 1 := by
  have hphi : m.totient = ∏ p ∈ m.primeFactors, (p - 1) :=
    phi_eq_prod_pred_probe m hm0 hsq
  rw [hphi]
  have hme : (∏ p ∈ m.primeFactors, (p - 1)) ≡ 1 [MOD 3] :=
    Nat.ModEq.prod_one (fun p hp => by
      have h := hst p hp
      show (p - 1) % 3 = 1 % 3
      omega)
  exact hme

lemma phi_mod3_eq_A1_probe (m : ℕ) (heqm : 12 * m.totient = 5 * m + 1)
    (hm9 : m % 9 = 1) : m.totient % 3 = 2 := by
  omega  -- t90 fix: rw-order lesson - norm_num/mul_mod eats the `m % 9`
         -- pattern; omega takes heqm+hm9 directly (t treated as atom)

lemma phi_mod3_eq_A2_probe (m : ℕ) (heqm : 12 * m.totient = 5 * m + 1)
    (hm9 : m % 9 = 4) : m.totient % 3 = 1 := by
  omega  -- t90 fix (see A1)

lemma phi_mod3_eq_B_probe (m : ℕ) (heqm : 12 * m.totient = 5 * m + 1)
    (hm9 : m % 9 = 7) : m.totient % 3 = 0 := by
  omega  -- t90 fix (see A1)

lemma caseA1_dead_probe (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heqm : 12 * m.totient = 5 * m + 1) (hm9 : m % 9 = 1)
    (hst : ∀ p ∈ m.primeFactors, p % 3 = 2) : False := by
  have h1 := phi_mod3_struct_probe m hm0 hsq hst
  have h2 := phi_mod3_eq_A1_probe m heqm hm9
  omega

lemma card_even_probe (m : ℕ) (hsq : Squarefree m)
    (hst : ∀ p ∈ m.primeFactors, p % 3 = 2) (hm3 : m % 3 = 1) :
    m.primeFactors.card % 2 = 0 := by
  have hpm : ∏ p ∈ m.primeFactors, p = m :=
    Nat.prod_primeFactors_of_squarefree hsq
  have hme : (∏ p ∈ m.primeFactors, p) ≡ (∏ _x ∈ m.primeFactors, (2:ℕ)) [MOD 3] :=
    Nat.ModEq.prod (fun p hp => by
      have h := hst p hp
      show p % 3 = 2 % 3
      omega)
  rw [Finset.prod_const, hpm] at hme
  have h2 : m % 3 = (2 ^ m.primeFactors.card) % 3 := hme
  rw [hm3] at h2
  by_contra hodd
  have hodd' : m.primeFactors.card % 2 = 1 := by omega
  obtain ⟨k, hk⟩ : ∃ k, m.primeFactors.card = 2 * k + 1 :=
    ⟨m.primeFactors.card / 2, by omega⟩
  have hpow : (2:ℕ) ^ (2 * k + 1) % 3 = 2 := by
    have h4 : (4:ℕ) ≡ 1 [MOD 3] := by decide
    have h4k : (4:ℕ) ^ k ≡ 1 [MOD 3] := by simpa using h4.pow k
    have h2k : (4:ℕ) ^ k * 2 ≡ 1 * 2 [MOD 3] := h4k.mul_right 2
    have e : (2:ℕ) ^ (2 * k + 1) = 4 ^ k * 2 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [e]
    exact h2k
  rw [hk] at h2
  omega

end ProbeR13T90
