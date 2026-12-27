import Mathlib

-- r14_mod4_probe_t91.lean - R14 pattern probe (mod-4 product-parity layer).
-- New content of R14:
--  (1) mod4_of_all3_even: all prime factors 3 mod 4 + even card -> m = 1 mod 4
--      (the KILL engine; pattern = card_even_r13 template with 9 = 1 [MOD 4])
--  (2) the t-odd kill shape from hg1 (m % 96 = 19 -> m % 4 = 3)
--  (3) the fused t%18 pins for the strengthened children.

lemma mod4_of_all3_even_probe (m : ℕ) (hsq : Squarefree m)
    (hcard : m.primeFactors.card % 2 = 0)
    (hall : ∀ q ∈ m.primeFactors, q % 4 = 3) : m % 4 = 1 := by
  have hpm : ∏ p ∈ m.primeFactors, p = m :=
    Nat.prod_primeFactors_of_squarefree hsq
  have hme : (∏ p ∈ m.primeFactors, p) ≡
      (∏ _x ∈ m.primeFactors, (3:ℕ)) [MOD 4] :=
    Nat.ModEq.prod (fun q hq => by
      have h := hall q hq
      show q % 4 = 3 % 4
      omega)
  rw [Finset.prod_const, hpm] at hme
  have h2 : m % 4 = (3 ^ m.primeFactors.card) % 4 := hme
  obtain ⟨k, hk⟩ : ∃ k, m.primeFactors.card = 2 * k := by
    exact ⟨m.primeFactors.card / 2, by omega⟩
  have hpow : (3:ℕ) ^ (2 * k) % 4 = 1 := by
    have e : (3:ℕ) ^ (2 * k) = 9 ^ k := by
      rw [Nat.pow_mul]
    rw [e]
    -- t91 lesson: ModEq.pow gives `9^k ≡ 1^k`, NOT `≡ 1`; normalize with
    -- one_pow before reading off the residue (r1 type error class).
    have h9 : (9:ℕ) ≡ 1 [MOD 4] := by native_decide
    have h' : (9:ℕ) ^ k ≡ 1 [MOD 4] := by
      have hh := h9.pow k
      rwa [one_pow] at hh
    have : (9:ℕ) ^ k % 4 = 1 % 4 := h'
    omega
  rw [hk] at h2
  omega

-- (2) the t-odd kill shape
lemma t_odd_dead_probe (m t : ℕ) (hg1 : m % 96 = 19) (hsq : Squarefree m)
    (hstr : t % 2 = 1 →
      m.primeFactors.card = 96 ∧ ∀ q ∈ m.primeFactors, q % 4 = 3) :
    t % 2 = 1 → False := by
  intro ht
  obtain ⟨hc, hall⟩ := hstr ht
  have hm4 : m % 4 = 1 := mod4_of_all3_even_probe m hsq (by omega) hall
  have hm4' : m % 4 = 3 := by omega
  omega

-- (3) fused pins
lemma fuse_A2_even_r14 (t : ℕ) (h9 : t % 9 = 7) (he : t % 2 = 0) :
    t % 18 = 16 := by omega
lemma fuse_B_even_r14 (t : ℕ) (h9 : t % 9 = 1) (he : t % 2 = 0) :
    t % 18 = 10 := by omega

#check @mod4_of_all3_even_probe
#check @t_odd_dead_probe
