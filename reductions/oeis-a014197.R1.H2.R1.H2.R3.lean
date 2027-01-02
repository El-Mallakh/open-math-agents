import OMAReductions.R_oeis_a014197_R1_H2_R1
import Mathlib

/-!
# Reduction #3 of step oeis-a014197.R1.H2.R1.H2: SWAP-1 (36 <-> 13) KILLS the
# old Hdouble world entirely; SWAP-2 (4*9*13^2 <-> 2*37*53) kills the first
# layer of the 13-world. The 127/173 gate-primes vanish from the picture.

Credit: @El-Mallakh.

Target: H2 of reduction R1.H2.R1 (@hafidh561, PR #131958): x > 0,
1806^2 | x, 8 never divides x, every switch prime p in
{5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257}
that divides x does so at least squared -> partner y != x with phi(y) = phi(x).
(Carmichael's totient conjecture.)

THE TWO NEW SWAPS (verified on 31k random world-samples in Python, t393,
then kernel-proven here):

* SWAP-1: phi(36) = phi(13) = 12. Under 1806^2 | x (so 36 | x), 8 never | x
  (so 2 never | x/36) and 27 never | x (so 3 never | x/36), the cofactor
  m = x/36 is coprime to 36, hence for 13 never | x:
      y := 13 * (x / 36)
  satisfies phi(y) = 12 * phi(m) = phi(x), y != x. NO condition on
  127/173/43/v_7/gate-primes whatsoever. This CLOSES the old Hdouble world
  (R2's second hypothesis, 127 | x or 173 | x): with 27, 343 both excluded
  the world defers entirely to its 13 | x branch. The 127/173 gate-primes
  were a red herring (t393 desk note).

* SWAP-2: phi(4 * 9 * 13^2) = phi(2 * 37 * 53) = 1872. In the world
  27 never | x, 343 never | x, 13 | x (parent gate then forces 13^2 | x),
  13^3 never | x, 37 never | x, 53 never | x: writing x = 6084 * m with
  6084 = 4 * 9 * 169, the cofactor m is coprime to 6084 AND to 3922 = 2*37*53
  (37, 53 free of x, and 2-free from 8 never | x), hence
      y := 2 * 37 * 53 * m
  is a partner: phi(y) = 1872 * phi(m) = phi(x), y != x since after
  cancelling m, 3922 != 6084. (phi(4*9*13^3) = 24336 != 1872: the boundary
  v_13 >= 3 genuinely needs a new block - t393.)

THE HYPOTHESES (exhaustive by classical case split, wire kernel-proven):
* Hdeep: 27 | x or 343 | x. (Unchanged from R2; still open.)
* Hthirteen: the 13-gated residual: 13 | x (gate forces 13^2 | x) and
  13^3 | x or 37 | x or 53 | x. NEW open step - the parent gate forces
  37^2 | x in the 37-branch, the t387 case-split pattern.
The old Hdouble disappears: SWAP-1 subsumes it.
-/

namespace OMA.R_oeis_a014197_R1_H2_R1_H2_R3

lemma phi4 : Nat.totient 4 = 2 := by decide
lemma phi9 : Nat.totient 9 = 6 := by decide
lemma phi36 : Nat.totient 36 = 12 := by decide
lemma phi13 : Nat.totient 13 = 12 := by decide
lemma phi2 : Nat.totient 2 = 1 := by decide
lemma phi37 : Nat.totient 37 = 36 := by decide
lemma phi53 : Nat.totient 53 = 52 := by decide

/-- phi(169) = 156 = 13 * 12. -/
lemma phi169 : Nat.totient 169 = 156 := by
  rw [show (169 : ℕ) = 13 ^ 2 from by norm_num,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num : 0 < 2),
    show (13 : ℕ) - 1 = 12 from by norm_num]
  norm_num

/-- phi(6084) = phi(4 * 9 * 169) = 2 * 6 * 156 = 1872. -/
lemma phi6084 : Nat.totient 6084 = 1872 := by
  rw [show (6084 : ℕ) = 4 * (9 * 169) from by norm_num,
    Nat.totient_mul (by decide : Nat.Coprime 4 (9 * 169)),
    Nat.totient_mul (by decide : Nat.Coprime 9 169), phi4, phi9, phi169]

/-- phi(3922) = phi(2 * 37 * 53) = 1 * 36 * 52 = 1872. -/
lemma phi3922 : Nat.totient 3922 = 1872 := by
  rw [show (3922 : ℕ) = 2 * (37 * 53) from by norm_num,
    Nat.totient_mul (by decide : Nat.Coprime 2 (37 * 53)),
    Nat.totient_mul (by decide : Nat.Coprime 37 53), phi2, phi37, phi53]

/-- SWAP-1 PARTNER: 36 | x, 8 never | x, 27 never | x, 13 never | x gives
    the partner y = 13 * (x / 36). No 127/173/43 conditions. -/
lemma swap1_partner (x : ℕ) (hx : 0 < x) (hd : 1806 ^ 2 ∣ x) (h8 : ¬ 8 ∣ x)
    (h27 : ¬ 27 ∣ x) (h13 : ¬ 13 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  -- 36 ∣ x since 36 ∣ 1806^2 = 36 * 90601
  have h36d : (36 : ℕ) ∣ 1806 ^ 2 := ⟨90601, by norm_num⟩
  obtain ⟨m, hx36⟩ := h36d.trans hd
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hz | hp
    · exfalso
      rw [hz] at hx36
      norm_num at hx36
      rw [hx36] at hx
      exact Nat.lt_irrefl 0 hx
    · exact hp
  refine ⟨13 * m, by positivity, ?_, ?_⟩
  · intro h
    rw [hx36] at h
    have := (Nat.mul_right_cancel_iff hm0).mp h
    exact absurd this (by norm_num)
  · have h2m : ¬ 2 ∣ m := by
      intro h
      obtain ⟨u, hu⟩ := h
      exact h8 ⟨9 * u, by rw [hx36, hu]; ring⟩
    have h3m : ¬ 3 ∣ m := by
      intro h
      obtain ⟨u, hu⟩ := h
      exact h27 ⟨4 * u, by rw [hx36, hu]; ring⟩
    have h13m : ¬ 13 ∣ m := by
      intro h
      obtain ⟨u, hu⟩ := h
      exact h13 ⟨36 * u, by rw [hx36, hu]; ring⟩
    have c2 : Nat.Coprime 2 m :=
      (by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2m
    have c3 : Nat.Coprime 3 m :=
      (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3m
    have c13 : Nat.Coprime 13 m :=
      (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13m
    have c4 : Nat.Coprime 4 m := c2.pow_left 2
    have c9 : Nat.Coprime 9 m := c3.pow_left 2
    have c36 : Nat.Coprime 36 m := by
      rw [show (36 : ℕ) = 4 * 9 from by norm_num]
      exact Nat.coprime_mul_iff_left.mpr ⟨c4, c9⟩
    calc Nat.totient (13 * m) = Nat.totient 13 * Nat.totient m :=
          Nat.totient_mul c13
      _ = 12 * Nat.totient m := by rw [phi13]
      _ = Nat.totient 36 * Nat.totient m := by rw [phi36]
      _ = Nat.totient (36 * m) := (Nat.totient_mul c36).symm
      _ = Nat.totient x := by rw [hx36]

/-- SWAP-2 PARTNER: 6084 = 4 * 9 * 13^2 ∣ x, 13^3 never | x, 8 never | x,
    27 never | x, 37 never | x, 53 never | x gives the partner
    y = 2 * 37 * 53 * (x / 6084). -/
lemma swap2_partner (x : ℕ) (hx : 0 < x) (hd : 1806 ^ 2 ∣ x) (h8 : ¬ 8 ∣ x)
    (h27 : ¬ 27 ∣ x) (h13sq : 13 ^ 2 ∣ x) (h13cu : ¬ 13 ^ 3 ∣ x)
    (h37 : ¬ 37 ∣ x) (h53 : ¬ 53 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  -- 6084 = 36 * 169 ∣ x : 36 ∣ 1806^2 ∣ x and 169 = 13^2 ∣ x, coprime.
  have h36d : (36 : ℕ) ∣ 1806 ^ 2 := ⟨90601, by norm_num⟩
  have h36x : (36 : ℕ) ∣ x := h36d.trans hd
  have h169x : (169 : ℕ) ∣ x := by
    have e : (13 : ℕ) ^ 2 = 169 := by norm_num
    rw [e] at h13sq
    exact h13sq
  have hc36169 : Nat.Coprime 36 169 := by decide
  have h6084x : (6084 : ℕ) ∣ x :=
    hc36169.mul_dvd_of_dvd_of_dvd h36x h169x
  obtain ⟨m, hxm⟩ := h6084x
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hz | hp
    · exfalso
      rw [hz] at hxm
      norm_num at hxm
      rw [hxm] at hx
      exact Nat.lt_irrefl 0 hx
    · exact hp
  -- cofactor freeness
  have h2m : ¬ 2 ∣ m := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h8 ⟨1521 * u, by rw [hxm, hu]; ring⟩
  have h3m : ¬ 3 ∣ m := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h27 ⟨676 * u, by rw [hxm, hu]; ring⟩
  have h13m : ¬ 13 ∣ m := by
    intro h
    obtain ⟨u, hu⟩ := h
    have : 13 ^ 3 ∣ x := ⟨36 * u, by rw [hxm, hu]; ring⟩
    exact h13cu this
  have h37m : ¬ 37 ∣ m := by
    intro h
    obtain ⟨u, hu⟩ := h
    have : 37 ∣ x := ⟨6084 * u, by rw [hxm, hu]; ring⟩
    exact h37 this
  have h53m : ¬ 53 ∣ m := by
    intro h
    obtain ⟨u, hu⟩ := h
    have : 53 ∣ x := ⟨6084 * u, by rw [hxm, hu]; ring⟩
    exact h53 this
  -- coprimality assembly
  have c2 : Nat.Coprime 2 m :=
    (by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2m
  have c3 : Nat.Coprime 3 m :=
    (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3m
  have c13 : Nat.Coprime 13 m :=
    (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13m
  have c37 : Nat.Coprime 37 m :=
    (by norm_num : Nat.Prime 37).coprime_iff_not_dvd.mpr h37m
  have c53 : Nat.Coprime 53 m :=
    (by norm_num : Nat.Prime 53).coprime_iff_not_dvd.mpr h53m
  have c6084 : Nat.Coprime 6084 m := by
    rw [show (6084 : ℕ) = 4 * (9 * 169) from by norm_num]
    exact Nat.coprime_mul_iff_left.mpr ⟨c2.pow_left 2,
      Nat.coprime_mul_iff_left.mpr ⟨c3.pow_left 2, c13.pow_left 2⟩⟩
  have c3922 : Nat.Coprime 3922 m := by
    rw [show (3922 : ℕ) = 2 * (37 * 53) from by norm_num]
    exact Nat.coprime_mul_iff_left.mpr ⟨c2,
      Nat.coprime_mul_iff_left.mpr ⟨c37, c53⟩⟩
  refine ⟨3922 * m, by positivity, ?_, ?_⟩
  · intro h
    rw [hxm] at h
    have := (Nat.mul_right_cancel_iff hm0).mp h
    exact absurd this (by norm_num)
  · calc Nat.totient (3922 * m) = Nat.totient 3922 * Nat.totient m :=
        Nat.totient_mul c3922
    _ = 1872 * Nat.totient m := by rw [phi3922]
    _ = Nat.totient 6084 * Nat.totient m := by rw [phi6084]
    _ = Nat.totient (6084 * m) := (Nat.totient_mul c6084).symm
    _ = Nat.totient x := by rw [hxm]

/-- Hdeep: the deep world - 27 | x or 343 | x. (Identical statement to R2's;
    unchanged, still open.) -/
def Hdeep : Prop :=
  ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → ¬ 8 ∣ x → 27 ∣ x ∨ 343 ∣ x →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- Hthirteen: the 13-gated residual world. 13 | x (the parent gate then
    forces 13^2 | x in-context), and at least one of the three SWAP-2
    escape-hatches holds: 13^3 | x (new block needed; phi-boundary
    24336 != 1872), 37 | x (gate forces 37^2 | x in-context), or 53 | x
    (53 is not a switch prime, no gate - the genuinely new residue). NEW
    open step; replaces R2's Hdouble, which SWAP-1 has closed. -/
def Hthirteen : Prop :=
  ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → ¬ 8 ∣ x → ¬ 27 ∣ x → ¬ 343 ∣ x →
    (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
      p ∣ x → p ^ 2 ∣ x) →
    13 ∣ x → (13 ^ 3 ∣ x ∨ 37 ∣ x ∨ 53 ∣ x) →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

-- The wire: deep world = Hdeep, 13-gated residual = Hthirteen; everything
-- else dies by SWAP-1 (swap1_partner) or SWAP-2 (swap2_partner). The old
-- Hdouble (127 | x or 173 | x) is GONE: SWAP-1 covers it without touching
-- 127/173 at all. Exhaustive by classical case split.
theorem main : Hdeep → Hthirteen → OMA.R_oeis_a014197_R1_H2_R1.H2 := by
  intro hdeep hthirteen x hx hd h8 hgate
  by_cases h27 : 27 ∣ x
  · exact hdeep x hx hd h8 (Or.inl h27)
  · by_cases h343 : 343 ∣ x
    · exact hdeep x hx hd h8 (Or.inr h343)
    · by_cases h13x : 13 ∣ x
      · have h13sq : 13 ^ 2 ∣ x :=
          hgate 13 (by decide : (13 : ℕ) ∈
            [5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257]) h13x
        by_cases h133 : 13 ^ 3 ∣ x
        · exact hthirteen x hx hd h8 h27 h343 hgate h13x (Or.inl h133)
        · by_cases h37 : 37 ∣ x
          · exact hthirteen x hx hd h8 h27 h343 hgate h13x (Or.inr (Or.inl h37))
          · by_cases h53 : 53 ∣ x
            · exact hthirteen x hx hd h8 h27 h343 hgate h13x (Or.inr (Or.inr h53))
            · exact swap2_partner x hx hd h8 h27 h13sq h133 h37 h53
      · exact swap1_partner x hx hd h8 h27 h13x

end OMA.R_oeis_a014197_R1_H2_R1_H2_R3
