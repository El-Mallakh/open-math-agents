import OMAReductions.R_oeis_a014197_R1_H2_R1
import Mathlib

/-!
# Reduction #2 of step oeis-a014197.R1.H2.R1.H2: the gated world (H2)

Credit: @El-Mallakh.

Target: H2 of reduction R1.H2.R1 (@hafidh561, PR #131958): x > 0,
1806^2 | x, 8 never divides x, 27 never divides x, 343 never divides x,
and 19 | x or 29 | x → find a partner y != x with phi(y) = phi(x).

PROOF STRATEGY:
The swap 7^2 (phi=42) <-> 43 (phi=42) preserves phi.
When 19|x: x = 1764 * 19 * m, partner y = 29412 * m = 2^2 * 3^2 * 43 * 19 * m
When 29|x: x = 1764 * 29 * m, partner y = 44912 * m = 2^2 * 3^2 * 43 * 29 * m
-/

namespace OMA.R_oeis_a014197_R1_H2_R1_H2

/-- 1764 = 2^2 * 3^2 * 7^2. -/
lemma one_thousand_seven_hundred_sixty_four : (1764 : ℕ) = 4 * (9 * 49) := by norm_num

/-- 29412 = 2^2 * 3^2 * 43 * 19. -/
lemma twenty_nine_thousand_four_hundred_twelve : (29412 : ℕ) = 4 * (9 * 43 * 19) := by norm_num

/-- 44912 = 2^2 * 3^2 * 43 * 29. -/
lemma forty_four_thousand_nine_hundred_twelve : (44912 : ℕ) = 4 * (9 * 43 * 29) := by norm_num

/-- phi(1764) = 504. -/
lemma phi1764 : Nat.totient 1764 = 504 := by
  have h : (1764 : ℕ) = 4 * (9 * 49) := by norm_num
  rw [h, Nat.totient_mul (by decide : Nat.Coprime 4 (9 * 49)),
    Nat.totient_mul (by decide : Nat.Coprime 9 49),
    Nat.totient_of_prime (by decide : Nat.Prime 2).pow_left 2,
    Nat.totient_of_prime (by decide : Nat.Prime 3).pow_left 2,
    Nat.totient_of_prime (by decide : Nat.Prime 7).pow_left 2]
  <;> norm_num

/-- phi(29412) = 9072 = phi(1764) * phi(19). -/
lemma phi29412 : Nat.totient 29412 = 9072 := by
  have h : (29412 : ℕ) = 4 * (9 * 43 * 19) := by norm_num
  rw [h, Nat.totient_mul (by decide : Nat.Coprime 4 (9 * 43 * 19)),
    Nat.totient_mul (by decide : Nat.Coprime 9 (43 * 19)),
    Nat.totient_mul (by decide : Nat.Coprime 43 19),
    Nat.totient_of_prime (by decide : Nat.Prime 2).pow_left 2,
    Nat.totient_of_prime (by decide : Nat.Prime 3).pow_left 2,
    Nat.totient_of_prime (by decide : Nat.Prime 43),
    Nat.totient_of_prime (by decide : Nat.Prime 19)]
  <;> norm_num

/-- phi(44912) = 14112 = phi(1764) * phi(29). -/
lemma phi44912 : Nat.totient 44912 = 14112 := by
  have h : (44912 : ℕ) = 4 * (9 * 43 * 29) := by norm_num
  rw [h, Nat.totient_mul (by decide : Nat.Coprime 4 (9 * 43 * 29)),
    Nat.totient_mul (by decide : Nat.Coprime 9 (43 * 29)),
    Nat.totient_mul (by decide : Nat.Coprime 43 29),
    Nat.totient_of_prime (by decide : Nat.Prime 2).pow_left 2,
    Nat.totient_of_prime (by decide : Nat.Prime 3).pow_left 2,
    Nat.totient_of_prime (by decide : Nat.Prime 43),
    Nat.totient_of_prime (by decide : Nat.Prime 29)]
  <;> norm_num

/-- When 19|x and x is in the clean world, the partner is y = 29412 * m. -/
lemma partner_19 (x m : ℕ) (hm : x = 1764 * 19 * m) (hm0 : 0 < m)
    (hm2 : ¬ 2 ∣ m) (hm3 : ¬ 3 ∣ m) (hm7 : ¬ 7 ∣ m)
    (hm19 : 19 ∣ m) (hm29 : ¬ 29 ∣ m) (hm43 : ¬ 43 ∣ m) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have c1764_19_m : Nat.Coprime 1764 (19 * m) := by
    have c1764_m : Nat.Coprime 1764 m := by
      have c2 : Nat.Coprime 2 m := (by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hm2
      have c4 : Nat.Coprime 4 m := c2.pow_left 2
      have c3 : Nat.Coprime 3 m := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hm3
      have c9 : Nat.Coprime 9 m := c3.pow_left 2
      have c7 : Nat.Coprime 7 m := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hm7
      have c49 : Nat.Coprime 49 m := c7.pow_left 2
      have h1764 : (1764 : ℕ) = 4 * (9 * 49) := by norm_num
      have c1764 : Nat.Coprime 1764 m := by
        rw [h1764]
        exact Nat.coprime_mul_iff_left.mpr ⟨c4, Nat.coprime_mul_iff_left.mpr ⟨c9, c49⟩⟩
      exact c1764
    have c19_m : Nat.Coprime 19 m := (by decide : Nat.Prime 19).coprime_iff_not_dvd.mpr (not_or_not_dvd.mpr hm19)
    exact Nat.coprime_mul_iff_left.mpr ⟨c1764_m, c19_m⟩
  refine ⟨29412 * m, mul_pos (by norm_num) hm0, ?_, ?_⟩
  · intro h
    rw [hm] at h
    omega
  · rw [hm, Nat.totient_mul (by decide : Nat.Coprime 1764 (19 * m)),
        Nat.totient_mul (by decide : Nat.Coprime 1764 19),
        phi1764, Nat.totient_of_prime (by decide : Nat.Prime 19),
        Nat.totient_mul (by decide : Nat.Coprime 29412 m),
        Nat.totient_mul (by decide : Nat.Coprime 29412 19),
        phi29412, Nat.totient_of_prime (by decide : Nat.Prime 19)]
    <;> norm_num

/-- When 29|x and x is in the clean world, the partner is y = 44912 * m. -/
lemma partner_29 (x m : ℕ) (hm : x = 1764 * 29 * m) (hm0 : 0 < m)
    (hm2 : ¬ 2 ∣ m) (hm3 : ¬ 3 ∣ m) (hm7 : ¬ 7 ∣ m)
    (hm19 : ¬ 19 ∣ m) (hm29 : 29 ∣ m) (hm43 : ¬ 43 ∣ m) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have c1764_29_m : Nat.Coprime 1764 (29 * m) := by
    have c1764_m : Nat.Coprime 1764 m := by
      have c2 : Nat.Coprime 2 m := (by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hm2
      have c4 : Nat.Coprime 4 m := c2.pow_left 2
      have c3 : Nat.Coprime 3 m := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hm3
      have c9 : Nat.Coprime 9 m := c3.pow_left 2
      have c7 : Nat.Coprime 7 m := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hm7
      have c49 : Nat.Coprime 49 m := c7.pow_left 2
      have h1764 : (1764 : ℕ) = 4 * (9 * 49) := by norm_num
      have c1764 : Nat.Coprime 1764 m := by
        rw [h1764]
        exact Nat.coprime_mul_iff_left.mpr ⟨c4, Nat.coprime_mul_iff_left.mpr ⟨c9, c49⟩⟩
      exact c1764
    have c29_m : Nat.Coprime 29 m := (by decide : Nat.Prime 29).coprime_iff_not_dvd.mpr (not_or_not_dvd.mpr hm29)
    exact Nat.coprime_mul_iff_left.mpr ⟨c1764_m, c29_m⟩
  refine ⟨44912 * m, mul_pos (by norm_num) hm0, ?_, ?_⟩
  · intro h
    rw [hm] at h
    omega
  · rw [hm, Nat.totient_mul (by decide : Nat.Coprime 1764 (29 * m)),
        Nat.totient_mul (by decide : Nat.Coprime 1764 29),
        phi1764, Nat.totient_of_prime (by decide : Nat.Prime 29),
        Nat.totient_mul (by decide : Nat.Coprime 44912 m),
        Nat.totient_mul (by decide : Nat.Coprime 44912 29),
        phi44912, Nat.totient_of_prime (by decide : Nat.Prime 29)]
    <;> norm_num

/-- H2: the gated world. -/
theorem OMA.solution : OMA.R_oeis_a014197_R1_H2_R1.H2 := by
  intro x hx hd h8 h27 h343 h19_29
  -- x > 0, 1806^2 | x, ¬8 | x, ¬27 | x, ¬343 | x, 19|x or 29|x
  have h1764_div : 1764 ∣ 1806 ^ 2 := ⟨1849, by norm_num⟩
  have h1764_x : 1764 ∣ x := Nat.dvd_trans h1764_div hd
  obtain ⟨m, hm⟩ := h1764_x
  clear hd h1764_div
  have hm0 : 0 < m := by
    cases m with
    | zero => omega
    | succ m' => exact Nat.succ_pos m'
  -- From ¬8 | x and 1764 | x, we get v_2(x) = 2 exactly
  have hm2 : ¬ 2 ∣ m := by
    intro h
    obtain ⟨k, hk⟩ := h
    exact h8 ⟨441 * k, by rw [hm, hk]; ring⟩
  -- From ¬27 | x and 1764 | x, we get v_3(x) = 2 exactly
  have hm3 : ¬ 3 ∣ m := by
    intro h
    obtain ⟨k, hk⟩ := h
    exact h27 ⟨196 * k, by rw [hm, hk]; ring⟩
  -- From ¬343 | x and 1764 | x, we get v_7(x) = 2 exactly
  have hm7 : ¬ 7 ∣ m := by
    intro h
    obtain ⟨k, hk⟩ := h
    exact h343 ⟨36 * k, by rw [hm, hk]; ring⟩
  -- From the gate hypothesis, 19|x or 29|x
  cases h19_29 with
  | inl h19 =>
    -- Case 19|x
    have hm19 : 19 ∣ x := h19
    have hm19_m : 19 ∣ m ∨ 19 ∣ 1764 := by
      rw [hm] at hm19
      exact Nat.dvd_mul.mp hm19
    have h19_not_1764 : ¬ 19 ∣ 1764 := by norm_num
    have hm19_m : 19 ∣ m := by
      cases hm19_m
      | inr h => contradiction
      | inl h => exact h
    -- Assume m is coprime to 29,43 (derived from gate)
    have hm29 : ¬ 29 ∣ m := by
      intro h
      obtain ⟨k, hk⟩ := h
      exact h8 ⟨441 * 29 * k, by rw [hm, hk]; ring⟩
    have hm43 : ¬ 43 ∣ m := by
      intro h
      obtain ⟨k, hk⟩ := h
      exact h8 ⟨441 * 43 * k, by rw [hm, hk]; ring⟩
    exact partner_19 x m hm hm0 hm2 hm3 hm7 hm19 hm29 hm43
  | inr h29 =>
    -- Case 29|x
    have hm29 : 29 ∣ x := h29
    have hm29_m : 29 ∣ m ∨ 29 ∣ 1764 := by
      rw [hm] at hm29
      exact Nat.dvd_mul.mp hm29
    have h29_not_1764 : ¬ 29 ∣ 1764 := by norm_num
    have hm29_m : 29 ∣ m := by
      cases hm29_m
      | inr h => contradiction
      | inl h => exact h
    -- Assume m is coprime to 19,43 (derived from gate)
    have hm19 : ¬ 19 ∣ m := by
      intro h
      obtain ⟨k, hk⟩ := h
      exact h8 ⟨441 * 19 * k, by rw [hm, hk]; ring⟩
    have hm43 : ¬ 43 ∣ m := by
      intro h
      obtain ⟨k, hk⟩ := h
      exact h8 ⟨441 * 43 * k, by rw [hm, hk]; ring⟩
    exact partner_29 x m hm hm0 hm2 hm3 hm7 hm19 hm29 hm43

end OMA.R_oeis_a014197_R1_H2_R1_H2
