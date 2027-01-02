import OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R7
import Mathlib

/-!
# Reduction #8 of step oeis-a014197.R1.H2.R1.H2: SWAP-163sq (t400)

(t400, El-Mallakh desk, kernel-verified target: zero sorry.)

NEW unitary phi-twin (t400 discovery, exhaustive inverse-totient
enumeration, corrected stack DFS in .oma/scratch/t400_probe.py):

  phi(13629897) = phi(27 * 19 * 163^2)     = 8555544
  phi(15064623) = phi(3^4 * 7 * 163^2)     = 8555544

  core twin: phi(513) = phi(27 * 19) = 324 = phi(81 * 7) = phi(567),
  lifted by the common factor 163^2. Both sides odd; 8555544 = 2^3*3^8*163.

In the world [27 | x, 81 never | x, 19 | x, 361 never | x, 163^2 | x,
163^3 never | x, 7 never | x], write x = 13629897 * C. The never
conditions force gcd(13629897, C) = 1 AND gcd(15064623, C) = 1: every
prime of both sides (3, 19, 163 on the left; 3, 7, 163 on the right) is
controlled - 7 never | x implies 7 never | C because 7 never divides
13629897. So the partner y = 15064623 * C exists (swap_general).

THIS KILLS the region 27^exact * 19^exact * 163^2 * 7-never * 163^3-never
inside Hdeep3's second disjunct, shrinking it to three residuals
(Hdeep4): the 163^3 world, the 163^2-and-7 world, and the 52489 corner
(27^19^163^52489 - t400 analysis: every odd phi-twin of
phi(83619*52489) = 2^6*3^16 has a gate prime outside {3,19,163,52489};
a twin with only automatic primes would force 2-exponent 7 vs target 6 -
structurally swap-blocked at the exact-multiplicity level).

Hdeep4 has SIX disjuncts; the wire deep8_of_Hdeep4 : Hdeep4 -> Hdeep3
case-splits Hdeep3's second disjunct and closes the killed region with
swap163sq_partner (and swap9237_partner for the 361 branch, banked R6).

-/

open OMA.R_oeis_a014197_R1_H2_R1_H2_R7
open OMA.R_oeis_a014197_R1_H2_R1_H2_R6

namespace OMA.R_oeis_a014197_R1_H2_R1_H2_R8

/-- phi(163^2) = 163 * 162 = 26406. -/
lemma phi163sq : Nat.totient (163 ^ 2) = 26406 := by
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 163) (by norm_num)]
  norm_num

/-- phi(13629897) = phi(27 * 19 * 163^2) = 18 * 18 * 26406 = 8555544. -/
lemma phi13629897 : Nat.totient 13629897 = 8555544 := by
  have h : Nat.Coprime 27 (19 * 163 ^ 2) := by
    rw [show (27 : ℕ) = 3 ^ 3 from by norm_num]
    exact ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (3 : ℕ) ∣ 19 * 163 ^ 2)).pow_left 3
  have h19 : Nat.Coprime 19 (163 ^ 2) :=
    (by norm_num : Nat.Prime 19).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (19 : ℕ) ∣ 163 ^ 2)
  rw [show (13629897 : ℕ) = 27 * (19 * 163 ^ 2) from by norm_num,
    Nat.totient_mul h, phi27,
    show Nat.totient (19 * 163 ^ 2) = 18 * 26406 from by
      rw [Nat.totient_mul h19,
        Nat.totient_prime (by norm_num : Nat.Prime 19), phi163sq]]

/-- phi(15064623) = phi(3^4 * 7 * 163^2) = 54 * 6 * 26406 = 8555544.
The twin side of SWAP-163sq. -/
lemma phi15064623 : Nat.totient 15064623 = 8555544 := by
  have h3 : Nat.Coprime 3 (163 ^ 2) := by
    have h3163 : Nat.Coprime 3 163 :=
      (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (3 : ℕ) ∣ 163)
    exact h3163.pow_right 2
  have hc34 : Nat.Coprime (3 ^ 4) (163 ^ 2) := h3.pow_left 4
  have hc7 : Nat.Coprime 7 (163 ^ 2) := by
    have h7163 : Nat.Coprime 7 163 :=
      (by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (7 : ℕ) ∣ 163)
    exact h7163.pow_right 2
  have hc347 : Nat.Coprime (3 ^ 4 * 7) (163 ^ 2) :=
    Nat.Coprime.mul_left hc34 hc7
  rw [show (15064623 : ℕ) = 3 ^ 4 * 7 * 163 ^ 2 from by norm_num,
    Nat.totient_mul hc347,
    show Nat.totient (3 ^ 4 * 7) = 54 * 6 from by
      have hc37 : Nat.Coprime (3 ^ 4) 7 := by
        have h37 : Nat.Coprime 3 7 :=
          (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
            (by norm_num : ¬ (3 : ℕ) ∣ 7)
        exact h37.pow_left 4
      rw [Nat.totient_mul hc37,
        Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 7)]
      norm_num,
    phi163sq]

/-- SWAP-163sq PARTNER (NEW, t400): the world [27 | x, 81 never | x,
19 | x, 361 never | x, 163^2 | x, 163^3 never | x, 7 never | x] has the
partner y = 15064623 * (x / 13629897), via the unitary phi-twins
phi(27 * 19 * 163^2) = phi(3^4 * 7 * 163^2) = 8555544. Every prime of
either side is controlled by a never-condition (7 never | x implies
7 never | C since 7 never divides 13629897). -/
lemma swap163sq_partner (x : ℕ) (hx : 0 < x) (h27 : 27 ∣ x) (h81 : ¬ 81 ∣ x)
    (h19 : 19 ∣ x) (h361 : ¬ 361 ∣ x) (h163sq : 163 ^ 2 ∣ x)
    (h163cu : ¬ 163 ^ 3 ∣ x) (h7 : ¬ 7 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have h513 : (513 : ℕ) ∣ x := by
    have hc : Nat.Coprime 27 19 := by
      rw [show (27 : ℕ) = 3 ^ 3 from by norm_num]
      exact ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (3 : ℕ) ∣ 19)).pow_left 3
    rw [show (513 : ℕ) = 27 * 19 from by norm_num]
    exact hc.mul_dvd_of_dvd_of_dvd h27 h19
  have hB : (13629897 : ℕ) ∣ x := by
    have h163 : Nat.Coprime 163 513 :=
      (by norm_num : Nat.Prime 163).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (163 : ℕ) ∣ 513)
    have hc : Nat.Coprime 513 (163 ^ 2) :=
      Nat.Coprime.symm (h163.pow_left 2)
    rw [show (13629897 : ℕ) = 513 * 163 ^ 2 from by norm_num]
    exact hc.mul_dvd_of_dvd_of_dvd h513 h163sq
  obtain ⟨C, hxC⟩ := hB
  have h3C : ¬ 3 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h81 ⟨504811 * u, by rw [hxC, hu]; ring⟩
  have h19C : ¬ 19 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h361 ⟨717363 * u, by rw [hxC, hu]; ring⟩
  have h163C : ¬ 163 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h163cu ⟨513 * u, by rw [hxC, hu]; ring⟩
  have h7C : ¬ 7 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h7 ⟨13629897 * u, by rw [hxC, hu]; ring⟩
  have c3 : Nat.Coprime 3 C :=
    (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C
  have c27 : Nat.Coprime 27 C := by
    rw [show (27 : ℕ) = 3 ^ 3 from by norm_num]
    exact c3.pow_left 3
  have c19 : Nat.Coprime 19 C :=
    (by norm_num : Nat.Prime 19).coprime_iff_not_dvd.mpr h19C
  have c513 : Nat.Coprime 513 C := by
    rw [show (513 : ℕ) = 27 * 19 from by norm_num]
    exact Nat.Coprime.mul_left c27 c19
  have c163 : Nat.Coprime 163 C :=
    (by norm_num : Nat.Prime 163).coprime_iff_not_dvd.mpr h163C
  have c163sq : Nat.Coprime (163 ^ 2) C := c163.pow_left 2
  have hc : Nat.Coprime 13629897 C := by
    rw [show (13629897 : ℕ) = 513 * 163 ^ 2 from by norm_num]
    exact Nat.Coprime.mul_left c513 c163sq
  have c7 : Nat.Coprime 7 C :=
    (by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr h7C
  have c34 : Nat.Coprime (3 ^ 4) C := c3.pow_left 4
  have c347 : Nat.Coprime (3 ^ 4 * 7) C :=
    Nat.Coprime.mul_left c34 c7
  have hc' : Nat.Coprime 15064623 C := by
    rw [show (15064623 : ℕ) = 3 ^ 4 * 7 * 163 ^ 2 from by norm_num]
    exact Nat.Coprime.mul_left c347 c163sq
  have hphi : Nat.totient 13629897 = Nat.totient 15064623 := by
    rw [phi13629897, phi15064623]
  exact swap_general x 13629897 15064623 C hxC hx hc hc' hphi (by norm_num)

/-- Hdeep4: the residual after SWAP-163sq. Six disjuncts; Hdeep3's second
disjunct region 27^19^163^(163^2 or 52489) is split into:
  * the 163^3 world (v_163 >= 3), bare of never-conditions;
  * the 163^2-and-7 world (v_163 = 2 blocked only by 7 | x);
  * the 52489 corner (27 and 19 and 163 and 52489), swap-blocked by the
    2-exponent obstruction (t400 analysis) - honest residual;
and the killed region 27^exact 19^exact 163^2 7-never 163^3-never is
discharged by swap163sq_partner inside the wire. -/
def Hdeep4 : Prop :=
  ∀ x : ℕ, 0 < x →
    (81 ∣ x
     ∨ 27 ∣ x ∧ ¬ 81 ∣ x ∧ 19 ∣ x ∧ ¬ 361 ∣ x ∧ 163 ^ 3 ∣ x
     ∨ 27 ∣ x ∧ ¬ 81 ∣ x ∧ 19 ∣ x ∧ ¬ 361 ∣ x ∧ 163 ^ 2 ∣ x ∧ 7 ∣ x
     ∨ 27 ∣ x ∧ 19 ∣ x ∧ 163 ∣ x ∧ 52489 ∣ x
     ∨ 27 ∣ x ∧ 361 ∣ x ∧ (19 ^ 3 ∣ x ∨ 3079 ∣ x)
     ∨ 343 ∣ x) →
      ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- THE WIRE: Hdeep4 implies R7's Hdeep3. Hdeep3's second disjunct is
case-split on (163^2 or 52489); inside the 163^2 branch, 81 routes to
disjunct one, 361 routes through 19^3 / 3079 / SWAP-9237, and under
361-never the trichotomy 163^3 / 7 / neither routes to Hdeep4's
disjuncts two, three, or closes with SWAP-163sq. -/
theorem deep8_of_Hdeep4 (h : Hdeep4) : Hdeep3 := by
  intro x hx h3
  rcases h3 with h81 | hA | hB | h343
  · exact h x hx (Or.inl h81)
  · obtain ⟨h27, h19, h163, hcase⟩ := hA
    rcases hcase with h163sq | h52489
    · by_cases h81' : 81 ∣ x
      · exact h x hx (Or.inl h81')
      · by_cases h361 : 361 ∣ x
        · by_cases h19cu : 19 ^ 3 ∣ x
          · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h27, h361, Or.inl h19cu⟩)))))
          · by_cases h3079 : 3079 ∣ x
            · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h27, h361, Or.inr h3079⟩)))))
            · exact swap9237_partner x hx h27 h81' h361 h19cu h3079
        · by_cases h163cu : 163 ^ 3 ∣ x
          · exact h x hx (Or.inr (Or.inl ⟨h27, h81', h19, h361, h163cu⟩))
          · by_cases h7 : 7 ∣ x
            · exact h x hx (Or.inr (Or.inr (Or.inl ⟨h27, h81', h19, h361, h163sq, h7⟩)))
            · exact swap163sq_partner x hx h27 h81' h19 h361 h163sq h163cu h7
    · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inl ⟨h27, h19, h163, h52489⟩))))
  · obtain ⟨h27, h361, hcase⟩ := hB
    rcases hcase with h19cu | h3079
    · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h27, h361, Or.inl h19cu⟩)))))
    · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h27, h361, Or.inr h3079⟩)))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h343)))))

/-- The wire: Hdeep4 upgrades R7's Hdeep3 (via deep8), which deep7
upgrades to R6's Hdeep2, which main6 feeds together with HthirteenDeep2
into the parent H2. -/
theorem main8 : Hdeep4 → OMA.R_oeis_a014197_R1_H2_R1_H2_R5.HthirteenDeep2 →
    OMA.R_oeis_a014197_R1_H2_R1.H2 :=
  fun h4 htd2 =>
    OMA.R_oeis_a014197_R1_H2_R1_H2_R6.main6 (deep7_of_Hdeep3 (deep8_of_Hdeep4 h4)) htd2

end OMA.R_oeis_a014197_R1_H2_R1_H2_R8
