import OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R6
import Mathlib

/-!
# Reduction #7 of step oeis-a014197.R1.H2.R1.H2: SWAP-52489 + SWAP-9237 wire

(t399, El-Mallakh desk, kernel-verified target: zero sorry.)

Adds TWO case splits on top of R6's Hdeep2:

1. SWAP-52489 (NEW unitary phi-twin, t399 discovery): B = 83619 = 27*19*163
   has phi = 52488, and 52489 is PRIME with phi(52489) = 52488. In the
   v_3 = 3, v_19 = 1, 163 | x world (361 never | x, 163^2 never | x),
   whenever 52489 never | x the partner y = 52489 * (x / 83619) exists.
   What remains of the (27 and 19 and 163) disjunct is the corner
   (163^2 or 52489) | x. t399 exhaustive inverse-totient enumeration
   (Python, corrected stack DFS): phi^-1(52488) has 41 solutions, 17 odd;
   52489 is the cleanest twin (prime). The full odd list is banked in
   .oma/scratch/t399_probe.py output for t400 (twins like 19*2917, 3^k*p,
   7*19*1459 etc. give further gated splits).

2. SWAP-9237 WIRED (banked t398, now connected): R6's swap9237_partner
   closes the (27 and 361) region with 19^3 never | x and 3079 never | x.
   What remains of that disjunct is (19^3 or 3079) | x.

NEW RESIDUAL (bare, 4 disjuncts, each strictly smaller than Hdeep2's):
  Hdeep3: forall x > 0,
    (81 | x)
      or (27 and 19 and 163 and (163^2 or 52489)) | x
      or (27 and 361 and (19^3 or 3079)) | x
      or (343 | x)
    -> partner.

T399 NEGATIVE RESULTS (Python, exhaustive inverse-totient enumeration with
the corrected explicit-stack DFS - the t398 recursive DFS had TWO bugs:
recursion-limit blowup at prime index ~1000, and a skip-branch lost when
(p-1) does not divide the remaining target; both fixed in t399_probe.py):
* v_19 >= 3 world (B = 27*19^3 = 185193, phi = 116964):
  phi^-1(116964) = {185193, 370386} ONLY - NO odd phi-twin exists.
  The (27 and 361 and 19^3) disjunct is swap-dead at its base: honest
  residual. (t398's quoted target 123444 was bogus - it is not a totient
  of anything; phi^-1(123444) = {} confirmed.)
* 3079-prime world (B = 3079, phi = 3078): phi^-1(3078) = {3079, 6158},
  no odd twin - the (3079) disjunct is swap-dead at the prime level.
* 163-world (phi^-1(52488)): 17 odd twins (see above); 52489 wired here.
* v_19 = 4 world (B = 27*19^4, phi = 2222316): odd twins exist
  (2222317 prime, 7*370387, 3^2*370387) but the residual disjunct covers
  ALL v_19 >= 3 at once and the v_19 = 3 base is swap-dead, so no wiring
  is available this turn - parked for t400.
* 52489-corner (B = 83619*52489, phi = 52488^2 = 2754990144): HUNDREDS
  of odd twins (recon output in t399 session log); far from dead - t400.

WIRE: deep7_of_Hdeep3 : Hdeep3 -> R6.Hdeep2 (the two new by_cases layers
+ swap52489_partner + swap9237_partner), main7 : Hdeep3 ->
R5.HthirteenDeep2 -> parent H2 via R6.main6.

-/

namespace OMA.R_oeis_a014197_R1_H2_R1_H2_R7

open OMA.R_oeis_a014197_R1_H2_R1_H2_R6

/-- phi(83619) = phi(27 * 19 * 163) = 18 * 18 * 162 = 52488. -/
lemma phi83619 : Nat.totient 83619 = 52488 := by
  have h : Nat.Coprime 27 (19 * 163) := by
    rw [show (27 : ℕ) = 3 ^ 3 from by norm_num]
    exact ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (3 : ℕ) ∣ 19 * 163)).pow_left 3
  have h19 : Nat.Coprime 19 163 :=
    (by norm_num : Nat.Prime 19).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (19 : ℕ) ∣ 163)
  rw [show (83619 : ℕ) = 27 * (19 * 163) from by norm_num,
    Nat.totient_mul h, phi27,
    show Nat.totient (19 * 163) = 18 * 162 from by
      rw [Nat.totient_mul h19,
        Nat.totient_prime (by norm_num : Nat.Prime 19),
        Nat.totient_prime (by norm_num : Nat.Prime 163)]]

/-- 52489 is prime (t399; sqrt(52489) < 230). -/
lemma prime52489 : Nat.Prime 52489 := by norm_num

/-- phi(52489) = 52489 - 1 = 52488 = phi(83619). The unitary twin. -/
lemma phi52489 : Nat.totient 52489 = 52488 := by
  rw [Nat.totient_prime prime52489]

/-- SWAP-52489 PARTNER (NEW, t399): v_3(x) = 3 (27 | x, 81 never | x),
v_19(x) = 1 (19 | x, 361 never | x), 163 | x with 163^2 never | x, and
52489 never | x gives the partner y = 52489 * (x / 83619), where
83619 = 27 * 19 * 163. Uses the unitary phi-twins
phi(83619) = phi(52489) = 52488 (52489 prime). -/
lemma swap52489_partner (x : ℕ) (hx : 0 < x) (h27 : 27 ∣ x) (h81 : ¬ 81 ∣ x)
    (h19 : 19 ∣ x) (h361 : ¬ 361 ∣ x) (h163 : 163 ∣ x) (h163sq : ¬ 163 ^ 2 ∣ x)
    (h52489 : ¬ 52489 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have h513 : (513 : ℕ) ∣ x := by
    have hc : Nat.Coprime 27 19 := by
      rw [show (27 : ℕ) = 3 ^ 3 from by norm_num]
      exact ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (3 : ℕ) ∣ 19)).pow_left 3
    rw [show (513 : ℕ) = 27 * 19 from by norm_num]
    exact hc.mul_dvd_of_dvd_of_dvd h27 h19
  have hB : (83619 : ℕ) ∣ x := by
    have hc : Nat.Coprime 513 163 :=
      Nat.Coprime.symm ((by norm_num : Nat.Prime 163).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (163 : ℕ) ∣ 513))
    rw [show (83619 : ℕ) = 513 * 163 from by norm_num]
    exact hc.mul_dvd_of_dvd_of_dvd h513 h163
  obtain ⟨C, hxC⟩ := hB
  have h3C : ¬ 3 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h81 ⟨3097 * u, by rw [hxC, hu]; ring⟩
  have h19C : ¬ 19 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h361 ⟨4401 * u, by rw [hxC, hu]; ring⟩
  have h163C : ¬ 163 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h163sq ⟨513 * u, by rw [hxC, hu]; ring⟩
  have hc : Nat.Coprime 83619 C := by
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
    rw [show (83619 : ℕ) = 513 * 163 from by norm_num]
    exact Nat.Coprime.mul_left c513 c163
  have h52489C : ¬ 52489 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h52489 ⟨83619 * u, by rw [hxC, hu]; ring⟩
  have hc' : Nat.Coprime 52489 C :=
    prime52489.coprime_iff_not_dvd.mpr h52489C
  have hphi : Nat.totient 83619 = Nat.totient 52489 := by rw [phi83619, phi52489]
  exact swap_general x 83619 52489 C hxC hx hc hc' hphi (by norm_num)

/-- Hdeep3: the residual after SWAP-52489 and the SWAP-9237 wire. Stated
bare - no 1806^2, no 8-never, no gate. Four disjuncts, each strictly
smaller than Hdeep2's corresponding region:
  * 81 | x - the v_3 >= 4 world, parity-dead (phi^-1(54) = {81, 162});
  * (27 and 19 and 163 and (163^2 or 52489)) | x - what is left of the
    v_3 = 3, v_19 = 1, 163 | x world after SWAP-52489; the 163^2 corner
    and the 52489 corner (t400: phi^-1(52488^2) has hundreds of odd
    twins - far from dead);
  * (27 and 361 and (19^3 or 3079)) | x - what is left of the v_19 >= 2
    worlds after SWAP-9237; BOTH remaining pieces are swap-dead at the
    base (t399: phi^-1(116964) = {185193, 370386}, phi^-1(3078) has no
    odd twin) - honest residuals unless a non-uniform argument appears;
  * 343 | x - the 7^3 world, parity-dead (phi^-1(294) = {343, 686}). -/
def Hdeep3 : Prop :=
  ∀ x : ℕ, 0 < x →
    (81 ∣ x ∨ 27 ∣ x ∧ 19 ∣ x ∧ 163 ∣ x ∧ (163 ^ 2 ∣ x ∨ 52489 ∣ x)
      ∨ 27 ∣ x ∧ 361 ∣ x ∧ (19 ^ 3 ∣ x ∨ 3079 ∣ x)
      ∨ 343 ∣ x) →
      ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- THE WIRE: Hdeep3 implies R6's Hdeep2. The hypothesis is Hdeep2's
four-way disjunction; each branch either feeds Hdeep3 a valid Hdeep3
premise or closes with a swap lemma:
  * 81 | x -> Hdeep3 first disjunct;
  * (27 and 19 and 163) | x: under 81 never, 361 | x routes through
    19^3 / 3079 / SWAP-9237; under 361 never, 163^2 / 52489 / SWAP-52489;
  * (27 and 361) | x: under 81 never, 19^3 / 3079 / SWAP-9237;
  * 343 | x -> Hdeep3 fourth disjunct. -/
theorem deep7_of_Hdeep3 (h : Hdeep3) : Hdeep2 := by
  intro x hx h2
  rcases h2 with h81 | hA | hB | h343
  · exact h x hx (Or.inl h81)
  · obtain ⟨h27, h19, h163⟩ := hA
    by_cases h81' : 81 ∣ x
    · exact h x hx (Or.inl h81')
    · by_cases h361 : 361 ∣ x
      · by_cases h19cu : 19 ^ 3 ∣ x
        · exact h x hx (Or.inr (Or.inr (Or.inl ⟨h27, h361, Or.inl h19cu⟩)))
        · by_cases h3079 : 3079 ∣ x
          · exact h x hx (Or.inr (Or.inr (Or.inl ⟨h27, h361, Or.inr h3079⟩)))
          · exact swap9237_partner x hx h27 h81' h361 h19cu h3079
      · by_cases h163sq : 163 ^ 2 ∣ x
        · exact h x hx (Or.inr (Or.inl ⟨h27, h19, h163, Or.inl h163sq⟩))
        · by_cases h52489 : 52489 ∣ x
          · exact h x hx (Or.inr (Or.inl ⟨h27, h19, h163, Or.inr h52489⟩))
          · exact swap52489_partner x hx h27 h81' h19 h361 h163 h163sq h52489
  · obtain ⟨h27, h361⟩ := hB
    by_cases h81' : 81 ∣ x
    · exact h x hx (Or.inl h81')
    · by_cases h19cu : 19 ^ 3 ∣ x
      · exact h x hx (Or.inr (Or.inr (Or.inl ⟨h27, h361, Or.inl h19cu⟩)))
      · by_cases h3079 : 3079 ∣ x
        · exact h x hx (Or.inr (Or.inr (Or.inl ⟨h27, h361, Or.inr h3079⟩)))
        · exact swap9237_partner x hx h27 h81' h361 h19cu h3079
  · exact h x hx (Or.inr (Or.inr (Or.inr h343)))

/-- The wire: Hdeep3 upgrades R6's Hdeep2, which main6 feeds together with
HthirteenDeep2 into the parent H2. -/
theorem main7 : Hdeep3 → OMA.R_oeis_a014197_R1_H2_R1_H2_R5.HthirteenDeep2 →
    OMA.R_oeis_a014197_R1_H2_R1.H2 :=
  fun h3 htd2 =>
    OMA.R_oeis_a014197_R1_H2_R1_H2_R6.main6 (deep7_of_Hdeep3 h3) htd2

end OMA.R_oeis_a014197_R1_H2_R1_H2_R7