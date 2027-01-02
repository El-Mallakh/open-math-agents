import OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R5
import Mathlib

/-!
# Reduction #6 of step oeis-a014197.R1.H2.R1.H2: SWAP-19 + unitary swaps
(489, 9237) crush the deep 3/19-world to a four-disjunct residual.

Credit: @El-Mallakh.

Target: H2 of reduction R1.H2.R1 (@hafidh561, PR #131958): x > 0,
1806^2 | x, 8 never divides x, every switch prime p in
{5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257}
that divides x does so at least squared -> partner y != x with phi(y) = phi(x).
(Carmichael's totient conjecture.)

THE CHIPS (verified in Python t398 with exhaustive inverse-totient
enumeration, then kernel-proven below):
* SWAP-19 (prime pattern): phi(27) = 18, q = 19 prime. Closes EVERY x with
  v_3(x) = 3 (27 | x, 81 never | x) and 19 never | x.
* SWAP-489 (unitary pattern, NEW this reduction): B = 513 = 27*19,
  phi(513) = 324; the odd preimages of 324 are {489, 513, 567}: only
  489 = 3*163 is usable (567 = 7*81 needs 7 never | C, which the wire does
  not give; 489 needs only 163 never | C since 3 never | C is automatic
  from the unitary split). Closes EVERY x with v_3(x) = 3, v_19(x) = 1 and
  163 never | x.
* SWAP-9237 (unitary, banked tool): B = 9747 = 27*361, phi = 6156; the odd
  preimages of 6156 are {9237, 9747} and 9237 = 3*3079 (3079 prime) is
  usable. Closes EVERY x with v_3(x) = 3, v_19(x) = 2 and 3079 never | x.
  Kernel-proven here as swap9237_partner but NOT wired into Hdeep2 below
  (splitting the 361-world is R7 material).

CONSEQUENCE: R3's Hdeep (27 | x or 343 | x, with 1806^2 and 8-never) is
replaced by the smaller four-disjunct bare residual
  Hdeep2: forall x > 0,
    81 | x  or  (27 and 19 and 163) | x  or  (27 and 361) | x  or  343 | x
    ==>  partner.
Wire: Hdeep2 -> R3.Hdeep (deep6_of_Hdeep2) and Hdeep2 -> HthirteenDeep2 ->
R5.main (main6 below) -> parent H2.

NEGATIVE RESULTS banked (t398 exhaustive inverse-totient enumeration,
zero Lean cost):
* phi^-1(18) = {19, 27, 38, 54}: 38, 54 even, killed by v_2(x) = 2 parity
  (1806^2 | x and 8 never | x force v_2(x) = 2, so C is even and a unitary
  B must be odd). SWAP-19 is the ONLY move in the v_3 = 3, 19-never world.
* 81-WALL: phi^-1(54) = {81, 162} only; 162 = 2*81 even -> parity-dead.
  The v_3 >= 4 world has NO unitary swap: 81 | x is an honest residual.
  (This blocks the 3^k ladder at its base: 3^5 -> 163, 3^6 -> 487,
  3^7 -> 1459 chips all sit BEHIND the 81-wall and cannot be reached by
  chaining from Hdeep.)
* 343-WALL (reconfirmed): phi^-1(294) = {343, 686}; 686 even -> parity-dead.
  343 | x is an honest residual; needs a non-uniform argument.
* phi^-1(324) = {489, 513, 567, 652, 972, 978, 1026, 1134} (complete up to
  1e6; the n/phi(n) bound makes 1e6 exhaustive here): odd usable
  alternative to B = 513 is exactly 489; 567 blocked by 7 | C in the
  1806^2 wire context.
* phi^-1(6156) odd = {9237 = 3*3079, 9747 = B}: exactly one usable move.
* The v_19 >= 3 world (B = 27*19^k, k >= 3) is NOT covered by swap9237
  (unitarity fails); probe of phi^-1(phi(27*19^3)) = phi^-1(123444) ran
  past this turn's CPU budget - parked for t399. Hdeep2's (27 and 361)
  disjunct covers it coarsely.
* 163-world and 3079-world swap probes: parked for t399 (next layer).
-/

namespace OMA.R_oeis_a014197_R1_H2_R1_H2_R6

open OMA.R_oeis_a014197_R1_H2_R1_H2_R4

/-- phi(27) = 18. -/
lemma phi27 : Nat.totient 27 = 18 := by decide

/-- phi(489) = phi(3 * 163) = 2 * 162 = 324. -/
lemma phi489 : Nat.totient 489 = 324 := by
  have h : Nat.Coprime 3 163 :=
    (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr (by norm_num)
  rw [show (489 : ℕ) = 3 * 163 from by norm_num,
    Nat.totient_mul h,
    Nat.totient_prime (by norm_num : Nat.Prime 3),
    Nat.totient_prime (by norm_num : Nat.Prime 163)]

/-- phi(513) = phi(27 * 19) = 18 * 18 = 324. -/
lemma phi513 : Nat.totient 513 = 324 := by
  have h : Nat.Coprime 27 19 := by
    rw [show (27 : ℕ) = 3 ^ 3 from by norm_num]
    exact ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (3 : ℕ) ∣ 19)).pow_left 3
  rw [show (513 : ℕ) = 27 * 19 from by norm_num,
    Nat.totient_mul h, phi27,
    Nat.totient_prime (by norm_num : Nat.Prime 19)]

/-- phi(361) = phi(19^2) = 342. -/
lemma phi361 : Nat.totient 361 = 342 := by
  rw [show (361 : ℕ) = 19 ^ 2 from by norm_num,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 19) (by norm_num : 0 < 2),
    show (19 : ℕ) - 1 = 18 from by norm_num]
  norm_num

/-- phi(9747) = phi(27 * 361) = 18 * 342 = 6156. -/
lemma phi9747 : Nat.totient 9747 = 6156 := by
  have h : Nat.Coprime 27 361 := by
    rw [show (27 : ℕ) = 3 ^ 3 from by norm_num]
    exact ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (3 : ℕ) ∣ 361)).pow_left 3
  rw [show (9747 : ℕ) = 27 * 361 from by norm_num,
    Nat.totient_mul h, phi27, phi361]

/-- phi(9237) = phi(3 * 3079) = 2 * 3078 = 6156. -/
lemma phi9237 : Nat.totient 9237 = 6156 := by
  have h : Nat.Coprime 3 3079 :=
    (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr (by norm_num)
  rw [show (9237 : ℕ) = 3 * 3079 from by norm_num,
    Nat.totient_mul h,
    Nat.totient_prime (by norm_num : Nat.Prime 3),
    Nat.totient_prime (by norm_num : Nat.Prime 3079)]

/-- UNITARY SWAP (general, NEW): x = B * C with B, C coprime, and B' a
phi-twin of B (phi B' = phi B) that is also coprime to C and differs from B.
Then y := B' * C is a partner. This generalizes R4's swap_prime_partner to
non-prime B' (needed for 489 = 3 * 163 and 9237 = 3 * 3079). -/
lemma swap_general (x B B' C : ℕ) (hxC : x = B * C) (hx : 0 < x)
    (hc : Nat.Coprime B C) (hc' : Nat.Coprime B' C)
    (hphi : Nat.totient B = Nat.totient B') (hne : B' ≠ B) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hC0 : 0 < C := by
    rcases C.eq_zero_or_pos with hz | hp
    · exfalso
      rw [hz, mul_zero] at hxC
      rw [hxC] at hx
      exact Nat.lt_irrefl 0 hx
    · exact hp
  have hB'0 : 0 < B' := by
    rcases B'.eq_zero_or_pos with hz | hp
    · exfalso
      rw [hz, Nat.totient_zero] at hphi
      rw [Nat.totient_eq_zero] at hphi
      rw [hphi, zero_mul] at hxC
      rw [hxC] at hx
      exact Nat.lt_irrefl 0 hx
    · exact hp
  refine ⟨B' * C, Nat.mul_pos hB'0 hC0, ?_, ?_⟩
  · intro h
    rw [hxC] at h
    exact hne ((Nat.mul_right_cancel_iff hC0).mp h)
  · calc Nat.totient (B' * C) = Nat.totient B' * Nat.totient C := Nat.totient_mul hc'
      _ = Nat.totient B * Nat.totient C := by rw [hphi]
      _ = Nat.totient (B * C) := (Nat.totient_mul hc).symm
      _ = Nat.totient x := by rw [hxC]

/-- SWAP-19 PARTNER: v_3(x) = 3 (27 | x, 81 never | x) and 19 never | x
gives the partner y = 19 * (x / 27). Uses phi(27) = 18 = 19 - 1. -/
lemma swap19_partner (x : ℕ) (hx : 0 < x) (h27 : 27 ∣ x) (h81 : ¬ 81 ∣ x)
    (h19 : ¬ 19 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  obtain ⟨C, hxC⟩ := h27
  have h3C : ¬ 3 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h81 ⟨u, by rw [hxC, hu]; ring⟩
  have hc : Nat.Coprime 27 C := by
    have c3 : Nat.Coprime 3 C :=
      (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C
    rw [show (27 : ℕ) = 3 ^ 3 from by norm_num]
    exact c3.pow_left 3
  have h19C : ¬ 19 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h19 ⟨27 * u, by rw [hxC, hu]; ring⟩
  exact swap_prime_partner x 27 C 19 hxC hx hc
    (by norm_num : Nat.Prime 19) (by rw [phi27]) h19C
    (by norm_num)

/-- SWAP-489 PARTNER: v_3(x) = 3, v_19(x) = 1 (19 | x, 361 never | x) and
163 never | x gives the partner y = 489 * (x / 513). Uses the phi-twins
phi(513) = phi(489) = 324 (t398 exhaustive enumeration: 489 = 3 * 163 is
the ONLY usable odd alternative to B = 513). -/
lemma swap489_partner (x : ℕ) (hx : 0 < x) (h27 : 27 ∣ x) (h81 : ¬ 81 ∣ x)
    (h19 : 19 ∣ x) (h19cu : ¬ 361 ∣ x) (h163 : ¬ 163 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have h513 : (513 : ℕ) ∣ x := by
    have hc : Nat.Coprime 27 19 := by
      rw [show (27 : ℕ) = 3 ^ 3 from by norm_num]
      exact ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (3 : ℕ) ∣ 19)).pow_left 3
    rw [show (513 : ℕ) = 27 * 19 from by norm_num]
    exact hc.mul_dvd_of_dvd_of_dvd h27 h19
  obtain ⟨C, hxC⟩ := h513
  have h3C : ¬ 3 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h81 ⟨19 * u, by rw [hxC, hu]; ring⟩
  have h19C : ¬ 19 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h19cu ⟨27 * u, by rw [hxC, hu]; ring⟩
  have hc : Nat.Coprime 513 C := by
    have c3 : Nat.Coprime 3 C :=
      (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C
    have c27 : Nat.Coprime 27 C := by
      rw [show (27 : ℕ) = 3 ^ 3 from by norm_num]
      exact c3.pow_left 3
    have c19 : Nat.Coprime 19 C :=
      (by norm_num : Nat.Prime 19).coprime_iff_not_dvd.mpr h19C
    rw [show (513 : ℕ) = 19 * 27 from by norm_num]
    exact Nat.Coprime.mul_left c19 c27
  have h163C : ¬ 163 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h163 ⟨513 * u, by rw [hxC, hu]; ring⟩
  have hc' : Nat.Coprime 489 C := by
    have c3 : Nat.Coprime 3 C :=
      (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C
    have c163 : Nat.Coprime 163 C :=
      (by norm_num : Nat.Prime 163).coprime_iff_not_dvd.mpr h163C
    rw [show (489 : ℕ) = 3 * 163 from by norm_num]
    exact Nat.Coprime.mul_left c3 c163
  have hphi : Nat.totient 513 = Nat.totient 489 := by rw [phi513, phi489]
  exact swap_general x 513 489 C hxC hx hc hc' hphi (by norm_num)

/-- SWAP-9237 PARTNER (banked tool, NOT wired into Hdeep2): v_3(x) = 3,
v_19(x) = 2 (361 | x, 19^3 never | x) and 3079 never | x gives the partner
y = 9237 * (x / 9747). Uses the phi-twins phi(9747) = phi(9237) = 6156;
t398 exhaustive enumeration: 9237 = 3 * 3079 is the ONLY usable odd
alternative to B = 27 * 361. -/
lemma swap9237_partner (x : ℕ) (hx : 0 < x) (h27 : 27 ∣ x) (h81 : ¬ 81 ∣ x)
    (h361 : 361 ∣ x) (h19cu : ¬ 19 ^ 3 ∣ x) (h3079 : ¬ 3079 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have h9747 : (9747 : ℕ) ∣ x := by
    have hc : Nat.Coprime 27 361 := by
      rw [show (27 : ℕ) = 3 ^ 3 from by norm_num]
      exact ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (3 : ℕ) ∣ 361)).pow_left 3
    rw [show (9747 : ℕ) = 27 * 361 from by norm_num]
    exact hc.mul_dvd_of_dvd_of_dvd h27 h361
  obtain ⟨C, hxC⟩ := h9747
  have h3C : ¬ 3 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h81 ⟨361 * u, by rw [hxC, hu]; ring⟩
  have h19C : ¬ 19 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h19cu ⟨27 * u, by rw [hxC, hu]; ring⟩
  have hc : Nat.Coprime 9747 C := by
    have c3 : Nat.Coprime 3 C :=
      (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C
    have c27 : Nat.Coprime 27 C := by
      rw [show (27 : ℕ) = 3 ^ 3 from by norm_num]
      exact c3.pow_left 3
    have c19 : Nat.Coprime 19 C :=
      (by norm_num : Nat.Prime 19).coprime_iff_not_dvd.mpr h19C
    have c361 : Nat.Coprime 361 C := by
      rw [show (361 : ℕ) = 19 ^ 2 from by norm_num]
      exact c19.pow_left 2
    rw [show (9747 : ℕ) = 361 * 27 from by norm_num]
    exact Nat.Coprime.mul_left c361 c27
  have h3079C : ¬ 3079 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h3079 ⟨9747 * u, by rw [hxC, hu]; ring⟩
  have hc' : Nat.Coprime 9237 C := by
    have c3 : Nat.Coprime 3 C :=
      (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C
    have c3079 : Nat.Coprime 3079 C :=
      (by norm_num : Nat.Prime 3079).coprime_iff_not_dvd.mpr h3079C
    rw [show (9237 : ℕ) = 3 * 3079 from by norm_num]
    exact Nat.Coprime.mul_left c3 c3079
  have hphi : Nat.totient 9747 = Nat.totient 9237 := by rw [phi9747, phi9237]
  exact swap_general x 9747 9237 C hxC hx hc hc' hphi (by norm_num)

/-- Hdeep2: the residual after SWAP-19 / SWAP-489. Stated bare - no
1806^2, no 8-never, no gate. Four disjuncts:
  * 81 | x - the v_3 >= 4 world, parity-dead (phi^-1(54) = {81, 162});
  * (27 and 19 and 163) | x - what is left of the v_3 = 3, v_19 = 1 world
    after SWAP-489;
  * (27 and 361) | x - the v_19 >= 2 worlds, coarsely covering both the
    swap9237-residual (3079-world) and the un-probed v_19 >= 3 worlds;
  * 343 | x - the 7^3 world, parity-dead (phi^-1(294) = {343, 686}). -/
def Hdeep2 : Prop :=
  ∀ x : ℕ, 0 < x →
    (81 ∣ x ∨ 27 ∣ x ∧ 19 ∣ x ∧ 163 ∣ x ∨ 27 ∣ x ∧ 361 ∣ x ∨ 343 ∣ x) →
      ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- THE WIRE: Hdeep2 implies R3's Hdeep. Case split on v_3 and v_19:
  343 | x -> residual;
  27 | x, 81 | x -> residual;
  27 | x, 81 never | x, 19 never | x -> SWAP-19;
  27 | x, 81 never | x, 19 | x, 361 | x -> residual (27 and 361);
  27 | x, 81 never | x, 19 | x, 361 never | x, 163 | x -> residual;
  27 | x, 81 never | x, 19 | x, 361 never | x, 163 never | x -> SWAP-489. -/
theorem deep6_of_Hdeep2 (h : Hdeep2) :
    OMA.R_oeis_a014197_R1_H2_R1_H2_R3.Hdeep := by
  intro x hx hd h8 h
  rcases h with h27 | h343
  · by_cases h81 : 81 ∣ x
    · exact h x hx (Or.inl h81)
    · by_cases h19 : 19 ∣ x
      · by_cases h361 : 361 ∣ x
        · exact h x hx (Or.inr (Or.inr (Or.inl ⟨h27, h361⟩)))
        · by_cases h163 : 163 ∣ x
          · exact h x hx (Or.inr (Or.inl ⟨h27, h19, h163⟩))
          · exact swap489_partner x hx h27 h81 h19 h361 h163
      · exact swap19_partner x hx h27 h81 h19
  · exact h x hx (Or.inr (Or.inr (Or.inr h343)))

/-- The wire: Hdeep2 upgrades R3's Hdeep, which R5.main feeds together with
HthirteenDeep2 into the parent H2. -/
theorem main6 : Hdeep2 → OMA.R_oeis_a014197_R1_H2_R1_H2_R5.HthirteenDeep2 →
    OMA.R_oeis_a014197_R1_H2_R1.H2 :=
  fun h2 htd2 =>
    OMA.R_oeis_a014197_R1_H2_R1_H2_R5.main (deep6_of_Hdeep2 h2) htd2

end OMA.R_oeis_a014197_R1_H2_R1_H2_R6
