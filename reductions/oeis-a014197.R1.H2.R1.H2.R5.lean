import OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R4
import Mathlib

/-!
# Reduction #5 of step oeis-a014197.R1.H2.R1.H2: SWAP-5 (157*169 <-> 24337)
crushes the 157|x branch of R4's HthirteenDeep to a far smaller residual.

Credit: @El-Mallakh.

Target: H2 of reduction R1.H2.R1 (@hafidh561, PR #131958): x > 0,
1806^2 | x, 8 never divides x, every switch prime p in
{5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257}
that divides x does so at least squared -> partner y != x with phi(y) = phi(x).
(Carmichael's totient conjecture.)

THE NEW SWAP (verified in Python t397, then kernel-proven below):
* SWAP-5: B = 157 * 169 = 26533, phi(B) = 156 * 156 = 24336, q = 24337
  PRIME. Closes EVERY x with 13^2 || x, 157 | x, 157^2 never | x
  unless 24337 | x. (General pattern: R4's swap_prime_partner.)

CONSEQUENCE: R4's bare residual HthirteenDeep (157 | x or 2029 | x or
13^4 | x -> partner) is REPLACED by the much smaller four-disjunct world
  HthirteenDeep2: forall x > 0,
    13^4 | x  or  2029 | x and 13^3 | x  or  24337 | x  or  157^2 | x
    ==>  partner.
(Note: HthirteenDeep2 does NOT imply and is NOT implied by HthirteenDeep -
the 24337-world is disjoint from the 157-world - but it is strictly smaller
in search space: every unitary swap family at 157/169 has been searched.)
Wire: R3.Hdeep -> HthirteenDeep2 -> parent H2 (main below).

NEGATIVE RESULTS banked (t397 Python probes, zero Lean cost):
* phi(157^2) = 24492: the ONLY n with phi(n) = 24492 are {157^2, 2*157^2}.
  1806^2 | x and 8 never | x force v_2(x) = 2, so any cofactor C is even:
  a unitary B must be odd and 157^2-odd-block alternatives share support
  with B. WALL - 157^2 | x is an honest residual disjunct.
* q = phi(157^2 * 169) + 1 = 3820753 composite; a=2,3 SWAP-5 family dead.
* 2029-wall: phi(2029*2197) = 4112784 = 2^4*3^2*13^4, q = 4112785 =
  5 * 822557 composite. No quick alternative block.
* 24337-world is stuck for unitary swaps: 37 candidates n with phi(n) =
  24336 exist (incl. 26533 = 157*169, the formal swap partner of prime
  24337), but in every wire context the cofactor C contains 2^2 and 13^2
  (adversary-chosen free part), so Coprime B' C fails for every candidate
  - the t396 "adversary picks the free cofactor" wall again.
* Hdeep side (NOT wired, for t398): phi(343) = 294 has only {343, 686};
  phi(2401) = 2058 only {2401, 4802} - both 2*block, killed by the same
  v_2(x) = 2 parity obstruction: the 343/7^4 worlds are swap-dead.
  phi(27) = 18, q = 19 prime: 27|x with 19 never | x closes (SWAP-19);
  residual would become (27 and 19) | x. phi(3^5): 163, phi(3^6): 487,
  phi(3^7): 1459 all prime (same 19-style caveat for 163 as a switch prime
  only matters WITH the gate; Hdeep is stated bare - no gate hypothesis).
-/

namespace OMA.R_oeis_a014197_R1_H2_R1_H2_R5

open OMA.R_oeis_a014197_R1_H2_R1_H2_R4

/-- phi(26533) = phi(157 * 169) = 156 * 156 = 24336. -/
lemma phi26533 : Nat.totient 26533 = 24336 := by
  have h1 : Nat.Coprime 157 169 := by
    rw [show (169 : ℕ) = 13 ^ 2 from by norm_num]
    exact (by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr (by norm_num)
  rw [show (26533 : ℕ) = 157 * 169 from by norm_num,
    Nat.totient_mul h1,
    Nat.totient_prime (by norm_num : Nat.Prime 157),
    phi169]

/-- SWAP-5 PARTNER: 13^2 || x, 157 | x, 157^2 never | x, 24337 never | x
gives the partner y = 24337 * (x / 26533). Uses phi(157 * 169) = 24336
= 24337 - 1. -/
lemma swap5_partner (x : ℕ) (hx : 0 < x) (h13sq : 13 ^ 2 ∣ x)
    (h13cu : ¬ 13 ^ 3 ∣ x) (h157 : 157 ∣ x) (h157sq : ¬ 157 ^ 2 ∣ x)
    (h24337 : ¬ 24337 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have h169 : (169 : ℕ) ∣ x := by
    rw [show (169 : ℕ) = 13 ^ 2 from by norm_num]
    exact h13sq
  have hcop : Nat.Coprime 157 169 := by
    rw [show (169 : ℕ) = 13 ^ 2 from by norm_num]
    exact (by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr (by norm_num)
  have hB : (26533 : ℕ) ∣ x := by
    rw [show (26533 : ℕ) = 157 * 169 from by norm_num]
    exact hcop.mul_dvd_of_dvd_of_dvd h157 h169
  obtain ⟨C, hxC⟩ := hB
  have h13C : ¬ 13 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    have e2 : (13 : ℕ) ^ 3 = 2197 := by norm_num
    rw [e2] at h13cu
    exact h13cu ⟨157 * u, by rw [hxC, hu]; ring⟩
  have h157C : ¬ 157 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h157sq ⟨169 * u, by rw [hxC, hu]; ring⟩
  have h24337C : ¬ 24337 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h24337 ⟨26533 * u, by rw [hxC, hu]; ring⟩
  have hc : Nat.Coprime 26533 C := by
    have c13 : Nat.Coprime 13 C :=
      (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C
    have c157 : Nat.Coprime 157 C :=
      (by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr h157C
    rw [show (26533 : ℕ) = 157 * 13 ^ 2 from by norm_num]
    exact Nat.Coprime.mul_left c157 (c13.pow_left 2)
  exact swap_prime_partner x 26533 C 24337 hxC hx hc
    (by norm_num : Nat.Prime 24337) (by rw [phi26533]) h24337C
    (by norm_num)

/-- HthirteenDeep2: the residual after SWAP-3/4/5. Stated bare - no
1806^2, no 8-never, no gate. Four disjuncts, each strictly smaller than
R4's 157 | x branch: the exact 13^4 world; the 2029-world INTERSECTED
with 13^3 | x (its only wire context); 24337 | x (what is left of the
157-world after SWAP-5); 157^2 | x (the a=2 wall, see header). -/
def HthirteenDeep2 : Prop :=
  ∀ x : ℕ, 0 < x →
    (13 ^ 4 ∣ x ∨ 2029 ∣ x ∧ 13 ^ 3 ∣ x ∨ 24337 ∣ x ∨ 157 ^ 2 ∣ x) →
      ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- THE WIRE: HthirteenDeep2 implies R3's Hthirteen. Case split on v_13
and v_157:
  13^4 | x -> residual;
  13^3 || x, 2029 | x -> residual (with 13^3 | x);
  13^3 || x, 2029 never | x -> SWAP-4;
  13^2 || x, 157 never | x -> SWAP-3;
  13^2 || x, 157 | x, 157^2 | x -> residual;
  13^2 || x, 157 | x, 157^2 never | x, 24337 | x -> residual;
  13^2 || x, 157 | x, 157^2 never | x, 24337 never | x -> SWAP-5. -/
theorem thirteen5_of_deep (h : HthirteenDeep2) :
    OMA.R_oeis_a014197_R1_H2_R1_H2_R3.Hthirteen := by
  intro x hx hd h8 h27 h343 hgate h13x hbranch
  have h13sq : 13 ^ 2 ∣ x :=
    hgate 13 (by decide : (13 : ℕ) ∈
      [5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257]) h13x
  by_cases h134 : 13 ^ 4 ∣ x
  · exact h x hx (Or.inl h134)
  · by_cases h133 : 13 ^ 3 ∣ x
    · by_cases h2029 : 2029 ∣ x
      · exact h x hx (Or.inr (Or.inl ⟨h2029, h133⟩))
      · exact swap2197_partner x hx h134 h133 h2029
    · by_cases h157 : 157 ∣ x
      · by_cases h157sq : 157 ^ 2 ∣ x
        · exact h x hx (Or.inr (Or.inr (Or.inr h157sq)))
        · by_cases h24337 : 24337 ∣ x
          · exact h x hx (Or.inr (Or.inr (Or.inl h24337)))
          · exact swap5_partner x hx h13sq h133 h157 h157sq h24337
      · exact swap169_partner x hx h13sq h133 h157

/-- The wire: R3's main with Hthirteen upgraded through HthirteenDeep2. -/
theorem main : OMA.R_oeis_a014197_R1_H2_R1_H2_R3.Hdeep → HthirteenDeep2 →
    OMA.R_oeis_a014197_R1_H2_R1.H2 :=
  fun hdeep htd2 =>
    OMA.R_oeis_a014197_R1_H2_R1_H2_R3.main hdeep (thirteen5_of_deep htd2)

end OMA.R_oeis_a014197_R1_H2_R1_H2_R5
