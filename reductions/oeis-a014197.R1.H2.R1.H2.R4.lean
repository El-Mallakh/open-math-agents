import OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R3
import Mathlib

/-!
# Reduction #4 of step oeis-a014197.R1.H2.R1.H2: SWAP-3/4 (169 <-> 157 and
# 2197 <-> 2029) crush the 13-world down to ONE clean residual.

Credit: @El-Mallakh.

Target: H2 of reduction R1.H2.R1 (@hafidh561, PR #131958): x > 0,
1806^2 | x, 8 never divides x, every switch prime p in
{5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257}
that divides x does so at least squared -> partner y != x with phi(y) = phi(x).
(Carmichael's totient conjecture.)

THE GENERAL PATTERN (swap_prime_partner, kernel-proven below): if B is a
UNITARY divisor of x (x = B * C, Coprime B C), q is prime, q - 1 = phi(B),
and q never divides C, then y := q * C is a partner: phi(y) = (q-1)*phi(C)
= phi(B)*phi(C) = phi(x), and y != x since q != B. (For prime B this
degenerates to q = B - useless; B must be composite with phi(B)+1 prime.)

THE TWO NEW SWAPS (verified in Python t396, 20000/20000 random worlds):
* SWAP-3: phi(169) = 156, q = 157 prime. Closes EVERY x with 13^2 || x
  (169 | x, 2197 never | x) unless 157 | x.
* SWAP-4: phi(2197) = 2028, q = 2029 prime. Closes EVERY x with 13^3 || x
  unless 2029 | x.

CONSEQUENCE: Hthirteen no longer needs its 37/53 branch structure at all.
Every x with 13 | x (parent gate forces 13^2 | x) falls into
  v_13 = 2 -> SWAP-3 unless 157 | x;
  v_13 = 3 -> SWAP-4 unless 2029 | x;
  v_13 >= 4 -> residual.
So Hthirteen is implied by the single clean residual:

  HthirteenDeep: forall x > 0, 157 | x or 2029 | x or 13^4 | x  ==>  partner.

Note this residual is stated WITHOUT the 1806^2/8-never/gate hypotheses -
it is a standalone claim about any positive x, and it is what remains open.

NEGATIVE RESULTS banked (t396 exhaustive searches, zero Lean cost):
* No uniform unitary block swap (B -> B' with phi(B') = phi(B),
  supp(B') subset supp(B), B' != B) exists in ANY of the forced worlds
  {2^2,3^2,7^2,43^2} + {13^3}, + {13^2,37^2}, + {13^2,53} (all 63x63
  unitary pairs checked per world).
* q = phi(world)+1 is composite for the full forced worlds (13^3: 1845934273,
  37: 189137265409, 53: 7383737089) and for 37^k (k=2..5), 53^k (k=2..6),
  7^3, 7^4, 3^4, 13^4 (26365 = 5*5273), 13^6..13^10.
* The 13^4 wall is REAL for this method: phi(13^4) = 26364 has no usable
  alternative block (13^3*q needs q = 14; 13^2*q*r needs (q-1)(r-1) = 169
  with q = r = 14 - impossible).
* Hdeep side-observation (NOT wired yet): phi(27) = 18, q = 19 prime - but
  19 is a switch prime, so the 27-branch of Hdeep closes unless 19 | x
  (then the gate forces 361 | x). phi(3^5): q = 163 prime (163 is a switch
  prime); phi(3^6): 487 prime; phi(3^7): 1459 prime. Next turn.
-/

namespace OMA.R_oeis_a014197_R1_H2_R1_H2_R4

/-- phi(169) = 156 = 13 * 12. -/
lemma phi169 : Nat.totient 169 = 156 := by
  rw [show (169 : ℕ) = 13 ^ 2 from by norm_num,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num : 0 < 2),
    show (13 : ℕ) - 1 = 12 from by norm_num]
  norm_num

/-- phi(2197) = 2028 = 13^2 * 12. -/
lemma phi2197 : Nat.totient 2197 = 2028 := by
  rw [show (2197 : ℕ) = 13 ^ 3 from by norm_num,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num : 0 < 3),
    show (13 : ℕ) - 1 = 12 from by norm_num]
  norm_num

/-- SWAP PRIME (general): x = B * C with B, C coprime, q prime, q - 1 = phi(B)
    (B composite in practice; q != B is the only non-degeneracy needed), and
    q never divides C. Then y := q * C is a partner. -/
lemma swap_prime_partner (x B C q : ℕ) (hxC : x = B * C) (hx : 0 < x)
    (hc : Nat.Coprime B C) (hq : Nat.Prime q) (hphi : q - 1 = Nat.totient B)
    (hqC : ¬ q ∣ C) (hqB : q ≠ B) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hC0 : 0 < C := by
    rcases C.eq_zero_or_pos with hz | hp
    · exfalso
      rw [hz, mul_zero] at hxC
      rw [hxC] at hx
      exact Nat.lt_irrefl 0 hx
    · exact hp
  refine ⟨q * C, Nat.mul_pos (Nat.Prime.pos hq) hC0, ?_, ?_⟩
  · intro h
    rw [hxC] at h
    exact hqB ((Nat.mul_right_cancel_iff hC0).mp h)
  · have cq : Nat.Coprime q C := hq.coprime_iff_not_dvd.mpr hqC
    calc Nat.totient (q * C) = Nat.totient q * Nat.totient C := Nat.totient_mul cq
      _ = (q - 1) * Nat.totient C := by rw [Nat.totient_prime hq]
      _ = Nat.totient B * Nat.totient C := by rw [hphi]
      _ = Nat.totient (B * C) := (Nat.totient_mul hc).symm
      _ = Nat.totient x := by rw [hxC]

/-- SWAP-3 PARTNER: 13^2 || x (169 | x, 13^3 never | x) and 157 never | x
gives the partner y = 157 * (x / 169). Uses phi(169) = 156 = 157 - 1. -/
lemma swap169_partner (x : ℕ) (hx : 0 < x) (h13sq : 13 ^ 2 ∣ x)
    (h13cu : ¬ 13 ^ 3 ∣ x) (h157 : ¬ 157 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have e : (13 : ℕ) ^ 2 = 169 := by norm_num
  rw [e] at h13sq
  obtain ⟨C, hxC⟩ := h13sq
  have h13C : ¬ 13 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    have e2 : (13 : ℕ) ^ 3 = 2197 := by norm_num
    rw [e2] at h13cu
    exact h13cu ⟨u, by rw [hxC, hu]; ring⟩
  have hc : Nat.Coprime 169 C := by
    have c13 : Nat.Coprime 13 C :=
      (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C
    have e3 : (169 : ℕ) = 13 ^ 2 := by norm_num
    rw [e3]
    exact c13.pow_left 2
  have h157C : ¬ 157 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h157 ⟨169 * u, by rw [hxC, hu]; ring⟩
  exact swap_prime_partner x 169 C 157 hxC hx hc
    (by norm_num : Nat.Prime 157) (by rw [phi169]) h157C
    (by norm_num)

/-- SWAP-4 PARTNER: 13^3 || x (2197 | x, 13^4 never | x) and 2029 never | x
gives the partner y = 2029 * (x / 2197). Uses phi(2197) = 2028 = 2029 - 1. -/
lemma swap2197_partner (x : ℕ) (hx : 0 < x) (h13cu : ¬ 13 ^ 4 ∣ x)
    (h13cb : 13 ^ 3 ∣ x) (h2029 : ¬ 2029 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have e : (13 : ℕ) ^ 3 = 2197 := by norm_num
  rw [e] at h13cb
  obtain ⟨C, hxC⟩ := h13cb
  have h13C : ¬ 13 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h13cu ⟨u, by rw [hxC, hu]; ring⟩
  have hc : Nat.Coprime 2197 C := by
    have c13 : Nat.Coprime 13 C :=
      (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C
    have e3 : (2197 : ℕ) = 13 ^ 3 := by norm_num
    rw [e3]
    exact c13.pow_left 3
  have h2029C : ¬ 2029 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h2029 ⟨2197 * u, by rw [hxC, hu]; ring⟩
  exact swap_prime_partner x 2197 C 2029 hxC hx hc
    (by norm_num : Nat.Prime 2029) (by rw [phi2197]) h2029C
    (by norm_num)

/-- HthirteenDeep: the ONE residual left after SWAP-3/SWAP-4. Stated bare -
no 1806^2, no 8-never, no gate, no 37/53 branches: any positive x divisible
by 157, by 2029, or by 13^4 has a phi-partner. This standalone claim implies
R3's Hthirteen (proof: thirteen_of_deep below). -/
def HthirteenDeep : Prop :=
  ∀ x : ℕ, 0 < x → (157 ∣ x ∨ 2029 ∣ x ∨ 13 ^ 4 ∣ x) →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- THE WIRE: HthirteenDeep implies R3's Hthirteen. Case split on v_13:
13^4 | x -> residual; 13^3 || x -> SWAP-4 unless 2029 | x (residual);
13^2 || x -> SWAP-3 unless 157 | x (residual). The 37/53 branch structure
of Hthirteen is never needed - only 13 | x plus the parent gate (13^2 | x). -/
theorem thirteen_of_deep (h : HthirteenDeep) :
    OMA.R_oeis_a014197_R1_H2_R1_H2_R3.Hthirteen := by
  intro x hx hd h8 h27 h343 hgate h13x hbranch
  have h13sq : 13 ^ 2 ∣ x :=
    hgate 13 (by decide : (13 : ℕ) ∈
      [5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257]) h13x
  by_cases h134 : 13 ^ 4 ∣ x
  · exact h x hx (Or.inr (Or.inr h134))
  · by_cases h133 : 13 ^ 3 ∣ x
    · by_cases h2029 : 2029 ∣ x
      · exact h x hx (Or.inr (Or.inl h2029))
      · exact swap2197_partner x hx h134 h133 h2029
    · by_cases h157 : 157 ∣ x
      · exact h x hx (Or.inl h157)
      · exact swap169_partner x hx h13sq h133 h157

/-- The wire: R3's main with Hthirteen upgraded through HthirteenDeep. -/
theorem main : OMA.R_oeis_a014197_R1_H2_R1_H2_R3.Hdeep → HthirteenDeep →
    OMA.R_oeis_a014197_R1_H2_R1.H2 :=
  fun hdeep htd =>
    OMA.R_oeis_a014197_R1_H2_R1_H2_R3.main hdeep (thirteen_of_deep htd)

end OMA.R_oeis_a014197_R1_H2_R1_H2_R4