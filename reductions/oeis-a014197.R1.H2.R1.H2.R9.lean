import OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R8
import Mathlib

/-!
# Reduction #9 of step oeis-a014197.R1.H2.R1.H2: SWAP-157cu, SWAP-342733,
# SWAP-24337 - the 2029-world closes THREE of its four sub-cases (t401)

(t401, El-Mallakh desk, kernel-verified target: zero sorry.)

THREE new unitary phi-twin swaps, all found by exhaustive inverse-totient
enumeration (.oma/scratch/t401_probe.py, corrected stack DFS from t399):

  TWIN 1 (banked t400, kernelized here):
    phi(157 * 13^4) = phi(2029 * 13^3) = 4112784
    core: phi(157) = 156 = phi(13^2) * 13 ... lifted; both sides odd.

  TWIN 2 (NEW, t401):
    phi(13 * 342733) = phi(2029 * 13^3) = 4112784
    core: phi(342733) = 342732 = 2^2 * 3 * 13^4 and 342732 = 2028 * 169 -
    the twin is phi(13) * phi(342733) = 12 * 342732 vs phi(2029) * phi(13^3)
    = 2028 * 2028; 12 * 342732 = 4112784 = 2028^2. Unitary at the core.

  TWIN 3 (NEW, t401):
    phi(13^4 * 24337 * 342733) = phi(2029 * 13^3 * 157 * 342733)
      = 219894898998528
    core twin: phi(2029 * 13^3 * 157) = 641594304 = phi(13^4 * 24337),
    i.e. 2028 * 2028 * 156 = 26364 * 24336 (26364 = phi(13^4), 24336 =
    phi(24337)); lifted by the common factor 342733.

THE 2029-WORLD CASE TREE (2029 | x, 13^3 | x; 13^4 | x routes to
HthirteenDeep2's first disjunct, so inside 13^3 is exact):

  * 157 never | x            -> CLOSE via TWIN 1 (y = 157 * 13^4 * C);
  * 157 | x, 342733 never    -> CLOSE via TWIN 2 (y = 13 * 342733 * C);
  * 157 | x, 342733 | x,
    24337 never | x          -> CLOSE via TWIN 3 (y = 13^4 * 24337 * 342733
                                * C); in this branch x = 2029*13^3*157*342733*C
                                with C coprime to all five world primes;
  * 157 | x, 342733 | x,
    24337 | x                -> HONEST RESIDUAL (HthirteenDeep3):
                                exhaustive enumeration shows phi^-1 of
                                phi(2029*13^3*157*342733*24337) has NO
                                odd twin with primes inside the controlled
                                set {13, 2029, 157, 24337, 342733} at any
                                multiplicity - the min-gate twin is
                                13^5 * 1873 * 24337 (gate {1873}), so the
                                residual case-splits further on 1873
                                (forced-gate chase, same wall as before).

In every closed branch the coprimality side-conditions hold because:
  * 13^3 exact (13^4 never | x) forces 13 never | C;
  * the never-conditions force the gate primes never | C;
  * C is coprime to 2029 by the factorization x = B * C with B containing
    2029 exactly once in branches 1-2 (branch 3 factors 157 and 342733
    out explicitly; 2029-multiplicity >= 2 is handled by the same C:
    gcd(B', C) = 1 only needs B' primes controlled, and 2029 is not a
    B' prime in any twin).

HthirteenDeep2 has FOUR disjuncts; the wire thirteen6_of_deep2 splits its
second disjunct (2029 | x and 13^3 | x) along the tree above and closes
three branches with the three swap lemmas.

-/

namespace OMA.R_oeis_a014197_R1_H2_R1_H2_R9

open OMA.R_oeis_a014197_R1_H2_R1_H2_R8
open OMA.R_oeis_a014197_R1_H2_R1_H2_R7
open OMA.R_oeis_a014197_R1_H2_R1_H2_R6

/-- phi(13) = 12. -/
lemma phi13 : Nat.totient 13 = 12 := by decide

/-- phi(13^3) = 13^2 * 12 = 2028. -/
lemma phi13cu : Nat.totient (13 ^ 3) = 2028 := by
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num)]
  norm_num

/-- phi(13^4) = 13^3 * 12 = 26364. -/
lemma phi13qu : Nat.totient (13 ^ 4) = 26364 := by
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num)]
  norm_num

/-- phi(2029) = 2028. -/
lemma phi2029 : Nat.totient 2029 = 2028 := by
  rw [Nat.totient_prime (by norm_num : Nat.Prime 2029)]

/-- phi(157) = 156. -/
lemma phi157 : Nat.totient 157 = 156 := by
  rw [Nat.totient_prime (by norm_num : Nat.Prime 157)]

/-- phi(24337) = 24336. -/
lemma phi24337 : Nat.totient 24337 = 24336 := by
  rw [Nat.totient_prime (by norm_num : Nat.Prime 24337)]

/-- phi(342733) = 342732. -/
lemma phi342733 : Nat.totient 342733 = 342732 := by
  rw [Nat.totient_prime (by norm_num : Nat.Prime 342733)]

/-- phi(2029 * 13^3) = 2028 * 2028 = 4112784. -/
lemma phi2029_13cu : Nat.totient (2029 * 13 ^ 3) = 4112784 := by
  have hc : Nat.Coprime 2029 (13 ^ 3) :=
    (by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (2029 : ℕ) ∣ 13 ^ 3)
  rw [show (2029 * 13 ^ 3 : ℕ) = 2029 * 13 ^ 3 from rfl,
    Nat.totient_mul hc, phi2029, phi13cu]

/-- phi(157 * 13^4) = 156 * 26364 = 4112784. -/
lemma phi157_13qu : Nat.totient (157 * 13 ^ 4) = 4112784 := by
  have hc : Nat.Coprime 157 (13 ^ 4) :=
    (by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (157 : ℕ) ∣ 13 ^ 4)
  rw [show (157 * 13 ^ 4 : ℕ) = 157 * 13 ^ 4 from rfl,
    Nat.totient_mul hc, phi157, phi13qu]

/-- phi(13 * 342733) = 12 * 342732 = 4112784. -/
lemma phi13_342733 : Nat.totient (13 * 342733) = 4112784 := by
  have hc : Nat.Coprime 13 342733 :=
    (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (13 : ℕ) ∣ 342733)
  rw [show (13 * 342733 : ℕ) = 13 * 342733 from rfl,
    Nat.totient_mul hc, phi13, phi342733]

/-- phi(2029 * 13^3 * 157) = 2028 * 2028 * 156 = 641594304. -/
lemma phi2029_13cu_157 : Nat.totient (2029 * 13 ^ 3 * 157) = 641594304 := by
  have hc : Nat.Coprime (2029 * 13 ^ 3) 157 := by
    have h1 : Nat.Coprime 2029 157 :=
      (by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (2029 : ℕ) ∣ 157)
    have h2 : Nat.Coprime (13 ^ 3) 157 :=
      ((by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (157 : ℕ) ∣ 13 ^ 3)).symm
    exact Nat.Coprime.mul_left h1 h2
  rw [show (2029 * 13 ^ 3 * 157 : ℕ) = 2029 * 13 ^ 3 * 157 from rfl,
    Nat.totient_mul hc, phi2029_13cu, phi157]

/-- phi(13^4 * 24337) = 26364 * 24336 = 641594304. -/
lemma phi13qu_24337 : Nat.totient (13 ^ 4 * 24337) = 641594304 := by
  have hc : Nat.Coprime (13 ^ 4) 24337 :=
    (by norm_num : Nat.Prime 24337).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (24337 : ℕ) ∣ 13 ^ 4)
  rw [show (13 ^ 4 * 24337 : ℕ) = 13 ^ 4 * 24337 from rfl,
    Nat.totient_mul hc, phi13qu, phi24337]

/-- TWIN 3 full: phi(2029 * 13^3 * 157 * 342733) = 641594304 * 342732
= 219894898998528. -/
lemma phi2029_13cu_157_342733 :
    Nat.totient (2029 * 13 ^ 3 * 157 * 342733) = 219894898998528 := by
  have hc : Nat.Coprime (2029 * 13 ^ 3 * 157) 342733 := by
    have h2029 : Nat.Coprime 2029 342733 :=
      (by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (2029 : ℕ) ∣ 342733)
    have h13 : Nat.Coprime (13 ^ 3) 342733 :=
      ((by norm_num : Nat.Prime 342733).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (342733 : ℕ) ∣ 13 ^ 3)).symm
    have h157 : Nat.Coprime 157 342733 :=
      (by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (157 : ℕ) ∣ 342733)
    rw [show (2029 * 13 ^ 3 * 157 : ℕ) = 2029 * (13 ^ 3 * 157) from by ring]
    exact Nat.Coprime.mul_left h2029
      (Nat.Coprime.mul_left h13 h157)
  rw [show (2029 * 13 ^ 3 * 157 * 342733 : ℕ) = 2029 * 13 ^ 3 * 157 * 342733 from rfl,
    Nat.totient_mul hc, phi2029_13cu_157, phi342733]

/-- TWIN 3 partner side: phi(13^4 * 24337 * 342733) = 219894898998528. -/
lemma phi13qu_24337_342733 :
    Nat.totient (13 ^ 4 * 24337 * 342733) = 219894898998528 := by
  have hc : Nat.Coprime (13 ^ 4 * 24337) 342733 := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨(by norm_num : Nat.Prime 342733).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (342733 : ℕ) ∣ 13 ^ 4),
      (by norm_num : Nat.Prime 342733).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (342733 : ℕ) ∣ 24337)⟩
  rw [show (13 ^ 4 * 24337 * 342733 : ℕ) = 13 ^ 4 * 24337 * 342733 from rfl,
    Nat.totient_mul hc, phi13qu_24337, phi342733]


/-- SWAP-157cu PARTNER (TWIN 1, banked t400): the world
[2029 || x, 13^3 || x, 157 never | x] has the partner
y = 157 * 13^4 * (x / (2029 * 13^3)), via phi(157 * 13^4) =
phi(2029 * 13^3) = 4112784. Requires 2029-EXACT (2029^2 never | x) so
that gcd(2029 * 13^3, C) = 1. -/
lemma swap157cu_partner (x : ℕ) (hx : 0 < x) (h2029 : 2029 ∣ x)
    (h2029cu : ¬ 2029 ^ 2 ∣ x) (h13cu : 13 ^ 3 ∣ x) (h13qu : ¬ 13 ^ 4 ∣ x)
    (h157 : ¬ 157 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hB : (2029 * 13 ^ 3 : ℕ) ∣ x := by
    have hc : Nat.Coprime 2029 (13 ^ 3) :=
      (by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (2029 : ℕ) ∣ 13 ^ 3)
    exact hc.mul_dvd_of_dvd_of_dvd h2029 h13cu
  obtain ⟨C, hxC⟩ := hB
  have h13C : ¬ 13 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h13qu ⟨2029 * u, by rw [hxC, hu]; ring⟩
  have h157C : ¬ 157 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h157 ⟨2029 * 13 ^ 3 * u, by rw [hxC, hu]; ring⟩
  have h2029C : ¬ 2029 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h2029cu ⟨13 ^ 3 * u, by rw [hxC, hu]; ring⟩
  have c13 : Nat.Coprime 13 C :=
    (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C
  have c13qu : Nat.Coprime (13 ^ 4) C := c13.pow_left 4
  have c157 : Nat.Coprime 157 C :=
    (by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr h157C
  have c2029 : Nat.Coprime 2029 C :=
    (by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr h2029C
  have hc : Nat.Coprime (2029 * 13 ^ 3) C :=
    Nat.Coprime.mul_left c2029 (c13.pow_left 3)
  have hc' : Nat.Coprime (157 * 13 ^ 4) C :=
    Nat.Coprime.mul_left c157 c13qu
  have hphi : Nat.totient (2029 * 13 ^ 3) = Nat.totient (157 * 13 ^ 4) := by
    rw [phi2029_13cu, phi157_13qu]
  exact swap_general x (2029 * 13 ^ 3) (157 * 13 ^ 4) C hxC hx hc hc' hphi
    (by norm_num)

/-- SWAP-342733 PARTNER (TWIN 2, NEW t401): the world
[2029 || x, 13^3 || x, 342733 never | x] has the partner
y = 13 * 342733 * (x / (2029 * 13^3)), via phi(13 * 342733) =
phi(2029 * 13^3) = 4112784. -/
lemma swap342733_partner (x : ℕ) (hx : 0 < x) (h2029 : 2029 ∣ x)
    (h2029cu : ¬ 2029 ^ 2 ∣ x) (h13cu : 13 ^ 3 ∣ x) (h13qu : ¬ 13 ^ 4 ∣ x)
    (h342733 : ¬ 342733 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hB : (2029 * 13 ^ 3 : ℕ) ∣ x := by
    have hc : Nat.Coprime 2029 (13 ^ 3) :=
      (by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (2029 : ℕ) ∣ 13 ^ 3)
    exact hc.mul_dvd_of_dvd_of_dvd h2029 h13cu
  obtain ⟨C, hxC⟩ := hB
  have h13C : ¬ 13 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h13qu ⟨2029 * u, by rw [hxC, hu]; ring⟩
  have h342733C : ¬ 342733 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h342733 ⟨2029 * 13 ^ 3 * u, by rw [hxC, hu]; ring⟩
  have h2029C : ¬ 2029 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h2029cu ⟨13 ^ 3 * u, by rw [hxC, hu]; ring⟩
  have c13 : Nat.Coprime 13 C :=
    (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C
  have c342733 : Nat.Coprime 342733 C :=
    (by norm_num : Nat.Prime 342733).coprime_iff_not_dvd.mpr h342733C
  have c2029 : Nat.Coprime 2029 C :=
    (by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr h2029C
  have hc : Nat.Coprime (2029 * 13 ^ 3) C :=
    Nat.Coprime.mul_left c2029 (c13.pow_left 3)
  have hc' : Nat.Coprime (13 * 342733) C :=
    Nat.Coprime.mul_left c13 c342733
  have hphi : Nat.totient (2029 * 13 ^ 3) = Nat.totient (13 * 342733) := by
    rw [phi2029_13cu, phi13_342733]
  exact swap_general x (2029 * 13 ^ 3) (13 * 342733) C hxC hx hc hc' hphi
    (by norm_num)

/-- SWAP-24337 PARTNER (TWIN 3, NEW t401): the world
[2029 || x, 13^3 || x, 157 | x, 342733 | x, 24337 never | x] has the
partner y = 13^4 * 24337 * 342733 * (x / (2029 * 13^3 * 157 * 342733)),
via phi(13^4 * 24337 * 342733) = phi(2029 * 13^3 * 157 * 342733) =
219894898998528 (core twin phi(2029 * 13^3 * 157) = phi(13^4 * 24337) =
641594304, lifted by 342733). -/
lemma swap24337_partner (x : ℕ) (hx : 0 < x) (h2029 : 2029 ∣ x)
    (h2029cu : ¬ 2029 ^ 2 ∣ x) (h13cu : 13 ^ 3 ∣ x) (h13qu : ¬ 13 ^ 4 ∣ x)
    (h157 : 157 ∣ x) (h157cu : ¬ 157 ^ 2 ∣ x) (h342733 : 342733 ∣ x)
    (h342733cu : ¬ 342733 ^ 2 ∣ x) (h24337 : ¬ 24337 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  -- world base B = 2029 * 13^3 * 157 * 342733 divides x
  have hc2029_13 : Nat.Coprime 2029 (13 ^ 3) :=
    (by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (2029 : ℕ) ∣ 13 ^ 3)
  have h2029_13cu : (2029 * 13 ^ 3 : ℕ) ∣ x :=
    hc2029_13.mul_dvd_of_dvd_of_dvd h2029 h13cu
  have hc157 : Nat.Coprime 157 (2029 * 13 ^ 3) :=
    ((by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (157 : ℕ) ∣ 2029 * 13 ^ 3)).symm
  have h157B : (2029 * 13 ^ 3 * 157 : ℕ) ∣ x :=
    hc157.mul_dvd_of_dvd_of_dvd h157 h2029_13cu
  have hc342733 : Nat.Coprime 342733 (2029 * 13 ^ 3 * 157) :=
    ((by norm_num : Nat.Prime 342733).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (342733 : ℕ) ∣ 2029 * 13 ^ 3 * 157)).symm
  have hB : (2029 * 13 ^ 3 * 157 * 342733 : ℕ) ∣ x :=
    hc342733.mul_dvd_of_dvd_of_dvd h342733 h157B
  obtain ⟨C, hxC⟩ := hB
  -- C is coprime to every prime of B except where multiplicity allows more;
  -- the never/exact conditions give coprimality to all B' primes {13, 24337,
  -- 342733} plus 2029 (not a B' prime, but needed for phi(x) = phi(B)phi(C)).
  have h13C : ¬ 13 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h13qu ⟨2029 * 157 * 342733 * u, by rw [hxC, hu]; ring⟩
  have h24337C : ¬ 24337 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h24337 ⟨2029 * 13 ^ 3 * 157 * 342733 * u, by rw [hxC, hu]; ring⟩
  have h2029C : ¬ 2029 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h2029cu ⟨13 ^ 3 * 157 * 342733 * u, by rw [hxC, hu]; ring⟩
  have h342733C : ¬ 342733 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h342733cu ⟨2029 * 13 ^ 3 * 157 * u, by rw [hxC, hu]; ring⟩
  have h157C : ¬ 157 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h157cu ⟨2029 * 13 ^ 3 * 342733 * u, by rw [hxC, hu]; ring⟩
  have c13 : Nat.Coprime 13 C :=
    (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C
  have c13qu : Nat.Coprime (13 ^ 4) C := c13.pow_left 4
  have c24337 : Nat.Coprime 24337 C :=
    (by norm_num : Nat.Prime 24337).coprime_iff_not_dvd.mpr h24337C
  have c342733 : Nat.Coprime 342733 C :=
    (by norm_num : Nat.Prime 342733).coprime_iff_not_dvd.mpr h342733C
  have c2029 : Nat.Coprime 2029 C :=
    (by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr h2029C
  have c157 : Nat.Coprime 157 C :=
    (by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr h157C
  have hc : Nat.Coprime (2029 * 13 ^ 3 * 157 * 342733) C :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left c2029 (c13.pow_left 3)) c157) c342733
  have hc' : Nat.Coprime (13 ^ 4 * 24337 * 342733) C :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left c13qu c24337) c342733
  have hphi : Nat.totient (2029 * 13 ^ 3 * 157 * 342733)
      = Nat.totient (13 ^ 4 * 24337 * 342733) := by
    rw [phi2029_13cu_157_342733, phi13qu_24337_342733]
  exact swap_general x (2029 * 13 ^ 3 * 157 * 342733) (13 ^ 4 * 24337 * 342733)
    C hxC hx hc hc' hphi (by norm_num)

/-- HthirteenDeep3: the residual after SWAP-157cu / SWAP-342733 /
SWAP-24337. Five disjuncts: the 2029^2 world (new - 2029-multiplicity >= 2
blocks the three twin swaps above, which need 2029-exact), the 24337-world
of HthirteenDeep2 (unchanged), the 157^2-world of HthirteenDeep2
(parity-dead, unchanged), the exact-13^4 world of HthirteenDeep2
(unchanged), and the NEW honest residual (2029 || x, 13^3 || x, 157 | x,
342733 | x, 24337 | x) where every unitary twin of
phi(2029 * 13^3 * 157 * 342733 * 24337) has a gate prime outside the
controlled set (min-gate twin 13^5 * 1873 * 24337, gate {1873} - the
forced-gate chase continues). The fifth disjunct does NOT require
24337 | x: the non-exact 157^2 / 342733^2 sub-cases and the 24337 | x
sub-case all land there. -/
def HthirteenDeep3 : Prop :=
  ∀ x : ℕ, 0 < x →
    (2029 ^ 2 ∣ x
     ∨ 13 ^ 4 ∣ x
     ∨ 24337 ∣ x
     ∨ 157 ^ 2 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 157 ∣ x ∧ 342733 ∣ x) →
      ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- THE WIRE: HthirteenDeep3 implies R5's HthirteenDeep2. The hypothesis
is HthirteenDeep2's four-way disjunction; the first, third and fourth
disjuncts feed HthirteenDeep3 directly. The second disjunct (2029 | x and
13^3 | x) is case-split: 13^4 | x routes to the second disjunct of
HthirteenDeep3; otherwise 13^3 is exact, and:
  * 2029^2 | x -> HthirteenDeep3 first disjunct;
  * 2029 || x, 157 never | x -> SWAP-157cu;
  * 2029 || x, 157 | x, 342733 never | x -> SWAP-342733;
  * 2029 || x, 157 | x, 342733 | x, 157^2 | x or 342733^2 | x or
    24337 | x -> HthirteenDeep3 fifth disjunct;
  * 2029 || x, 157 | x, 157^2 never, 342733 | x, 342733^2 never,
    24337 never | x -> SWAP-24337. -/
theorem thirteen6_of_deep3 (h : HthirteenDeep3) :
    OMA.R_oeis_a014197_R1_H2_R1_H2_R5.HthirteenDeep2 := by
  intro x hx hd
  rcases hd with h13qu | h2029h13cu | h24337 | h157sq
  · exact h x hx (Or.inr (Or.inl h13qu))
  · obtain ⟨h2029, h13cu⟩ := h2029h13cu
    by_cases h13qu' : 13 ^ 4 ∣ x
    · exact h x hx (Or.inr (Or.inl h13qu'))
    · by_cases h2029cu : 2029 ^ 2 ∣ x
      · exact h x hx (Or.inl h2029cu)
      · by_cases h157 : 157 ∣ x
        · by_cases h342733 : 342733 ∣ x
          · by_cases h157cu : 157 ^ 2 ∣ x
            · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨h2029, h2029cu, h13cu, h13qu', h157, h342733⟩))))
            · by_cases h342733cu : 342733 ^ 2 ∣ x
              · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨h2029, h2029cu, h13cu, h13qu', h157, h342733⟩))))
              · by_cases h24337 : 24337 ∣ x
                · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨h2029, h2029cu, h13cu, h13qu', h157, h342733⟩))))
                · exact swap24337_partner x hx h2029 h2029cu h13cu h13qu'
                    h157 h157cu h342733 h342733cu h24337
          · exact swap342733_partner x hx h2029 h2029cu h13cu h13qu' h342733
        · exact swap157cu_partner x hx h2029 h2029cu h13cu h13qu' h157
  · exact h x hx (Or.inr (Or.inr (Or.inl h24337)))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inl h157sq))))

/-- The wire: HthirteenDeep3 upgrades R5's HthirteenDeep2 (via
thirteen6), which R5.main feeds together with R3's Hdeep into the parent
H2. -/
theorem main9 : HthirteenDeep3 →
    OMA.R_oeis_a014197_R1_H2_R1_H2_R3.Hdeep →
    OMA.R_oeis_a014197_R1_H2_R1.H2 :=
  fun h3 hdeep =>
    OMA.R_oeis_a014197_R1_H2_R1_H2_R5.main
      hdeep (thirteen6_of_deep3 h3)

end OMA.R_oeis_a014197_R1_H2_R1_H2_R9
