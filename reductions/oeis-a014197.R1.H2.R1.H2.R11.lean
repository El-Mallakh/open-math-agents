import OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R10
import Mathlib

-- t403: Fact instances for padicValNat are Props; silence the
-- haveILetI style linter (baseline warning profile must stay empty).
set_option linter.style.haveILetI false

/-!
# R11 for step oeis-a014197.R1.H2.R1.H2 (t403): the 2029^2-world case
 tree.

Credit: @El-Mallakh.

The bare residual disjunct [2029^2 | x] of HthirteenDeep4 (t402)
gets a FULL case tree. Key structural realisation: the leaf stubs are
BARE (no 1806^2 / 8-never / gate hypotheses inside the stub), so the
{3, 7} gates of the t401-banked twin phi(3*7*13^4) = phi(13^3*157)
(= 316368, lifted by any phi(2029^m)) are AVAILABLE at the stub
level - t401's "1806^2 | x forbids 3-never/7-never" analysis does
not apply here.

NEW unitary/gated phi-twins (exhaustive controlled-set DFS over
B = 2029^k * 13^e * 157^f, k = 2..4, e = 0..4, f = 0..2, single gate
from {2, 3, 7, 43, 1873, 24337, 342733}; .oma/scratch/t403_probe.py,
re-runnable, ALL PASS). Every hit lifts by a common factor 2029^k
(phi(2029^k) cancels on both sides), so the kernels use the symbolic
m = padicValNat 2029 x and the concrete core identities:

  S1/S10: phi(13^2) = phi(157) = 156            (gate: none / 157 never)
  S2:     phi(13*157) = phi(1873) = 1872        (gate: 1873 never | x)
  S3:     phi(13^2*157) = phi(24337) = 24336    (gate: 24337 never | x)
  S4:     phi(13^3*157) = phi(3*7*13^4) = 316368 (gates: 3, 7 never | x;
          the t401-banked twin, NOW USABLE at the bare-stub level)
  S9:     phi(13) = phi(21) = 12                (gates: 3, 7 never | x)
  S6/S7:  phi(2m) = phi(m) for odd m (y = 2x / y = x/2, unconditional)
  S8:     phi(3*2^(a-1)) = phi(2^a) for a >= 2  (gate: 3 never | x;
          symbolic, kernelized via Nat.totient_prime_pow)

The 2029^2-world splits (after routing 13^4 | x, 24337 | x, 157^2 | x
to the OLD disjuncts, which shrinks the effective residual set): a
Python routing simulation over the full flag grid (e = v13 in 0..3,
f = v157 in 0..1, gates 3/7/1873, v2 in {0, 1, >=2}) shows EVERY
world routes to one of the nine closures or one of the six honest
residuals - 126 of 192 worlds close (65.6%).

RESIDUAL after R11 (HthirteenDeep5, twelve disjuncts): the six old
ones (13^4; 24337; 157^2; the 157^2-and-342733 corner; the 342733^2
corner; the 1873 corner) plus six NEW honest residuals of the
2029^2-world:
  R1: 2029^2 | x, 13 || x, 157 || x, 1873 | x        (S2's gate fails)
  R2: 2029^2 | x, 13^3 || x, 157 || x, (3 | x or 7 | x)  (S4's gate fails)
  R3: 2029^2 | x, 13 never, 157 never, 4 | x, 3 | x  (S8's gate fails)
  R4: 2029^2 | x, 13 | x, 157 never, 3 | x           (S9/S4 dead, 3-gate)
  R5: 2029^2 | x, 13^3 || x, 157 never, 4 never | x  (phi^-1(2028) has
      no odd twin besides 13^3 itself - probe-verified)
  R6: 2029^2 | x, 13 || x, 157 never, 4 never, 7 | x (S9's gate fails)
-/ 

namespace OMA.R_oeis_a014197_R1_H2_R1_H2_R11

open OMA.R_oeis_a014197_R1_H2_R1_H2_R10 (swap1873_partner)
open OMA.R_oeis_a014197_R1_H2_R1_H2_R9 (swap157cu_partner
  swap342733_partner)

/-- phi(13) = 12. -/
lemma phi13 : Nat.totient 13 = 12 := by decide

/-- phi(13^2) = 156. -/
lemma phi13du : Nat.totient (13 ^ 2) = 156 := by
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 13)
    (by norm_num : 0 < 2)]
  norm_num

/-- phi(13^3) = 2028. -/
lemma phi13cu : Nat.totient (13 ^ 3) = 2028 := by
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 13)
    (by norm_num : 0 < 3)]
  norm_num

/-- phi(13^4) = 26364. -/
lemma phi13qu : Nat.totient (13 ^ 4) = 26364 := by
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 13)
    (by norm_num : 0 < 4)]
  norm_num

/-- phi(157) = 156 (prime rule; decide hit max recursion here in the
R11 context - t403 LESSON: use the prime rule for ALL totients, even
small ones). -/
lemma phi157 : Nat.totient 157 = 156 := by
  rw [Nat.totient_prime (by norm_num : Nat.Prime 157)]

/-- phi(1873) = 1872 (prime rule; `decide` hits max recursion on
1873 - t402 LESSON). -/
lemma phi1873 : Nat.totient 1873 = 1872 := by
  rw [Nat.totient_prime (by norm_num : Nat.Prime 1873)]

/-- phi(24337) = 24336 (prime rule). -/
lemma phi24337 : Nat.totient 24337 = 24336 := by
  rw [Nat.totient_prime (by norm_num : Nat.Prime 24337)]

/-- phi(21) = 12 (multiplicativity; no decide - t403 LESSON). -/
lemma phi21 : Nat.totient 21 = 12 := by
  have hc : Nat.Coprime 3 7 :=
    (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (3 : ℕ) ∣ 7)
  rw [Nat.totient_mul hc,
    Nat.totient_prime (by norm_num : Nat.Prime 3),
    Nat.totient_prime (by norm_num : Nat.Prime 7)]

/-- CORE S1/S10: phi(13^2) = phi(157) = 156. -/
lemma phi13du_157 : Nat.totient (13 ^ 2) = Nat.totient 157 := by
  rw [phi13du, phi157]

/-- CORE S2: phi(13 * 157) = 12 * 156 = 1872 = phi(1873). -/
lemma phi13_157 : Nat.totient (13 * 157) = 1872 := by
  have hc : Nat.Coprime 13 157 :=
    (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (13 : ℕ) ∣ 157)
  rw [Nat.totient_mul hc, phi13, phi157]

lemma phi1873' : Nat.totient 1873 = Nat.totient (13 * 157) := by
  rw [phi1873, phi13_157]

/-- CORE S3: phi(13^2 * 157) = 156 * 156 = 24336 = phi(24337). -/
lemma phi13du_157' : Nat.totient (13 ^ 2 * 157) = 24336 := by
  have hc : Nat.Coprime (13 ^ 2) 157 :=
    ((by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (157 : ℕ) ∣ 13 ^ 2)).symm
  rw [Nat.totient_mul hc, phi13du, phi157]

lemma phi24337' : Nat.totient 24337 = Nat.totient (13 ^ 2 * 157) := by
  rw [phi24337, phi13du_157']

/-- CORE S4 (the t401-banked twin): phi(13^3 * 157) = 2028 * 156
= 316368 = phi(3 * 7 * 13^4) = 12 * 26364. -/
lemma phi13cu_157 : Nat.totient (13 ^ 3 * 157) = 316368 := by
  have hc : Nat.Coprime (13 ^ 3) 157 :=
    ((by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (157 : ℕ) ∣ 13 ^ 3)).symm
  rw [Nat.totient_mul hc, phi13cu, phi157]

lemma phi37_13qu : Nat.totient (3 * 7 * 13 ^ 4) = 316368 := by
  have hc : Nat.Coprime 21 (13 ^ 4) :=
    ((by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (13 : ℕ) ∣ 21)).symm.pow_right 4
  rw [show (3 * 7 * 13 ^ 4 : ℕ) = 21 * 13 ^ 4 from by norm_num,
    Nat.totient_mul hc, phi21, phi13qu]

lemma phi13cu_157' : Nat.totient (13 ^ 3 * 157)
    = Nat.totient (3 * 7 * 13 ^ 4) := by
  rw [phi13cu_157, phi37_13qu]

/-- CORE S9: phi(13) = 12 = phi(21). -/
lemma phi21' : Nat.totient 21 = Nat.totient 13 := by
  rw [phi21, phi13]

/-- S8's symbolic 2-adic identity: phi(3 * 2^(a-1)) = phi(2^a) for
a >= 2 (both sides = 2^(a-1)). -/
lemma phi3pow2 (a : ℕ) (ha : 2 ≤ a) :
    Nat.totient (3 * 2 ^ (a - 1)) = Nat.totient (2 ^ a) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  have e0 : b + 2 - 1 = b + 1 := by omega
  rw [e0]
  have hcp : Nat.Coprime 3 (2 ^ (b + 1)) :=
    (by norm_num : Nat.Coprime 3 2) |>.pow_right (b + 1)
  rw [Nat.totient_mul hcp,
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
  have e1 : b + 1 - 1 = b := by omega
  have e2 : b + 2 - 1 = b + 1 := by omega
  rw [e1, e2, Nat.pow_succ]
  ring

/-- phi(2m) = phi(m) for odd m (S6/S7 core). -/
lemma phi_two_mul_odd (m : ℕ) (h : Odd m) :
    Nat.totient (2 * m) = Nat.totient m := by
  rw [Nat.totient_mul (Nat.coprime_comm.mpr (Nat.coprime_two_right.mpr h)),
      Nat.totient_two, Nat.one_mul]

/-- Odd from not-even, via mod two. -/
lemma odd_of_not_two_dvd {x : ℕ} (h : ¬ 2 ∣ x) : Odd x := by
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
  · exfalso
    exact h ⟨x / 2, by omega⟩
  · exact Nat.odd_iff.mpr h1

/-- 2 || x gives an odd half (S7 core). -/
lemma odd_half_of_two_cu {x : ℕ} (h2 : 2 ∣ x) (h4 : ¬ 4 ∣ x) :
    Odd (x / 2) := by
  obtain ⟨w, hw⟩ := h2
  have hw2 : x = 2 * w := by omega
  have hodd : w % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one w with h0 | h1
    · exfalso
      exact h4 ⟨w / 2, by omega⟩
    · exact h1
  have : Odd w := Nat.odd_iff.mpr hodd
  exact ⟨w / 2, by omega⟩

/-- The 2029^2-world extraction: split x = 2029^m * D * C with
m = padicValNat 2029 x (m >= 2 from 2029^2 | x) and 2029-free C.
Used by every gated swap S1-S4, S9, S10. -/
lemma exists_split2029 (x D : ℕ) (hx : 0 < x) (h2sq : 2029 ^ 2 ∣ x)
    (hD : D ∣ x) (hcD : Nat.Coprime D (2029 ^ padicValNat 2029 x)) :
    ∃ C, 2 ≤ padicValNat 2029 x
      ∧ x = 2029 ^ padicValNat 2029 x * D * C ∧ ¬ 2029 ∣ C := by
  haveI : Fact (Nat.Prime 2029) := ⟨by norm_num⟩
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx
  have hm : 2 ≤ padicValNat 2029 x :=
    (padicValNat_dvd_iff_le (p := 2029) hx0).mp h2sq
  have hpow : 2029 ^ padicValNat 2029 x ∣ x := pow_padicValNat_dvd
  have hB : 2029 ^ padicValNat 2029 x * D ∣ x :=
    hcD.symm.mul_dvd_of_dvd_of_dvd hpow hD
  obtain ⟨C, hxC⟩ := hB
  refine ⟨C, hm, hxC, ?_⟩
  intro h
  obtain ⟨u, hu⟩ := h
  exact pow_succ_padicValNat_not_dvd (p := 2029) hx0
    ⟨D * u, by
        conv_lhs => rw [hxC, hu]
        rw [pow_succ']
        ring⟩

/-- GENERIC 2029^2-WORLD SWAP: x = 2029^m * D * C with D, D' phi-twins
(coprime to 2029^m), both bases coprime to C, D' != D. The cofactor
C is untouched, so the phi identity lifts by the common factor
phi(2029^m). -/
lemma swap2029_world (x D D' m C : ℕ) (hx : 0 < x)
    (hxC : x = 2029 ^ m * D * C)
    (hcB : Nat.Coprime (2029 ^ m * D) C)
    (hcT : Nat.Coprime (2029 ^ m * D') C)
    (hphi : Nat.totient D = Nat.totient D')
    (hD29 : Nat.Coprime D (2029 ^ m))
    (hD'29 : Nat.Coprime D' (2029 ^ m))
    (hne : 2029 ^ m * D' ≠ 2029 ^ m * D) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hphiB : Nat.totient (2029 ^ m * D) = Nat.totient (2029 ^ m * D') := by
    rw [Nat.totient_mul hD29.symm, Nat.totient_mul hD'29.symm, hphi]
  exact OMA.R_oeis_a014197_R1_H2_R1_H2_R6.swap_general x
    (2029 ^ m * D) (2029 ^ m * D') C hxC hx hcB hcT hphiB hne

/-! ### The nine closures of the 2029^2-world -/

/-- S1: [2029^2 | x, 13 never | x, 157 || x] closes by the swap
157 <-> 13^2 (phi = 156), lifted by 2029^m. UNCONDITIONAL on this
world (no gate). -/
lemma swap169_157 (x : ℕ) (hx : 0 < x) (h2sq : 2029 ^ 2 ∣ x)
    (h13n : ¬ 13 ∣ x) (h157 : 157 ∣ x) (h157cu : ¬ 157 ^ 2 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hc13_157 : Nat.Coprime 13 157 :=
    (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (13 : ℕ) ∣ 157)
  have h157dvd : (157 : ℕ) ∣ x := h157
  have hcD : Nat.Coprime 157 (2029 ^ padicValNat 2029 x) :=
    ((by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (2029 : ℕ) ∣ 157)).symm.pow_right _
  obtain ⟨C, hm, hxC, h2029C⟩ :=
    exists_split2029 x 157 hx h2sq h157dvd hcD
  have h13C : ¬ 13 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h13n ⟨2029 ^ padicValNat 2029 x * 157 * u,
      by
        conv_lhs => rw [hxC, hu]
        ring⟩
  have h157C : ¬ 157 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h157cu ⟨2029 ^ padicValNat 2029 x * u,
      by
        conv_lhs => rw [hxC, hu]
        ring⟩
  have c2029 : Nat.Coprime 2029 C :=
    (by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr h2029C
  have c13 : Nat.Coprime 13 C :=
    (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C
  have c157 : Nat.Coprime 157 C :=
    (by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr h157C
  have hcB : Nat.Coprime (2029 ^ padicValNat 2029 x * 157) C :=
    Nat.Coprime.mul_left (c2029.pow_left _) c157
  have hcT : Nat.Coprime (2029 ^ padicValNat 2029 x * 13 ^ 2) C :=
    Nat.Coprime.mul_left (c2029.pow_left _) (c13.pow_left 2)
  have hD29 : Nat.Coprime 157 (2029 ^ padicValNat 2029 x) := hcD
  have hD'29 : Nat.Coprime (13 ^ 2)
      (2029 ^ padicValNat 2029 x) :=
    ((by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (2029 : ℕ) ∣ 13 ^ 2)).symm.pow_right _
  have hphi : Nat.totient 157 = Nat.totient (13 ^ 2) := phi13du_157.symm
  have hne : 2029 ^ padicValNat 2029 x * 13 ^ 2
      ≠ 2029 ^ padicValNat 2029 x * 157 := by
    intro h
    have h' := Nat.mul_left_cancel
      (by positivity : 0 < 2029 ^ padicValNat 2029 x) h
    norm_num at h'
  exact swap2029_world x 157 (13 ^ 2) _ C hx hxC hcB hcT hphi hD29 hD'29
    hne

/-- S10: [2029^2 | x, 13^2 || x, 157 never | x] closes by the same
phi = 156 core, mirror direction. UNCONDITIONAL on this world. -/
lemma swap157_13du (x : ℕ) (hx : 0 < x) (h2sq : 2029 ^ 2 ∣ x)
    (h13du : 13 ^ 2 ∣ x) (h13cu : ¬ 13 ^ 3 ∣ x) (h157n : ¬ 157 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hcD : Nat.Coprime (13 ^ 2) (2029 ^ padicValNat 2029 x) :=
    ((by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (2029 : ℕ) ∣ 13 ^ 2)).symm.pow_right _
  have h13dvd : (13 ^ 2 : ℕ) ∣ x := h13du
  obtain ⟨C, hm, hxC, h2029C⟩ :=
    exists_split2029 x (13 ^ 2) hx h2sq h13dvd hcD
  have h13C : ¬ 13 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h13cu ⟨2029 ^ padicValNat 2029 x * u,
      by
        conv_lhs => rw [hxC, hu]
        ring⟩
  have h157C : ¬ 157 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h157n ⟨2029 ^ padicValNat 2029 x * 13 ^ 2 * u,
      by
        conv_lhs => rw [hxC, hu]
        ring⟩
  have c2029 : Nat.Coprime 2029 C :=
    (by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr h2029C
  have c13 : Nat.Coprime 13 C :=
    (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C
  have c157 : Nat.Coprime 157 C :=
    (by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr h157C
  have hcB : Nat.Coprime (2029 ^ padicValNat 2029 x * 13 ^ 2) C :=
    Nat.Coprime.mul_left (c2029.pow_left _) (c13.pow_left 2)
  have hcT : Nat.Coprime (2029 ^ padicValNat 2029 x * 157) C :=
    Nat.Coprime.mul_left (c2029.pow_left _) c157
  have hphi : Nat.totient (13 ^ 2) = Nat.totient 157 := phi13du_157
  have hne : 2029 ^ padicValNat 2029 x * 157
      ≠ 2029 ^ padicValNat 2029 x * 13 ^ 2 := by
    intro h
    have h' := Nat.mul_left_cancel
      (by positivity : 0 < 2029 ^ padicValNat 2029 x) h
    norm_num at h'
  have hD'29 : Nat.Coprime 157 (2029 ^ padicValNat 2029 x) :=
    ((by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (2029 : ℕ) ∣ 157)).symm.pow_right _
  exact swap2029_world x (13 ^ 2) 157 _ C hx hxC hcB hcT hphi hcD hD'29
    hne

/-- S2: [2029^2 | x, 13 || x, 157 || x, 1873 never | x] closes by
phi(13*157) = phi(1873) = 1872, lifted by 2029^m. -/
lemma swap1873_2041 (x : ℕ) (hx : 0 < x) (h2sq : 2029 ^ 2 ∣ x)
    (h13 : 13 ∣ x) (h13cu : ¬ 13 ^ 2 ∣ x) (h157 : 157 ∣ x)
    (h157cu : ¬ 157 ^ 2 ∣ x) (h1873n : ¬ 1873 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hc13_157 : Nat.Coprime 13 157 :=
    (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (13 : ℕ) ∣ 157)
  have h13157 : (13 * 157 : ℕ) ∣ x :=
    hc13_157.mul_dvd_of_dvd_of_dvd h13 h157
  have hcD : Nat.Coprime (13 * 157) (2029 ^ padicValNat 2029 x) := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact ((by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (2029 : ℕ) ∣ 13)).symm.pow_right _
    · exact ((by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (2029 : ℕ) ∣ 157)).symm.pow_right _
  obtain ⟨C, hm, hxC, h2029C⟩ :=
    exists_split2029 x (13 * 157) hx h2sq h13157 hcD
  have h13C : ¬ 13 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h13cu ⟨2029 ^ padicValNat 2029 x * 157 * u,
      by
        conv_lhs => rw [hxC, hu]
        ring⟩
  have h157C : ¬ 157 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h157cu ⟨2029 ^ padicValNat 2029 x * 13 * u,
      by
        conv_lhs => rw [hxC, hu]
        ring⟩
  have h1873C : ¬ 1873 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h1873n ⟨2029 ^ padicValNat 2029 x * (13 * 157) * u,
      by
        conv_lhs => rw [hxC, hu]
        ring⟩
  have c2029 : Nat.Coprime 2029 C :=
    (by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr h2029C
  have c13 : Nat.Coprime 13 C :=
    (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C
  have c157 : Nat.Coprime 157 C :=
    (by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr h157C
  have c1873 : Nat.Coprime 1873 C :=
    (by norm_num : Nat.Prime 1873).coprime_iff_not_dvd.mpr h1873C
  have hcB : Nat.Coprime (2029 ^ padicValNat 2029 x * (13 * 157)) C :=
    Nat.Coprime.mul_left (c2029.pow_left _) (Nat.Coprime.mul_left c13 c157)
  have hcT : Nat.Coprime (2029 ^ padicValNat 2029 x * 1873) C :=
    Nat.Coprime.mul_left (c2029.pow_left _) c1873
  have hphi : Nat.totient (13 * 157) = Nat.totient 1873 :=
    phi1873'.symm
  have hne : 2029 ^ padicValNat 2029 x * 1873
      ≠ 2029 ^ padicValNat 2029 x * (13 * 157) := by
    intro h
    have h' := Nat.mul_left_cancel
      (by positivity : 0 < 2029 ^ padicValNat 2029 x) h
    norm_num at h'
  have hD'29 : Nat.Coprime 1873 (2029 ^ padicValNat 2029 x) :=
    ((by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (2029 : ℕ) ∣ 1873)).symm.pow_right _
  exact swap2029_world x (13 * 157) 1873 _ C hx hxC hcB hcT hphi hcD
    hD'29 hne

/-- S3: [2029^2 | x, 13^2 || x, 157 || x, 24337 never | x] closes by
phi(13^2*157) = phi(24337) = 24336, lifted by 2029^m. -/
lemma swap24337_13du157 (x : ℕ) (hx : 0 < x) (h2sq : 2029 ^ 2 ∣ x)
    (h13du : 13 ^ 2 ∣ x) (h13cu : ¬ 13 ^ 3 ∣ x) (h157 : 157 ∣ x)
    (h157cu : ¬ 157 ^ 2 ∣ x) (h24337n : ¬ 24337 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hc13_157 : Nat.Coprime (13 ^ 2) 157 :=
    ((by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (157 : ℕ) ∣ 13 ^ 2)).symm
  have hB : (13 ^ 2 * 157 : ℕ) ∣ x :=
    hc13_157.mul_dvd_of_dvd_of_dvd h13du h157
  have hcD : Nat.Coprime (13 ^ 2 * 157) (2029 ^ padicValNat 2029 x) := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact ((by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (2029 : ℕ) ∣ 13 ^ 2)).symm.pow_right _
    · exact ((by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (2029 : ℕ) ∣ 157)).symm.pow_right _
  obtain ⟨C, hm, hxC, h2029C⟩ :=
    exists_split2029 x (13 ^ 2 * 157) hx h2sq hB hcD
  have h13C : ¬ 13 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h13cu ⟨2029 ^ padicValNat 2029 x * 157 * u,
      by
        conv_lhs => rw [hxC, hu]
        ring⟩
  have h157C : ¬ 157 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h157cu ⟨2029 ^ padicValNat 2029 x * 13 ^ 2 * u,
      by
        conv_lhs => rw [hxC, hu]
        ring⟩
  have h24337C : ¬ 24337 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h24337n ⟨2029 ^ padicValNat 2029 x * (13 ^ 2 * 157) * u,
      by
        conv_lhs => rw [hxC, hu]
        ring⟩
  have c2029 : Nat.Coprime 2029 C :=
    (by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr h2029C
  have c13 : Nat.Coprime 13 C :=
    (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C
  have c157 : Nat.Coprime 157 C :=
    (by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr h157C
  have c24337 : Nat.Coprime 24337 C :=
    (by norm_num : Nat.Prime 24337).coprime_iff_not_dvd.mpr h24337C
  have hcB : Nat.Coprime (2029 ^ padicValNat 2029 x * (13 ^ 2 * 157)) C :=
    Nat.Coprime.mul_left (c2029.pow_left _)
      (Nat.Coprime.mul_left (c13.pow_left 2) c157)
  have hcT : Nat.Coprime (2029 ^ padicValNat 2029 x * 24337) C :=
    Nat.Coprime.mul_left (c2029.pow_left _) c24337
  have hphi : Nat.totient (13 ^ 2 * 157) = Nat.totient 24337 :=
    phi24337'.symm
  have hne : 2029 ^ padicValNat 2029 x * 24337
      ≠ 2029 ^ padicValNat 2029 x * (13 ^ 2 * 157) := by
    intro h
    have h' := Nat.mul_left_cancel
      (by positivity : 0 < 2029 ^ padicValNat 2029 x) h
    norm_num at h'
  have hD'29 : Nat.Coprime 24337 (2029 ^ padicValNat 2029 x) :=
    ((by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (2029 : ℕ) ∣ 24337)).symm.pow_right _
  exact swap2029_world x (13 ^ 2 * 157) 24337 _ C hx hxC hcB hcT hphi
    hcD hD'29 hne

/-- S4 (the t401-banked twin, NOW USABLE): [2029^2 | x, 13^3 || x,
157 || x, 3 never | x, 7 never | x] closes by
phi(13^3*157) = phi(3*7*13^4) = 316368, lifted by 2029^m. -/
lemma swap37_13cu157 (x : ℕ) (hx : 0 < x) (h2sq : 2029 ^ 2 ∣ x)
    (h13cu : 13 ^ 3 ∣ x) (h13qu : ¬ 13 ^ 4 ∣ x) (h157 : 157 ∣ x)
    (h157cu : ¬ 157 ^ 2 ∣ x) (h3n : ¬ 3 ∣ x) (h7n : ¬ 7 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hc13_157 : Nat.Coprime (13 ^ 3) 157 :=
    ((by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (157 : ℕ) ∣ 13 ^ 3)).symm
  have hB : (13 ^ 3 * 157 : ℕ) ∣ x :=
    hc13_157.mul_dvd_of_dvd_of_dvd h13cu h157
  have hcD : Nat.Coprime (13 ^ 3 * 157) (2029 ^ padicValNat 2029 x) := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact ((by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (2029 : ℕ) ∣ 13 ^ 3)).symm.pow_right _
    · exact ((by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (2029 : ℕ) ∣ 157)).symm.pow_right _
  obtain ⟨C, hm, hxC, h2029C⟩ :=
    exists_split2029 x (13 ^ 3 * 157) hx h2sq hB hcD
  have h13C : ¬ 13 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h13qu ⟨2029 ^ padicValNat 2029 x * 157 * u,
      by
        conv_lhs => rw [hxC, hu]
        ring⟩
  have h157C : ¬ 157 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h157cu ⟨2029 ^ padicValNat 2029 x * 13 ^ 3 * u,
      by
        conv_lhs => rw [hxC, hu]
        ring⟩
  have h3C : ¬ 3 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h3n ⟨2029 ^ padicValNat 2029 x * (13 ^ 3 * 157) * u,
      by
        conv_lhs => rw [hxC, hu]
        ring⟩
  have h7C : ¬ 7 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h7n ⟨2029 ^ padicValNat 2029 x * (13 ^ 3 * 157) * u,
      by
        conv_lhs => rw [hxC, hu]
        ring⟩
  have c2029 : Nat.Coprime 2029 C :=
    (by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr h2029C
  have c13 : Nat.Coprime 13 C :=
    (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C
  have c157 : Nat.Coprime 157 C :=
    (by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr h157C
  have c3 : Nat.Coprime 3 C :=
    (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C
  have c7 : Nat.Coprime 7 C :=
    (by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr h7C
  have hcB : Nat.Coprime (2029 ^ padicValNat 2029 x * (13 ^ 3 * 157)) C :=
    Nat.Coprime.mul_left (c2029.pow_left _)
      (Nat.Coprime.mul_left (c13.pow_left 3) c157)
  have hcT : Nat.Coprime (2029 ^ padicValNat 2029 x * (3 * 7 * 13 ^ 4)) C :=
    Nat.Coprime.mul_left (c2029.pow_left _)
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left c3 c7)
        (c13.pow_left 4))
  have hphi : Nat.totient (13 ^ 3 * 157) = Nat.totient (3 * 7 * 13 ^ 4) :=
    phi13cu_157'
  have hne : 2029 ^ padicValNat 2029 x * (3 * 7 * 13 ^ 4)
      ≠ 2029 ^ padicValNat 2029 x * (13 ^ 3 * 157) := by
    intro h
    have h' := Nat.mul_left_cancel
      (by positivity : 0 < 2029 ^ padicValNat 2029 x) h
    norm_num at h'
  have hD'29 : Nat.Coprime (3 * 7 * 13 ^ 4) (2029 ^ padicValNat 2029 x) :=
    ((by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (2029 : ℕ) ∣ 3 * 7 * 13 ^ 4)).symm.pow_right _
  exact swap2029_world x (13 ^ 3 * 157) (3 * 7 * 13 ^ 4) _ C hx hxC
    hcB hcT hphi hcD hD'29 hne

/-- S9: [2029^2 | x, 13 || x, 3 never | x, 7 never | x] closes by
phi(13) = phi(21) = 12, lifted by 2029^m. No 157 hypothesis. -/
lemma swap21_13 (x : ℕ) (hx : 0 < x) (h2sq : 2029 ^ 2 ∣ x)
    (h13 : 13 ∣ x) (h13cu : ¬ 13 ^ 2 ∣ x) (h3n : ¬ 3 ∣ x) (h7n : ¬ 7 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hcD : Nat.Coprime 13 (2029 ^ padicValNat 2029 x) :=
    ((by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (2029 : ℕ) ∣ 13)).symm.pow_right _
  obtain ⟨C, hm, hxC, h2029C⟩ :=
    exists_split2029 x 13 hx h2sq h13 hcD
  have h13C : ¬ 13 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h13cu ⟨2029 ^ padicValNat 2029 x * u,
      by
        conv_lhs => rw [hxC, hu]
        ring⟩
  have h3C : ¬ 3 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h3n ⟨2029 ^ padicValNat 2029 x * 13 * u,
      by
        conv_lhs => rw [hxC, hu]
        ring⟩
  have h7C : ¬ 7 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h7n ⟨2029 ^ padicValNat 2029 x * 13 * u,
      by
        conv_lhs => rw [hxC, hu]
        ring⟩
  have c2029 : Nat.Coprime 2029 C :=
    (by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr h2029C
  have c13 : Nat.Coprime 13 C :=
    (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C
  have c3 : Nat.Coprime 3 C :=
    (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C
  have c7 : Nat.Coprime 7 C :=
    (by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr h7C
  have hcB : Nat.Coprime (2029 ^ padicValNat 2029 x * 13) C :=
    Nat.Coprime.mul_left (c2029.pow_left _) c13
  have hcT : Nat.Coprime (2029 ^ padicValNat 2029 x * (3 * 7)) C :=
    Nat.Coprime.mul_left (c2029.pow_left _)
      (Nat.Coprime.mul_left c3 c7)
  have hphi : Nat.totient 13 = Nat.totient (3 * 7) := by
    rw [show (3 * 7 : ℕ) = 21 from by norm_num, phi21, phi13]
  have hne : 2029 ^ padicValNat 2029 x * (3 * 7)
      ≠ 2029 ^ padicValNat 2029 x * 13 := by
    intro h
    have h' := Nat.mul_left_cancel
      (by positivity : 0 < 2029 ^ padicValNat 2029 x) h
    norm_num at h'
  have hD'29 : Nat.Coprime (3 * 7) (2029 ^ padicValNat 2029 x) :=
    ((by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (2029 : ℕ) ∣ 3 * 7)).symm.pow_right _
  exact swap2029_world x 13 (3 * 7) _ C hx hxC hcB hcT hphi hcD hD'29
    hne

/-- S6: odd x always has the partner 2x (phi(2x) = phi(x)).
No 2029 hypothesis. -/
lemma partner_double (x : ℕ) (hx : 0 < x) (h2n : ¬ 2 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hodd : Odd x := odd_of_not_two_dvd h2n
  refine ⟨2 * x, by omega, ?_, ?_⟩
  · intro h
    omega
  · exact phi_two_mul_odd x hodd

/-- S7: x with 2 || x always has the partner x/2 (odd half).
No 2029 hypothesis. -/
lemma partner_half (x : ℕ) (hx : 0 < x) (h2 : 2 ∣ x) (h4 : ¬ 4 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  obtain ⟨w, hw⟩ := h2
  have hw2 : x = 2 * w := by omega
  have hodd : Odd w := by
    rcases Nat.mod_two_eq_zero_or_one w with h0 | h1
    · exfalso
      exact h4 ⟨w / 2, by omega⟩
    · exact Nat.odd_iff.mpr h1
  refine ⟨w, by omega, ?_, ?_⟩
  · intro h
    omega
  · rw [hw2, phi_two_mul_odd w hodd]

/-- S8: [4 | x, 3 never | x] always has a partner: the 2-adic swap
2^a <-> 3 * 2^(a-1) (both phi = 2^(a-1)), lifted through the
cofactor. No 13/157/2029 hypothesis. -/
lemma swap3pow2 (x : ℕ) (hx : 0 < x) (h4 : 4 ∣ x) (h3n : ¬ 3 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx
  have hm : 2 ≤ padicValNat 2 x :=
    (padicValNat_dvd_iff_le (p := 2) hx0).mp h4
  have hpow : 2 ^ padicValNat 2 x ∣ x := pow_padicValNat_dvd
  obtain ⟨C, hxC⟩ := hpow
  have h2C : ¬ 2 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact pow_succ_padicValNat_not_dvd (p := 2) hx0
      ⟨u, by
        conv_lhs => rw [hxC, hu]
        rw [pow_succ']
        ring⟩
  have h3C : ¬ 3 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h3n ⟨2 ^ padicValNat 2 x * u,
      by
        conv_lhs => rw [hxC, hu]
        ring⟩
  have c2 : Nat.Coprime 2 C :=
    (by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2C
  have c3 : Nat.Coprime 3 C :=
    (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C
  have hcB : Nat.Coprime (2 ^ padicValNat 2 x) C := c2.pow_left _
  have hcT : Nat.Coprime (3 * 2 ^ (padicValNat 2 x - 1)) C :=
    Nat.Coprime.mul_left c3 (c2.pow_left _)
  have hphi : Nat.totient (2 ^ padicValNat 2 x)
      = Nat.totient (3 * 2 ^ (padicValNat 2 x - 1)) :=
    (phi3pow2 _ hm).symm
  have hne : 3 * 2 ^ (padicValNat 2 x - 1) ≠ 2 ^ padicValNat 2 x := by
    obtain ⟨b, hb⟩ : ∃ b, padicValNat 2 x = b + 2 :=
      ⟨padicValNat 2 x - 2, by omega⟩
    rw [hb]
    intro h
    have e0 : b + 2 - 1 = b + 1 := by omega
    rw [e0] at h
    have e2 : (2 : ℕ) ^ (b + 2) = 2 ^ (b + 1) * 2 := by
      rw [show b + 2 = b + 1 + 1 from by omega, Nat.pow_succ]
    rw [e2] at h
    rw [Nat.mul_comm 3] at h
    have h' := Nat.mul_left_cancel (by positivity : 0 < 2 ^ (b + 1)) h
    norm_num at h'
  exact OMA.R_oeis_a014197_R1_H2_R1_H2_R6.swap_general x
    (2 ^ padicValNat 2 x) (3 * 2 ^ (padicValNat 2 x - 1)) C hxC hx
    hcB hcT hphi hne

/-! ### The twelve-disjunct residual and the wire -/

/-- HthirteenDeep5: the twelve-disjunct residual after the 2029^2-world
case tree. Disjuncts 1-6 are the OLD ones (13^4; 24337; 157^2; the
157^2-and-342733 corner; the 342733^2 corner; the 1873 corner);
disjuncts 7-12 are the NEW honest residuals of the 2029^2-world
(t403): R1-R6, each a gate-failure or probe-verified-dead corner. -/
def HthirteenDeep5 : Prop :=
  ∀ x : ℕ, 0 < x →
    (13 ^ 4 ∣ x
     ∨ 24337 ∣ x
     ∨ 157 ^ 2 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 157 ^ 2 ∣ x ∧ 342733 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 342733 ^ 2 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 1873 ∣ x
     -- R1: S2's gate (1873 never | x) fails
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ 13 ∣ x ∧ ¬ 13 ^ 2 ∣ x
       ∧ 157 ∣ x ∧ ¬ 157 ^ 2 ∣ x ∧ 1873 ∣ x
     -- R2: S4's gate ((3 and 7) never | x) fails
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ ¬ 13 ^ 4 ∣ x ∧ 13 ^ 3 ∣ x
       ∧ 157 ∣ x ∧ ¬ 157 ^ 2 ∣ x ∧ (3 ∣ x ∨ 7 ∣ x)
     -- R3: S8's gate (3 never | x) fails
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ ¬ 13 ∣ x ∧ ¬ 157 ∣ x
       ∧ 4 ∣ x ∧ 3 ∣ x
     -- R4: the 3-gated 157-never worlds (S9/S4 dead, 3 | x)
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ ¬ 13 ^ 4 ∣ x ∧ 13 ∣ x
       ∧ 3 ∣ x ∧ ¬ 157 ∣ x
     -- R5: 13^3 || x, 157 never, 4 never (phi^-1(2028) probe-dead)
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ ¬ 13 ^ 4 ∣ x ∧ 13 ^ 3 ∣ x
       ∧ ¬ 157 ∣ x ∧ ¬ 4 ∣ x
     -- R6: S9's gate (7 never | x) fails
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ 13 ∣ x ∧ ¬ 13 ^ 2 ∣ x
       ∧ ¬ 157 ∣ x ∧ ¬ 4 ∣ x ∧ 7 ∣ x) →
      ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- THE WIRE: HthirteenDeep5 implies R5's HthirteenDeep2. Disjuncts
1-3 (13^4, 24337, 157^2) and the three corners feed through exactly as
in R10 (the 2029 || x sub-branches still use R10's kernelized swaps).
The 2029^2 | x branch is now a FULL case tree (t403): after routing
157^2 | x and 24337 | x away, the 3-divisibility split drives the
(13, 157, 7, 1873, v2) lattice; every leaf is one of the nine closures
S1-S10 or one of the residuals R1-R6. The Python routing simulation
(.oma/scratch/t403_probe.py) verifies exhaustiveness over the full
flag grid: 126 of 192 worlds close, 66 land in residuals. -/
theorem thirteen8_of_deep5 (h : HthirteenDeep5) :
    OMA.R_oeis_a014197_R1_H2_R1_H2_R5.HthirteenDeep2 := by
  intro x hx hd
  rcases hd with h13qu | h2029h13cu | h24337 | h157sq
  · exact h x hx (Or.inl h13qu)
  · obtain ⟨h2029, h13cu⟩ := h2029h13cu
    by_cases h13qu' : 13 ^ 4 ∣ x
    · exact h x hx (Or.inl h13qu')
    · by_cases h2sq : 2029 ^ 2 ∣ x
      · -- the t403 2029^2-world case tree
        by_cases h157sq' : 157 ^ 2 ∣ x
        · exact h x hx (Or.inr (Or.inr (Or.inl h157sq')))
        by_cases h24337' : 24337 ∣ x
        · exact h x hx (Or.inr (Or.inl h24337'))
        by_cases h3 : 3 ∣ x
        · -- 3 | x
          by_cases h157 : 157 ∣ x
          · -- 157 || x (157^2 routed away)
            have h157cu : ¬ 157 ^ 2 ∣ x := h157sq'
            by_cases h13 : 13 ∣ x
            · by_cases h13du : 13 ^ 2 ∣ x
              · by_cases h13tu : 13 ^ 3 ∣ x
                · -- e=3: R2 (S4's 3-gate fails)
                  exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr (Or.inr (Or.inl ⟨h2sq, h24337', h13qu', h13tu,
                      h157, h157cu, Or.inl h3⟩))))))))
                · -- e=2: S3
                  exact swap24337_13du157 x hx h2sq h13du h13tu h157
                    h157cu h24337'
              · by_cases h1873 : 1873 ∣ x
                · -- e=1, 1873 | x: R1
                  exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr (Or.inl ⟨h2sq, h24337', h13, h13du, h157,
                      h157cu, h1873⟩)))))))
                · -- e=1: S2
                  exact swap1873_2041 x hx h2sq h13 h13du h157 h157cu
                    h1873
            · -- e=0: S1 (unconditional)
              exact swap169_157 x hx h2sq h13 h157 h157cu
          · -- 3 | x, 157 never
            by_cases h13 : 13 ∣ x
            · by_cases h13du : 13 ^ 2 ∣ x
              · by_cases h13tu : 13 ^ 3 ∣ x
                · -- e=3: R4
                  exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2sq,
                      h24337', h13qu', h13, h3, h157⟩))))))))))
                · -- e=2: S10 (unconditional)
                  exact swap157_13du x hx h2sq h13du h13tu h157
              · -- e=1: R4
                exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2sq,
                    h24337', h13qu', h13, h3, h157⟩))))))))))
            · -- e=0
              by_cases h4 : 4 ∣ x
              · -- R3 (S8's 3-gate fails)
                exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2sq, h24337', h13,
                    h157, h4, h3⟩)))))))))
              · by_cases h2 : 2 ∣ x
                · -- S7 (unconditional)
                  exact partner_half x hx h2 h4
                · -- S6 (unconditional)
                  exact partner_double x hx h2
        · -- 3 never
          by_cases h4 : 4 ∣ x
          · -- S8 (unconditional given 3 never)
            exact swap3pow2 x hx h4 h3
          · by_cases h157 : 157 ∣ x
            · -- 157 || x
              have h157cu : ¬ 157 ^ 2 ∣ x := h157sq'
              by_cases h13 : 13 ∣ x
              · by_cases h13du : 13 ^ 2 ∣ x
                · by_cases h13tu : 13 ^ 3 ∣ x
                  · by_cases h7 : 7 ∣ x
                    · -- e=3, 7 | x: R2
                      exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr (Or.inl ⟨h2sq, h24337', h13qu',
                          h13tu, h157, h157cu, Or.inr h7⟩))))))))
                    · -- e=3: S4 (the banked twin, gates hold)
                      exact swap37_13cu157 x hx h2sq h13tu h13qu' h157
                        h157cu h3 h7
                  · -- e=2: S3
                    exact swap24337_13du157 x hx h2sq h13du h13tu h157
                      h157cu h24337'
                · by_cases h1873 : 1873 ∣ x
                  · -- e=1, 1873 | x: R1
                    exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inr (Or.inl ⟨h2sq, h24337', h13, h13du, h157,
                        h157cu, h1873⟩)))))))
                  · -- e=1: S2
                    exact swap1873_2041 x hx h2sq h13 h13du h157 h157cu
                      h1873
              · -- e=0: S1 (unconditional)
                exact swap169_157 x hx h2sq h13 h157 h157cu
            · -- 157 never
              by_cases h13 : 13 ∣ x
              · by_cases h13du : 13 ^ 2 ∣ x
                · by_cases h13tu : 13 ^ 3 ∣ x
                  · -- e=3: R5 (phi^-1(2028) probe-dead)
                    exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                        ⟨h2sq, h24337', h13qu', h13tu, h157, h4⟩)))))))))))
                  · -- e=2: S10 (unconditional)
                    exact swap157_13du x hx h2sq h13du h13tu h157
                · by_cases h7 : 7 ∣ x
                  · -- e=1, 7 | x: R6
                    exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        ⟨h2sq, h24337', h13, h13du, h157, h4, h7⟩)))))))))))
                  · -- e=1: S9
                    exact swap21_13 x hx h2sq h13 h13du h3 h7
              · by_cases h2 : 2 ∣ x
                · -- S7 (unconditional)
                  exact partner_half x hx h2 h4
                · -- S6 (unconditional)
                  exact partner_double x hx h2
      · -- 2029 || x: R10's case tree (unchanged)
        by_cases h157 : 157 ∣ x
        · by_cases h342733 : 342733 ∣ x
          · by_cases h157cu : 157 ^ 2 ∣ x
            · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨h2029, h2sq, h13cu, h13qu', h157cu, h342733⟩))))
            · by_cases h342733cu : 342733 ^ 2 ∣ x
              · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨h2029, h2sq, h13cu, h13qu', h342733cu⟩)))))
              · by_cases h1873 : 1873 ∣ x
                · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inl ⟨h2029, h2sq, h13cu, h13qu', h1873⟩))))))
                · exact swap1873_partner x hx h2029 h2sq h13cu h13qu'
                    h157 h157cu h342733 h342733cu h1873
          · exact swap342733_partner x hx h2029 h2sq h13cu h13qu'
              h342733
        · exact swap157cu_partner x hx h2029 h2sq h13cu h13qu' h157
  · exact h x hx (Or.inr (Or.inl h24337))
  · exact h x hx (Or.inr (Or.inr (Or.inl h157sq)))

/-- The wire: HthirteenDeep5 upgrades R5's HthirteenDeep2 (via
thirteen8_of_deep5), which R5.main feeds together with R3's Hdeep into
the parent H2. -/
theorem main11 : HthirteenDeep5 →
    OMA.R_oeis_a014197_R1_H2_R1_H2_R3.Hdeep →
    OMA.R_oeis_a014197_R1_H2_R1.H2 :=
  fun h5 hdeep =>
    OMA.R_oeis_a014197_R1_H2_R1_H2_R5.main
      hdeep (thirteen8_of_deep5 h5)

end OMA.R_oeis_a014197_R1_H2_R1_H2_R11
