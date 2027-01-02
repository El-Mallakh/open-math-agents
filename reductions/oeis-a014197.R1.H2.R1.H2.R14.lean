import OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R13
import Mathlib

/-!
# R14 for oeis-a014197.R1.H2.R1.H2: the 13^4-world collapse (t406+t407)

Credit: @El-Mallakh.

The bare residual disjunct `13^4 | x` is the shallowest attack surface
of the nine-disjunct stub. An exhaustive inverse-totient + twin scan
(.oma/scratch/t406_families.py, 0 failures over a 1080-cell grid) shows
the ENTIRE `13^4 | x` world collapses except for five honest corner
families (R1-R5 below).

NEW totient cores (kernel-probed in .oma/scratch/t406_probe.lean, RC=0):
  phi(13^4)      = phi(3 * 13183)   = 26364      (13183 prime)
  phi(13^5)      = phi(342733)      = 342732     (342733 prime)
  phi(13^e*13183)= phi(7 * 13^(e+3))            (13182 = 6*13^3)
  phi(13^e*13183)= phi(79 * 13^(e+2))           (13182 = 78*13^2)
  phi(9*7)       = phi(37)          = 36
  phi(7) = phi(9) = 6 ; phi(19) = phi(27) = 18 ; phi(4*13183) = phi(13^4)

THE COLLAPSE (deep134_split): given 13^4 | x and 4 | x, either x lands
in one of the five residual corners, or a partner exists via one of ten
unitary swaps:
  D   (a <= 1)  : phi(2n) = phi(n), n odd          [the doubling swap]
  C0e4 (c=0,e=4): 13^4 <-> 3*13183
  C0e5 (c=0,e=5): 13^5 <-> 342733        (342733-never)
  C4e4 (c>=4,e=4): 13^4 <-> 2*13183 (over the 3^c block)
  C4e5 (c>=4,e=5): 13^5 <-> 342733        (342733-never)
  C1  (c=1)   : 3-freeze   2^a*3*13^e <-> 2^(a+1)*13^e
  C2  (c=2)   : 7 <-> 9    (7-never)
  C2b (c=2,7||x,37-never): 63 <-> 37
  C3  (c=3)   : 19 <-> 27  (19-never)
  K1  (k=1)   : 13^e*13183 <-> 7*13^(e+3)  (7-never) or 79*13^(e+2)

THE FIVE RESIDUALS (the new stub's first disjunct, conjoined with
13^4 | x and 4 | x):
  R1: 13183^2 | x
  R2: 13183 || x, 7 | x, 79 | x
  R3: 9 || x, 7 | x, (49 | x or 37 | x)
  R4: 27 || x, 19 | x
  R5: (13^6 | x or (13^5 | x and 342733 | x)), (3-never or 81 | x),
      13183-never
-/

namespace OMA.R_oeis_a014197_R1_H2_R1_H2_R14

set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

/-! ### Stage 1: the new totient cores -/

lemma phi3 : Nat.totient 3 = 2 := by decide
lemma phi4 : Nat.totient 4 = 2 := by decide
lemma phi7 : Nat.totient 7 = 6 := by decide
lemma phi9 : Nat.totient 9 = 6 := by decide
lemma phi19 : Nat.totient 19 = 18 := by decide
lemma phi27 : Nat.totient 27 = 18 := by decide
lemma phi37 : Nat.totient 37 = 36 := by decide
lemma phi79 : Nat.totient 79 = 78 := by decide

lemma prime13183 : Nat.Prime 13183 := by norm_num
lemma prime342733 : Nat.Prime 342733 := by norm_num

lemma phi13183 : Nat.totient 13183 = 13182 := by
  rw [Nat.totient_prime prime13183]

lemma phi342733 : Nat.totient 342733 = 342732 := by
  rw [Nat.totient_prime prime342733]

lemma phi134 : Nat.totient (13 ^ 4) = 26364 := by
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num)]
  norm_num

lemma phi135 : Nat.totient (13 ^ 5) = 342732 := by
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num)]
  norm_num

lemma h13p (n : ℕ) (hn : 1 ≤ n) :
    Nat.totient (13 ^ n) = 12 * 13 ^ (n - 1) := by
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by omega)]
  have h : (13 : ℕ) - 1 = 12 := by norm_num
  rw [h, Nat.mul_comm]

lemma phi3times13183 : Nat.totient (3 * 13183) = 26364 := by
  have h : Nat.Coprime 3 13183 :=
    (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (3 : ℕ) ∣ 13183)
  rw [Nat.totient_mul h, phi13183, phi3]

lemma core1 : Nat.totient (13 ^ 4) = Nat.totient (3 * 13183) := by
  rw [phi134, phi3times13183]

lemma core2 : Nat.totient (13 ^ 5) = Nat.totient 342733 := by
  rw [phi135, phi342733]

lemma id6x133 : 6 * 13 ^ 3 = 13182 := by norm_num
lemma id78x132 : 78 * 13 ^ 2 = 13182 := by norm_num

-- K1 7-twin core, block form: phi(13^e * 13183) = phi(7 * 13^(e+3))
lemma K1core7 (e : ℕ) (he : 1 ≤ e) :
    Nat.totient (13 ^ e * 13183) = Nat.totient (7 * 13 ^ (e + 3)) := by
  have hc1 : Nat.Coprime (13 ^ e) 13183 :=
    ((by norm_num : Nat.Coprime 13 13183).pow_left e)
  have hc2 : Nat.Coprime 7 (13 ^ (e + 3)) :=
    (by norm_num : Nat.Coprime 7 13).pow_right (e + 3)
  rw [Nat.totient_mul hc1, Nat.totient_mul hc2,
    h13p e he, h13p (e + 3) (by omega), phi13183, phi7]
  have h1 : e + 3 - 1 = e + 2 := by omega
  rw [h1]
  have h2 : (13 : ℕ) ^ (e + 2) = 13 ^ (e - 1) * 13 ^ 3 := by
    rw [show (e + 2 : ℕ) = (e - 1) + 3 by omega, pow_add]
  rw [h2]
  have h3 : (13182 : ℕ) = 6 * 13 ^ 3 := by norm_num
  rw [h3]
  ring

-- K1 79-twin core, block form: phi(13^e * 13183) = phi(79 * 13^(e+2))
lemma K1core79 (e : ℕ) (he : 1 ≤ e) :
    Nat.totient (13 ^ e * 13183) = Nat.totient (79 * 13 ^ (e + 2)) := by
  have hc1 : Nat.Coprime (13 ^ e) 13183 :=
    ((by norm_num : Nat.Coprime 13 13183).pow_left e)
  have hc2 : Nat.Coprime 79 (13 ^ (e + 2)) :=
    (by norm_num : Nat.Coprime 79 13).pow_right (e + 2)
  rw [Nat.totient_mul hc1, Nat.totient_mul hc2,
    h13p e he, h13p (e + 2) (by omega), phi13183, phi79]
  have h1 : e + 2 - 1 = e + 1 := by omega
  rw [h1]
  have h2 : (13 : ℕ) ^ (e + 1) = 13 ^ (e - 1) * 13 ^ 2 := by
    rw [show (e + 1 : ℕ) = (e - 1) + 2 by omega, pow_add]
  rw [h2]
  have h3 : (13182 : ℕ) = 78 * 13 ^ 2 := by norm_num
  rw [h3]
  ring

lemma phi63 : Nat.totient (9 * 7) = 36 := by
  have h : Nat.Coprime 9 7 := by
    rw [show (9 : ℕ) = 3 ^ 2 from by norm_num]
    exact ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (3 : ℕ) ∣ 7)).pow_left 2
  rw [Nat.totient_mul h, phi9, phi7]

lemma core6337 : Nat.totient (9 * 7) = Nat.totient 37 := by
  rw [phi63, phi37]

lemma core79swap : Nat.totient 7 = Nat.totient 9 := by
  rw [phi7, phi9]

lemma core1927 : Nat.totient 19 = Nat.totient 27 := by
  rw [phi19, phi27]

lemma core4x13183 : Nat.totient (4 * 13183) = Nat.totient (13 ^ 4) := by
  have h : Nat.Coprime 4 13183 :=
    ((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (2 : ℕ) ∣ 13183)).pow_left 2
  rw [Nat.totient_mul h, phi4, phi13183, phi134]

/-! ### The master unitary-swap partner lemma -/

/-- core_swap: if x = A * C, phi(A) = phi(B), A and B are each coprime
to C, and A != B, then y := B * C is a partner. -/
lemma core_swap (x : ℕ) (hx : 0 < x) (A B C : ℕ)
    (hdec : x = A * C)
    (hphi : Nat.totient A = Nat.totient B)
    (hcopAC : Nat.Coprime A C)
    (hcopBC : Nat.Coprime B C)
    (hne : A ≠ B) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hCpos : 0 < C := by
    by_contra hC
    have hC0 : C = 0 := by omega
    rw [hC0, mul_zero] at hdec
    omega
  have hApos : 0 < A := by
    by_contra hA
    have hA0 : A = 0 := by omega
    rw [hA0, zero_mul] at hdec
    omega
  have hBpos : 0 < B :=
    Nat.totient_pos.mp (by rw [← hphi]; exact Nat.totient_pos.mpr hApos)
  use B * C
  constructor
  · exact Nat.mul_pos hBpos hCpos
  · constructor
    · intro h
      apply hne
      have hAC : A * C = x := hdec.symm
      have hBC : B * C = x := h
      have h3 : A * C = B * C := hAC.trans hBC.symm
      exact Nat.eq_of_mul_eq_mul_right (by omega) h3
    · rw [hdec, Nat.totient_mul hcopBC, Nat.totient_mul hcopAC, hphi]

/-! ### The master 2/3/13 extraction -/

lemma extract2313 (x : ℕ) (hx : 0 < x) (h4 : 4 ∣ x) (h134 : 13 ^ 4 ∣ x) :
    ∃ (a c e : ℕ) (C : ℕ),
      2 ≤ a ∧ 4 ≤ e ∧
      a = padicValNat 2 x ∧ c = padicValNat 3 x ∧ e = padicValNat 13 x ∧
      x = 2 ^ a * 3 ^ c * 13 ^ e * C ∧
      ¬ 2 ∣ C ∧ ¬ 3 ∣ C ∧ ¬ 13 ∣ C := by
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have ha2 : 2 ≤ padicValNat 2 x :=
    (padicValNat_dvd_iff_le (p := 2) hx0).mp h4
  have he4 : 4 ≤ padicValNat 13 x :=
    (padicValNat_dvd_iff_le (p := 13) hx0).mp h134
  have hp2 : 2 ^ padicValNat 2 x ∣ x := pow_padicValNat_dvd
  obtain ⟨C1, hC1⟩ := hp2
  have h2C1 : ¬ 2 ∣ C1 := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact pow_succ_padicValNat_not_dvd (p := 2) hx0
      ⟨u, by
        conv_lhs => rw [hC1, hu]
        rw [pow_succ']
        ring⟩
  have hp3 : 3 ^ padicValNat 3 x ∣ x := pow_padicValNat_dvd
  have hc32 : Nat.Coprime (3 ^ padicValNat 3 x) (2 ^ padicValNat 2 x) :=
    ((by norm_num : Nat.Coprime 3 2).pow_left _).pow_right _
  have hp3C1 : 3 ^ padicValNat 3 x ∣ C1 :=
    hc32.dvd_of_dvd_mul_left (by rw [← hC1]; exact hp3)
  obtain ⟨C2, hC2⟩ := hp3C1
  have h3C2 : ¬ 3 ∣ C2 := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact pow_succ_padicValNat_not_dvd (p := 3) hx0
      ⟨2 ^ padicValNat 2 x * u, by
        conv_lhs => rw [hC1, hC2, hu]
        rw [pow_succ' (3 : ℕ)]
        ring⟩
  have hp13 : 13 ^ padicValNat 13 x ∣ x := pow_padicValNat_dvd
  have hc132 : Nat.Coprime (13 ^ padicValNat 13 x) (2 ^ padicValNat 2 x) :=
    ((by norm_num : Nat.Coprime 13 2).pow_left _).pow_right _
  have hc133 : Nat.Coprime (13 ^ padicValNat 13 x) (3 ^ padicValNat 3 x) :=
    ((by norm_num : Nat.Coprime 13 3).pow_left _).pow_right _
  have h13C1 : 13 ^ padicValNat 13 x ∣ C1 :=
    hc132.dvd_of_dvd_mul_left (by rw [← hC1]; exact hp13)
  have h13C2 : 13 ^ padicValNat 13 x ∣ C2 :=
    hc133.dvd_of_dvd_mul_left (by rw [← hC2]; exact h13C1)
  obtain ⟨C, hC3⟩ := h13C2
  have h13C : ¬ 13 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact Nat.not_succ_le_self (padicValNat 13 x)
      ((padicValNat_dvd_iff_le (p := 13) hx0).mp
        ⟨2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * u, by
          conv_lhs => rw [hC1, hC2, hC3, hu]
          rw [pow_succ' (13 : ℕ)]
          ring⟩)
  have h2C2 : ¬ 2 ∣ C2 :=
    fun h => h2C1 (by rw [hC2]; exact dvd_mul_of_dvd_right h _)
  have h2C : ¬ 2 ∣ C :=
    fun h => h2C2 (by rw [hC3]; exact dvd_mul_of_dvd_right h _)
  have h3C : ¬ 3 ∣ C :=
    fun h => h3C2 (by rw [hC3]; exact dvd_mul_of_dvd_right h _)
  exact ⟨padicValNat 2 x, padicValNat 3 x, padicValNat 13 x, C,
    ha2, he4, rfl, rfl, rfl, by
      conv_lhs => rw [hC1, hC2, hC3]
      ring, h2C, h3C, h13C⟩


/-! ### Stage 2 (t407): helpers, the residual predicate, the case tree,
the wiring. deep134_split + doubling_partner + the HthirteenDeep7p gate
+ main14. Compiled RC=0 zero-sorry zero-warning (t407 r4). -/

lemma hp2 (n : ℕ) (hn : 1 ≤ n) : Nat.totient (2 ^ n) = 2 ^ (n - 1) := by
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
  rw [show (2 : ℕ) - 1 = 1 by norm_num, Nat.mul_one]

lemma pow2_shift (a : ℕ) (ha : 1 ≤ a) : 2 ^ (a - 1) * 2 = 2 ^ a := by
  have h : a - 1 + 1 = a := by omega
  calc 2 ^ (a - 1) * 2 = 2 * 2 ^ (a - 1) := by ring
    _ = 2 ^ (a - 1 + 1) := by rw [pow_succ']
    _ = 2 ^ a := by rw [h]

lemma not_dvd_of_mul_left {p q n : ℕ} (hq : ¬ p ∣ q * n) : ¬ p ∣ n :=
  fun h => hq (by rw [Nat.mul_comm]; exact dvd_mul_of_dvd_left h q)

lemma coprime_mul_right {k m n : ℕ} (h1 : Nat.Coprime k m) (h2 : Nat.Coprime k n) :
    Nat.Coprime k (m * n) :=
  Nat.Coprime.symm (Nat.Coprime.mul_left (Nat.Coprime.symm h1) (Nat.Coprime.symm h2))

/-- p^k is coprime to any n it does not divide (p-power on the LEFT). -/
lemma cop_pow {p n : ℕ} (hp : Nat.Prime p) (h : ¬ p ∣ n) (k : ℕ) :
    Nat.Coprime (p ^ k) n :=
  (hp.coprime_iff_not_dvd.mpr h).pow_left k

lemma dvd_of_dvd_mul_right_of {p C x K : ℕ} (hdec : x = K * C) (h : p ∣ C) : p ∣ x := by
  rw [hdec]
  obtain ⟨w, hw⟩ := h
  use K * w
  rw [hw]
  ring

lemma coprime_2313 {a c e : ℕ} {C : ℕ}
    (h2 : ¬ 2 ∣ C) (h3 : ¬ 3 ∣ C) (h13 : ¬ 13 ∣ C) :
    Nat.Coprime (2 ^ a * 3 ^ c * 13 ^ e) C := by
  have p2 : Nat.Prime 2 := by norm_num
  have p3 : Nat.Prime 3 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  exact Nat.Coprime.mul_left
    (Nat.Coprime.mul_left
      ((p2.coprime_iff_not_dvd.mpr h2).pow_left a)
      ((p3.coprime_iff_not_dvd.mpr h3).pow_left c))
    ((p13.coprime_iff_not_dvd.mpr h13).pow_left e)

def resid134 (x : ℕ) : Prop :=
  13183 ^ 2 ∣ x
  ∨ 13183 ∣ x ∧ ¬ 13183 ^ 2 ∣ x ∧ 7 ∣ x ∧ 79 ∣ x
  ∨ 9 ∣ x ∧ ¬ 27 ∣ x ∧ 7 ∣ x ∧ (49 ∣ x ∨ 37 ∣ x)
  ∨ 27 ∣ x ∧ ¬ 81 ∣ x ∧ 19 ∣ x
  ∨ (13 ^ 6 ∣ x ∨ (13 ^ 5 ∣ x ∧ 342733 ∣ x)) ∧ (¬ 3 ∣ x ∨ 81 ∣ x)
    ∧ ¬ 13183 ∣ x

set_option maxHeartbeats 2400000 in
theorem deep134_split (x : ℕ) (hx : 0 < x) (h4 : 4 ∣ x) (h134 : 13 ^ 4 ∣ x) :
    resid134 x ∨ (∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient) := by
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  obtain ⟨a, c, e, C, ha2, he4, _ha_eq, hc_eq, he_eq, hdec, hC2, hC3, hC13⟩ :=
    extract2313 x hx h4 h134
  by_cases hk2 : 13183 ^ 2 ∣ x
  · exact Or.inl (Or.inl hk2)  -- R1
  by_cases hk1 : 13183 ∣ x
  · -- k = 1
    have h13183C : 13183 ∣ C := by
      have hdec' : 13183 ∣ 2 ^ a * 3 ^ c * 13 ^ e * C := by rw [← hdec]; exact hk1
      have hcop : Nat.Coprime 13183 (2 ^ a * 3 ^ c * 13 ^ e) :=
        coprime_mul_right
          (coprime_mul_right
            ((prime13183.coprime_iff_not_dvd.mpr (by norm_num : ¬ (13183 : ℕ) ∣ 2)).pow_right a)
            ((prime13183.coprime_iff_not_dvd.mpr (by norm_num : ¬ (13183 : ℕ) ∣ 3)).pow_right c))
          ((prime13183.coprime_iff_not_dvd.mpr (by norm_num : ¬ (13183 : ℕ) ∣ 13)).pow_right e)
      exact hcop.dvd_of_dvd_mul_left hdec'
    obtain ⟨C', hC'⟩ := h13183C
    have hC'13183 : ¬ 13183 ∣ C' := by
      intro h
      obtain ⟨u, hu⟩ := h
      have hsq : 13183 ^ 2 ∣ C := by use u; rw [hC', hu]; ring
      have hsqx : 13183 ^ 2 ∣ x := by
        obtain ⟨v, hv⟩ := hsq
        use 2 ^ a * 3 ^ c * 13 ^ e * v
        rw [hdec, hv]; ring
      exact hk2 hsqx
    have hC'2 : ¬ 2 ∣ C' := not_dvd_of_mul_left (by rwa [← hC'])
    have hC'3 : ¬ 3 ∣ C' := not_dvd_of_mul_left (by rwa [← hC'])
    have hC'13 : ¬ 13 ∣ C' := not_dvd_of_mul_left (by rwa [← hC'])
    have h13tail : Nat.Coprime 13 (2 ^ a * 3 ^ c * C') :=
      coprime_mul_right
        (coprime_mul_right
          ((by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr
            (by norm_num : ¬ (13 : ℕ) ∣ 2) |>.pow_right a)
          ((by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr
            (by norm_num : ¬ (13 : ℕ) ∣ 3) |>.pow_right c))
        ((by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr hC'13)
    have h13183tail : Nat.Coprime 13183 (2 ^ a * 3 ^ c * C') :=
      coprime_mul_right
        (coprime_mul_right
          ((prime13183.coprime_iff_not_dvd.mpr
            (by norm_num : ¬ (13183 : ℕ) ∣ 2)) |>.pow_right a)
          ((prime13183.coprime_iff_not_dvd.mpr
            (by norm_num : ¬ (13183 : ℕ) ∣ 3)) |>.pow_right c))
        (prime13183.coprime_iff_not_dvd.mpr hC'13183)
    have hdecK1 : x = (13 ^ e * 13183) * (2 ^ a * 3 ^ c * C') := by
      rw [hdec, hC']; ring
    by_cases h7 : 7 ∣ x
    · by_cases h79 : 79 ∣ x
      · exact Or.inl (Or.inr (Or.inl ⟨hk1, hk2, h7, h79⟩))  -- R2
      · -- K1 79-twin
        have h79C' : ¬ 79 ∣ C' := by
          intro h
          have hdecx : x = (2 ^ a * 3 ^ c * 13 ^ e * 13183) * C' := by
            rw [hdec, hC']; ring
          exact h79 (dvd_of_dvd_mul_right_of hdecx h)
        have hA : Nat.Coprime (13 ^ e * 13183) (2 ^ a * 3 ^ c * C') :=
          Nat.Coprime.mul_left (h13tail.pow_left e) h13183tail
        have h79tail : Nat.Coprime 79 (2 ^ a * 3 ^ c * C') :=
          coprime_mul_right
            (coprime_mul_right
              ((by norm_num : Nat.Prime 79).coprime_iff_not_dvd.mpr
                (by norm_num : ¬ (79 : ℕ) ∣ 2) |>.pow_right a)
              ((by norm_num : Nat.Prime 79).coprime_iff_not_dvd.mpr
                (by norm_num : ¬ (79 : ℕ) ∣ 3) |>.pow_right c))
            ((by norm_num : Nat.Prime 79).coprime_iff_not_dvd.mpr h79C')
        have hB : Nat.Coprime (79 * 13 ^ (e + 2)) (2 ^ a * 3 ^ c * C') :=
          Nat.Coprime.mul_left h79tail (h13tail.pow_left (e + 2))
        have hne : 13 ^ e * 13183 ≠ 79 * 13 ^ (e + 2) := by
          intro h
          have hp : 0 < (13 : ℕ) ^ e := pow_pos (by norm_num) e
          have hrb : 79 * 13 ^ (e + 2) = 13 ^ e * 13351 := by rw [pow_add]; ring
          rw [hrb] at h
          have h2 : 13183 = 13351 := Nat.eq_of_mul_eq_mul_left hp h
          norm_num at h2
        exact Or.inr (core_swap x hx (13 ^ e * 13183) (79 * 13 ^ (e + 2))
          (2 ^ a * 3 ^ c * C') hdecK1 (K1core79 e (Nat.le_trans (by decide : (1 : ℕ) ≤ 4) he4)) hA hB hne)
    · -- K1 7-twin
      have h7C' : ¬ 7 ∣ C' := by
        intro h
        have hdecx : x = (2 ^ a * 3 ^ c * 13 ^ e * 13183) * C' := by
          rw [hdec, hC']; ring
        exact h7 (dvd_of_dvd_mul_right_of hdecx h)
      have hA : Nat.Coprime (13 ^ e * 13183) (2 ^ a * 3 ^ c * C') :=
        Nat.Coprime.mul_left (h13tail.pow_left e) h13183tail
      have h7tail : Nat.Coprime 7 (2 ^ a * 3 ^ c * C') :=
        coprime_mul_right
          (coprime_mul_right
            ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr
              (by norm_num : ¬ (7 : ℕ) ∣ 2) |>.pow_right a)
            ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr
              (by norm_num : ¬ (7 : ℕ) ∣ 3) |>.pow_right c))
          ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr h7C')
      have hB : Nat.Coprime (7 * 13 ^ (e + 3)) (2 ^ a * 3 ^ c * C') :=
        Nat.Coprime.mul_left h7tail (h13tail.pow_left (e + 3))
      have hne : 13 ^ e * 13183 ≠ 7 * 13 ^ (e + 3) := by
        intro h
        have hp : 0 < (13 : ℕ) ^ e := pow_pos (by norm_num) e
        have hrb : 7 * 13 ^ (e + 3) = 13 ^ e * 15379 := by rw [pow_add]; ring
        rw [hrb] at h
        have h2 : 13183 = 15379 := Nat.eq_of_mul_eq_mul_left hp h
        norm_num at h2
      exact Or.inr (core_swap x hx (13 ^ e * 13183) (7 * 13 ^ (e + 3))
        (2 ^ a * 3 ^ c * C') hdecK1 (K1core7 e (Nat.le_trans (by decide : (1 : ℕ) ≤ 4) he4)) hA hB hne)
  · -- k = 0
    have h13183C : ¬ 13183 ∣ C := by
      intro h; exact hk1 (dvd_of_dvd_mul_right_of hdec h)
    by_cases h3 : 3 ^ 1 ∣ x
    · by_cases h9 : 3 ^ 2 ∣ x
      · by_cases h27 : 3 ^ 3 ∣ x
        · by_cases h81 : 3 ^ 4 ∣ x
          · -- c ≥ 4: e-split
            by_cases h135 : 13 ^ 5 ∣ x
            · by_cases h136 : 13 ^ 6 ∣ x
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨Or.inl h136, Or.inr h81, hk1⟩))))  -- R5 (e≥6)
              · have he5 : e = 5 := by
                  have h5 : 5 ≤ e := by
                    rw [he_eq]; exact (padicValNat_dvd_iff_le (p := 13) hx0).mp h135
                  have h6 : ¬ (6 ≤ e) := by
                    rw [he_eq]; exact (padicValNat_dvd_iff_le (p := 13) hx0).not.mp h136
                  exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp h6)) h5
                subst he5
                by_cases h342 : 342733 ∣ x
                · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨Or.inr ⟨h135, h342⟩, Or.inr h81, hk1⟩))))  -- R5
                · -- C4e5 partner
                  have h342C : ¬ 342733 ∣ C := by
                    intro h; exact h342 (dvd_of_dvd_mul_right_of hdec h)
                  have hdec' : x = (2 ^ a * 3 ^ c * 13 ^ 5) * C := by rw [hdec]
                  have hphi : Nat.totient (2 ^ a * 3 ^ c * 13 ^ 5)
                      = Nat.totient (2 ^ a * 3 ^ c * 342733) := by
                    have hc13 : Nat.Coprime (2 ^ a * 3 ^ c) (13 ^ 5) :=
                      Nat.Coprime.mul_left
                        (((by norm_num : Nat.Coprime (2 : ℕ) 13).pow_left a).pow_right 5)
                        (((by norm_num : Nat.Coprime (3 : ℕ) 13).pow_left c).pow_right 5)
                    have hc342 : Nat.Coprime (2 ^ a * 3 ^ c) 342733 :=
                      Nat.Coprime.mul_left
                        ((by norm_num : Nat.Coprime (2 : ℕ) 342733).pow_left a)
                        ((by norm_num : Nat.Coprime (3 : ℕ) 342733).pow_left c)
                    rw [Nat.totient_mul hc13, Nat.totient_mul hc342, phi135, phi342733]
                  have hA : Nat.Coprime (2 ^ a * 3 ^ c * 13 ^ 5) C :=
                    coprime_2313 hC2 hC3 hC13
                  have hB : Nat.Coprime (2 ^ a * 3 ^ c * 342733) C :=
                    Nat.Coprime.mul_left
                      (Nat.Coprime.mul_left
                        (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
                        (cop_pow (by norm_num : Nat.Prime 3) hC3 c))
                      (prime342733.coprime_iff_not_dvd.mpr h342C)
                  have hne : 2 ^ a * 3 ^ c * 13 ^ 5 ≠ 2 ^ a * 3 ^ c * 342733 := by
                    intro h
                    have hp : 0 < 2 ^ a * 3 ^ c := by positivity
                    have h2 : 13 ^ 5 = 342733 := Nat.eq_of_mul_eq_mul_left hp h
                    norm_num at h2
                  exact Or.inr (core_swap x hx (2 ^ a * 3 ^ c * 13 ^ 5)
                    (2 ^ a * 3 ^ c * 342733) C hdec' hphi hA hB hne)
            · have he4' : e = 4 := by
                have h5 : ¬ (5 ≤ e) := by
                  rw [he_eq]; exact (padicValNat_dvd_iff_le (p := 13) hx0).not.mp h135
                exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp h5)) he4
              subst he4'
              -- C4e4 partner: A = 2^a*3^c*13^4, B = 2^(a+1)*3^c*13183, tail = C
              have hdec' : x = (2 ^ a * 3 ^ c * 13 ^ 4) * C := by rw [hdec]
              have hphi : Nat.totient (2 ^ a * 3 ^ c * 13 ^ 4)
                  = Nat.totient (2 ^ (a + 1) * 3 ^ c * 13183) := by
                have hc2_3c : Nat.Coprime (2 ^ a) (3 ^ c) :=
                  ((by norm_num : Nat.Coprime 2 3).pow_left a).pow_right c
                have hc2_134 : Nat.Coprime (2 ^ a) (13 ^ 4) :=
                  ((by norm_num : Nat.Coprime 2 13).pow_left a).pow_right 4
                have hc21_3c : Nat.Coprime (2 ^ (a + 1)) (3 ^ c) :=
                  ((by norm_num : Nat.Coprime 2 3).pow_left (a + 1)).pow_right c
                have hc21_13183 : Nat.Coprime (2 ^ (a + 1)) 13183 :=
                  (by norm_num : Nat.Coprime 2 13183).pow_left (a + 1)
                have hc2_34 : Nat.Coprime (3 ^ c) (13 ^ 4) :=
                  ((by norm_num : Nat.Coprime (3 : ℕ) 13).pow_left c).pow_right 4
                have hc3_13183 : Nat.Coprime (3 ^ c) 13183 :=
                  (by norm_num : Nat.Coprime (3 : ℕ) 13183).pow_left c
                have hcA : Nat.Coprime (2 ^ a * 3 ^ c) (13 ^ 4) :=
                  Nat.Coprime.mul_left hc2_134 hc2_34
                have hcB : Nat.Coprime (2 ^ (a + 1) * 3 ^ c) 13183 :=
                  Nat.Coprime.mul_left hc21_13183 hc3_13183
                rw [Nat.totient_mul hcA, Nat.totient_mul hcB,
                  Nat.totient_mul hc2_3c, Nat.totient_mul hc21_3c,
                  hp2 a (Nat.le_trans (by decide : (1 : ℕ) ≤ 2) ha2),
                    hp2 (a + 1) (Nat.succ_le_succ (Nat.zero_le a)), phi134, phi13183]
                have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by
                  have h : a - 1 + 1 = a :=
                    Nat.sub_add_cancel (Nat.le_trans (by decide : (1 : ℕ) ≤ 2) ha2)
                  calc 2 ^ a = 2 ^ (a - 1 + 1) := by rw [h]
                    _ = 2 * 2 ^ (a - 1) := by rw [pow_succ']
                    _ = 2 ^ (a - 1) * 2 := by ring
                rw [Nat.add_sub_cancel a 1, h2a]
                ring
              have hA : Nat.Coprime (2 ^ a * 3 ^ c * 13 ^ 4) C :=
                coprime_2313 hC2 hC3 hC13
              have hB : Nat.Coprime (2 ^ (a + 1) * 3 ^ c * 13183) C :=
                Nat.Coprime.mul_left
                  (Nat.Coprime.mul_left
                    ((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr hC2 |>.pow_left (a + 1))
                    (cop_pow (by norm_num : Nat.Prime 3) hC3 c))
                  (prime13183.coprime_iff_not_dvd.mpr h13183C)
              have hne : 2 ^ a * 3 ^ c * 13 ^ 4 ≠ 2 ^ (a + 1) * 3 ^ c * 13183 := by
                intro h
                have hp : 0 < 2 ^ a * 3 ^ c := by positivity
                have hR : 2 ^ (a + 1) * 3 ^ c * 13183 = (2 ^ a * 3 ^ c) * 26366 := by
                  have : 2 ^ (a + 1) = 2 ^ a * 2 := by rw [pow_succ']; ring
                  rw [this]; ring
                rw [hR] at h
                have h2 : 13 ^ 4 = 26366 := Nat.eq_of_mul_eq_mul_left hp h
                norm_num at h2
              exact Or.inr (core_swap x hx (2 ^ a * 3 ^ c * 13 ^ 4)
                (2 ^ (a + 1) * 3 ^ c * 13183) C hdec' hphi hA hB hne)
          · -- c = 3
            have hc3 : c = 3 := by
              have h3' : 3 ≤ c := by
                rw [hc_eq]; exact (padicValNat_dvd_iff_le (p := 3) hx0).mp h27
              have h4' : ¬ (4 ≤ c) := by
                rw [hc_eq]; exact (padicValNat_dvd_iff_le (p := 3) hx0).not.mp h81
              exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp h4')) h3'
            subst hc3
            by_cases h19 : 19 ∣ x
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h27, h81, h19⟩))))  -- R4
            · -- C3 partner: A = 2^a*3^3*13^e, B = 2^a*19*13^e, tail = C
              have h19C : ¬ 19 ∣ C := by
                intro h; exact h19 (dvd_of_dvd_mul_right_of hdec h)
              have hdec' : x = (2 ^ a * 3 ^ 3 * 13 ^ e) * C := by rw [hdec]
              have hphi : Nat.totient (2 ^ a * 3 ^ 3 * 13 ^ e)
                  = Nat.totient (2 ^ a * 19 * 13 ^ e) := by
                have h27 : Nat.totient (3 ^ 3) = 18 := phi27
                have hc213 : Nat.Coprime (2 ^ a) (13 ^ e) :=
                  ((by norm_num : Nat.Coprime (2 : ℕ) 13).pow_left a).pow_right e
                have hc313 : Nat.Coprime (3 ^ 3) (13 ^ e) :=
                  ((by norm_num : Nat.Coprime (3 : ℕ) 13).pow_left 3).pow_right e
                have hc1 : Nat.Coprime (2 ^ a * 3 ^ 3) (13 ^ e) :=
                  Nat.Coprime.mul_left hc213 hc313
                have hc2 : Nat.Coprime (2 ^ a * 19) (13 ^ e) :=
                  Nat.Coprime.mul_left hc213
                    ((by norm_num : Nat.Prime 19).coprime_iff_not_dvd.mpr
                      (by norm_num : ¬ (19 : ℕ) ∣ 13) |>.pow_right e)
                have hc3' : Nat.Coprime (2 ^ a) (3 ^ 3) :=
                  ((by norm_num : Nat.Coprime 2 3).pow_left a).pow_right 3
                have hc4 : Nat.Coprime (2 ^ a) 19 :=
                  (by norm_num : Nat.Coprime 2 19).pow_left a
                rw [Nat.totient_mul hc1, Nat.totient_mul hc2,
                  Nat.totient_mul hc3', Nat.totient_mul hc4, h27, phi19]
              have hA : Nat.Coprime (2 ^ a * 3 ^ 3 * 13 ^ e) C :=
                coprime_2313 hC2 hC3 hC13
              have hB : Nat.Coprime (2 ^ a * 19 * 13 ^ e) C :=
                Nat.Coprime.mul_left
                  (Nat.Coprime.mul_left
                    (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
                    ((by norm_num : Nat.Prime 19).coprime_iff_not_dvd.mpr h19C))
                  (cop_pow (by norm_num : Nat.Prime 13) hC13 e)
              have hne : 2 ^ a * 3 ^ 3 * 13 ^ e ≠ 2 ^ a * 19 * 13 ^ e := by
                intro h
                have h13 : 0 < 13 ^ e := by positivity
                have h2a : 0 < 2 ^ a := by positivity
                have s1 : 2 ^ a * 3 ^ 3 = 2 ^ a * 19 :=
                  Nat.eq_of_mul_eq_mul_right h13 h
                have s2 : 3 ^ 3 = 19 := Nat.eq_of_mul_eq_mul_left h2a s1
                norm_num at s2
              exact Or.inr (core_swap x hx (2 ^ a * 3 ^ 3 * 13 ^ e) (2 ^ a * 19 * 13 ^ e) C
                hdec' hphi hA hB hne)
        · -- c = 2
          have hc2 : c = 2 := by
            have h2' : 2 ≤ c := by
              rw [hc_eq]; exact (padicValNat_dvd_iff_le (p := 3) hx0).mp h9
            have h3' : ¬ (3 ≤ c) := by
              rw [hc_eq]; exact (padicValNat_dvd_iff_le (p := 3) hx0).not.mp h27
            exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp h3')) h2'
          subst hc2
          by_cases h7 : 7 ∣ x
          · by_cases h49 : 7 ^ 2 ∣ x
            · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨h9, h27, h7, Or.inl h49⟩)))  -- R3
            · by_cases h37 : 37 ∣ x
              · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨h9, h27, h7, Or.inr h37⟩)))  -- R3
              · -- 63↔37 partner (c=2, 7||x, 37-free, k=0)
                have h49n : ¬ 7 ^ 2 ∣ x := h49
                have h37n : ¬ 37 ∣ x := h37
                have h7C : 7 ∣ C := by
                  have hdec' : 7 ∣ 2 ^ a * 3 ^ 2 * 13 ^ e * C := by rw [← hdec]; exact h7
                  have hcop : Nat.Coprime 7 (2 ^ a * 3 ^ 2 * 13 ^ e) :=
                    coprime_mul_right
                      (coprime_mul_right
                        ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr
                          (by norm_num : ¬ (7 : ℕ) ∣ 2) |>.pow_right a)
                        ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr
                          (by norm_num : ¬ (7 : ℕ) ∣ 3) |>.pow_right 2))
                      ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr
                        (by norm_num : ¬ (7 : ℕ) ∣ 13) |>.pow_right e)
                  exact hcop.dvd_of_dvd_mul_left hdec'
                obtain ⟨D, hD⟩ := h7C  -- C = 7 * D
                have hD7 : ¬ 7 ∣ D := by
                  intro h
                  have h49C : 7 ^ 2 ∣ C := by
                    obtain ⟨u, hu⟩ := h
                    use u; rw [hD, hu]; ring
                  have h49x : 7 ^ 2 ∣ x := by
                    obtain ⟨v, hv⟩ := h49C
                    use 2 ^ a * 3 ^ 2 * 13 ^ e * v
                    rw [hdec, hv]; ring
                  exact h49n h49x
                have hD2 : ¬ 2 ∣ D := not_dvd_of_mul_left (by rwa [← hD])
                have hD3 : ¬ 3 ∣ D := not_dvd_of_mul_left (by rwa [← hD])
                have hD13 : ¬ 13 ∣ D := not_dvd_of_mul_left (by rwa [← hD])
                have h37C : ¬ 37 ∣ C := by
                  intro h; exact h37n (dvd_of_dvd_mul_right_of hdec h)
                have h37D : ¬ 37 ∣ D := not_dvd_of_mul_left (by rwa [← hD])
                have hdec' : x = (2 ^ a * 63 * 13 ^ e) * D := by
                  rw [hdec, hD]; ring
                have hphi : Nat.totient (2 ^ a * 63 * 13 ^ e)
                    = Nat.totient (2 ^ a * 37 * 13 ^ e) := by
                  have hc2_63 : Nat.Coprime (2 ^ a) 63 :=
                    (by norm_num : Nat.Coprime 2 63).pow_left a
                  have hc2_37 : Nat.Coprime (2 ^ a) 37 :=
                    (by norm_num : Nat.Coprime 2 37).pow_left a
                  have hc2_13 : Nat.Coprime (2 ^ a) (13 ^ e) :=
                    ((by norm_num : Nat.Coprime 2 13).pow_left a).pow_right e
                  have hc63_13 : Nat.Coprime 63 (13 ^ e) :=
                    (by norm_num : Nat.Coprime 63 13).pow_right e
                  have hc37_13 : Nat.Coprime 37 (13 ^ e) :=
                    (by norm_num : Nat.Coprime 37 13).pow_right e
                  have hcA : Nat.Coprime (2 ^ a * 63) (13 ^ e) :=
                    Nat.Coprime.mul_left hc2_13 hc63_13
                  have hcB : Nat.Coprime (2 ^ a * 37) (13 ^ e) :=
                    Nat.Coprime.mul_left hc2_13 hc37_13
                  rw [Nat.totient_mul hcA, Nat.totient_mul hcB,
                    Nat.totient_mul hc2_63, Nat.totient_mul hc2_37, phi63, phi37]
                have hA : Nat.Coprime (2 ^ a * 63 * 13 ^ e) D := by
                  have h2 : Nat.Coprime (2 ^ a) D :=
                    cop_pow (by norm_num : Nat.Prime 2) hD2 a
                  have h63 : Nat.Coprime 63 D := by
                    have h3 : Nat.Coprime (3 ^ 2) D :=
                      cop_pow (by norm_num : Nat.Prime 3) hD3 2
                    have h7 : Nat.Coprime 7 D :=
                      (by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr hD7
                    have : Nat.Coprime (3 ^ 2 * 7) D := Nat.Coprime.mul_left h3 h7
                    simpa [show (63 : ℕ) = 3 ^ 2 * 7 by norm_num] using this
                  have h13 : Nat.Coprime (13 ^ e) D :=
                    cop_pow (by norm_num : Nat.Prime 13) hD13 e
                  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left h2 h63) h13
                have hB : Nat.Coprime (2 ^ a * 37 * 13 ^ e) D :=
                  Nat.Coprime.mul_left
                    (Nat.Coprime.mul_left
                      (cop_pow (by norm_num : Nat.Prime 2) hD2 a)
                      ((by norm_num : Nat.Prime 37).coprime_iff_not_dvd.mpr h37D))
                    (cop_pow (by norm_num : Nat.Prime 13) hD13 e)
                have hne : 2 ^ a * 63 * 13 ^ e ≠ 2 ^ a * 37 * 13 ^ e := by
                  intro h
                  have h13 : 0 < 13 ^ e := by positivity
                  have h2a : 0 < 2 ^ a := by positivity
                  have s1 : 2 ^ a * 63 = 2 ^ a * 37 :=
                    Nat.eq_of_mul_eq_mul_right h13 h
                  have s2 : 63 = 37 := Nat.eq_of_mul_eq_mul_left h2a s1
                  norm_num at s2
                exact Or.inr (core_swap x hx (2 ^ a * 63 * 13 ^ e) (2 ^ a * 37 * 13 ^ e) D
                  hdec' hphi hA hB hne)
          · -- C2 partner (c=2, 7-free)
            have h7C : ¬ 7 ∣ C := by
              intro h; exact h7 (dvd_of_dvd_mul_right_of hdec h)
            have hdec' : x = (2 ^ a * 3 ^ 2 * 13 ^ e) * C := by rw [hdec]
            have hphi : Nat.totient (2 ^ a * 3 ^ 2 * 13 ^ e)
                = Nat.totient (2 ^ a * 7 * 13 ^ e) := by
              have h9 : Nat.totient (3 ^ 2) = 6 := phi9
              have hc213 : Nat.Coprime (2 ^ a) (13 ^ e) :=
                ((by norm_num : Nat.Coprime (2 : ℕ) 13).pow_left a).pow_right e
              have hc313 : Nat.Coprime (3 ^ 2) (13 ^ e) :=
                ((by norm_num : Nat.Coprime (3 : ℕ) 13).pow_left 2).pow_right e
              have hc1 : Nat.Coprime (2 ^ a * 3 ^ 2) (13 ^ e) :=
                Nat.Coprime.mul_left hc213 hc313
              have hc2 : Nat.Coprime (2 ^ a * 7) (13 ^ e) :=
                Nat.Coprime.mul_left hc213
                  ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr
                    (by norm_num : ¬ (7 : ℕ) ∣ 13) |>.pow_right e)
              have hc3 : Nat.Coprime (2 ^ a) (3 ^ 2) :=
                ((by norm_num : Nat.Coprime 2 3).pow_left a).pow_right 2
              have hc4 : Nat.Coprime (2 ^ a) 7 :=
                (by norm_num : Nat.Coprime 2 7).pow_left a
              rw [Nat.totient_mul hc1, Nat.totient_mul hc2,
                Nat.totient_mul hc3, Nat.totient_mul hc4, h9, phi7]
            have hA : Nat.Coprime (2 ^ a * 3 ^ 2 * 13 ^ e) C :=
              coprime_2313 hC2 hC3 hC13
            have hB : Nat.Coprime (2 ^ a * 7 * 13 ^ e) C :=
              Nat.Coprime.mul_left
                (Nat.Coprime.mul_left
                  (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
                  ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr h7C))
                (cop_pow (by norm_num : Nat.Prime 13) hC13 e)
            have hne : 2 ^ a * 3 ^ 2 * 13 ^ e ≠ 2 ^ a * 7 * 13 ^ e := by
              intro h
              have h13 : 0 < 13 ^ e := by positivity
              have h2a : 0 < 2 ^ a := by positivity
              have s1 : 2 ^ a * 3 ^ 2 = 2 ^ a * 7 :=
                Nat.eq_of_mul_eq_mul_right h13 h
              have s2 : 3 ^ 2 = 7 := Nat.eq_of_mul_eq_mul_left h2a s1
              norm_num at s2
            exact Or.inr (core_swap x hx (2 ^ a * 3 ^ 2 * 13 ^ e) (2 ^ a * 7 * 13 ^ e) C
              hdec' hphi hA hB hne)
      · -- c = 1: C1 partner (3-freeze), A = 2^a*3*13^e, B = 2^(a+1)*13^e, tail = C
        have hc1 : c = 1 := by
          have h1' : 1 ≤ c := by
            rw [hc_eq]; exact (padicValNat_dvd_iff_le (p := 3) hx0).mp h3
          have h2' : ¬ (2 ≤ c) := by
            rw [hc_eq]; exact (padicValNat_dvd_iff_le (p := 3) hx0).not.mp h9
          exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp h2')) h1'
        subst hc1
        have hdec' : x = (2 ^ a * 3 * 13 ^ e) * C := by rw [hdec]; ring
        have hphi : Nat.totient (2 ^ a * 3 * 13 ^ e)
            = Nat.totient (2 ^ (a + 1) * 13 ^ e) := by
          have hc23 : Nat.Coprime (2 ^ a) 3 := (by norm_num : Nat.Coprime 2 3).pow_left a
          have hc2_13 : Nat.Coprime (2 ^ a) (13 ^ e) :=
            ((by norm_num : Nat.Coprime 2 13).pow_left a).pow_right e
          have hc21_13 : Nat.Coprime (2 ^ (a + 1)) (13 ^ e) :=
            ((by norm_num : Nat.Coprime 2 13).pow_left (a + 1)).pow_right e
          have hc313 : Nat.Coprime (3 : ℕ) (13 ^ e) :=
            (by norm_num : Nat.Coprime (3 : ℕ) 13).pow_right e
          have hc23_13 : Nat.Coprime (2 ^ a * 3) (13 ^ e) :=
            Nat.Coprime.mul_left hc2_13 hc313
          rw [Nat.totient_mul hc23_13, Nat.totient_mul hc21_13,
            Nat.totient_mul hc23,
            hp2 a (Nat.le_trans (by decide : (1 : ℕ) ≤ 2) ha2),
            hp2 (a + 1) (Nat.succ_le_succ (Nat.zero_le a)),
            phi3, pow2_shift a (Nat.le_trans (by decide : (1 : ℕ) ≤ 2) ha2),
            Nat.add_sub_cancel a 1]
        have hA : Nat.Coprime (2 ^ a * 3 * 13 ^ e) C :=
          Nat.Coprime.mul_left
            (Nat.Coprime.mul_left
              (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
              (cop_pow (by norm_num : Nat.Prime 3) hC3 1))
            (cop_pow (by norm_num : Nat.Prime 13) hC13 e)
        have hB : Nat.Coprime (2 ^ (a + 1) * 13 ^ e) C :=
          Nat.Coprime.mul_left
            ((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr hC2 |>.pow_left (a + 1))
            (cop_pow (by norm_num : Nat.Prime 13) hC13 e)
        have hne : 2 ^ a * 3 * 13 ^ e ≠ 2 ^ (a + 1) * 13 ^ e := by
          intro h
          have hp : 0 < 13 ^ e := by positivity
          have h2a : 0 < 2 ^ a := by positivity
          have s1 : 2 ^ a * 3 = 2 ^ (a + 1) := Nat.eq_of_mul_eq_mul_right hp h
          have : 2 ^ (a + 1) = 2 ^ a * 2 := by rw [pow_succ']; ring
          rw [this] at s1
          have s2 : 3 = 2 := Nat.eq_of_mul_eq_mul_left h2a s1
          norm_num at s2
        exact Or.inr (core_swap x hx (2 ^ a * 3 * 13 ^ e) (2 ^ (a + 1) * 13 ^ e) C
          hdec' hphi hA hB hne)
    · -- c = 0
      have hc0 : c = 0 := by
        have h1' : ¬ (1 ≤ c) := by
          rw [hc_eq]; exact (padicValNat_dvd_iff_le (p := 3) hx0).not.mp h3
        exact Nat.lt_one_iff.mp (Nat.not_le.mp h1')
      subst hc0
      by_cases h135 : 13 ^ 5 ∣ x
      · by_cases h136 : 13 ^ 6 ∣ x
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨Or.inl h136, Or.inl h3, hk1⟩))))  -- R5 (e≥6, ¬3)
        · have he5 : e = 5 := by
            have h5 : 5 ≤ e := by
              rw [he_eq]; exact (padicValNat_dvd_iff_le (p := 13) hx0).mp h135
            have h6 : ¬ (6 ≤ e) := by
              rw [he_eq]; exact (padicValNat_dvd_iff_le (p := 13) hx0).not.mp h136
            exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp h6)) h5
          subst he5
          by_cases h342 : 342733 ∣ x
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨Or.inr ⟨h135, h342⟩, Or.inl h3, hk1⟩))))  -- R5
          · -- C0e5 partner
            have h342C : ¬ 342733 ∣ C := by
              intro h; exact h342 (dvd_of_dvd_mul_right_of hdec h)
            have hdec' : x = (2 ^ a * 13 ^ 5) * C := by rw [hdec]; ring
            have hphi : Nat.totient (2 ^ a * 13 ^ 5) = Nat.totient (2 ^ a * 342733) := by
              have hc : Nat.Coprime (2 ^ a) (13 ^ 5) :=
                ((by norm_num : Nat.Coprime 2 13).pow_left a).pow_right 5
              have hc' : Nat.Coprime (2 ^ a) 342733 :=
                (by norm_num : Nat.Coprime 2 342733).pow_left a
              rw [Nat.totient_mul hc, Nat.totient_mul hc', phi135, phi342733]
            have hA : Nat.Coprime (2 ^ a * 13 ^ 5) C :=
              Nat.Coprime.mul_left
                (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
                (cop_pow (by norm_num : Nat.Prime 13) hC13 5)
            have hB : Nat.Coprime (2 ^ a * 342733) C :=
              Nat.Coprime.mul_left
                (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
                (prime342733.coprime_iff_not_dvd.mpr h342C)
            have hne : 2 ^ a * 13 ^ 5 ≠ 2 ^ a * 342733 := by
              intro h
              have hp : 0 < 2 ^ a := by positivity
              have h2 : 13 ^ 5 = 342733 := Nat.eq_of_mul_eq_mul_left hp h
              norm_num at h2
            exact Or.inr (core_swap x hx (2 ^ a * 13 ^ 5) (2 ^ a * 342733) C
              hdec' hphi hA hB hne)
      · have he4' : e = 4 := by
          have h5 : ¬ (5 ≤ e) := by
            rw [he_eq]; exact (padicValNat_dvd_iff_le (p := 13) hx0).not.mp h135
          exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp h5)) he4
        subst he4'
        -- C0e4 partner
        have hdec' : x = (2 ^ a * 13 ^ 4) * C := by rw [hdec]; ring
        have hphi : Nat.totient (2 ^ a * 13 ^ 4) = Nat.totient (2 ^ a * (3 * 13183)) := by
          have hc : Nat.Coprime (2 ^ a) (13 ^ 4) :=
            ((by norm_num : Nat.Coprime 2 13).pow_left a).pow_right 4
          have hc' : Nat.Coprime (2 ^ a) (3 * 13183) :=
            coprime_mul_right
              ((by norm_num : Nat.Coprime 2 3).pow_left a)
              ((by norm_num : Nat.Coprime 2 13183).pow_left a)
          rw [Nat.totient_mul hc, Nat.totient_mul hc', phi134, phi3times13183]
        have hA : Nat.Coprime (2 ^ a * 13 ^ 4) C :=
          Nat.Coprime.mul_left
            (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
            (cop_pow (by norm_num : Nat.Prime 13) hC13 4)
        have hB : Nat.Coprime (2 ^ a * (3 * 13183)) C :=
          Nat.Coprime.mul_left
            (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
            (Nat.Coprime.mul_left
              ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr hC3)
              (prime13183.coprime_iff_not_dvd.mpr h13183C))
        have hne : 2 ^ a * 13 ^ 4 ≠ 2 ^ a * (3 * 13183) := by
          intro h
          have hp : 0 < 2 ^ a := by positivity
          have h2 : 13 ^ 4 = 3 * 13183 := Nat.eq_of_mul_eq_mul_left hp h
          norm_num at h2
        exact Or.inr (core_swap x hx (2 ^ a * 13 ^ 4) (2 ^ a * (3 * 13183)) C
          hdec' hphi hA hB hne)

lemma phi2 : Nat.totient 2 = 1 := by decide

/-- The doubling swap: 13^4 | x with ¬4 | x (v2(x) ≤ 1) always has a
partner, via phi(2n) = phi(n) for odd n. -/
lemma doubling_partner (x : ℕ) (hx : 0 < x) (h4n : ¬ 4 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  by_cases h2 : 2 ∣ x
  · obtain ⟨m, hm⟩ := h2  -- x = 2 * m
    use m
    have hm1 : 0 < m := by
      by_contra h
      have h0 : m = 0 := by omega
      have : x = 0 := by rw [hm, h0]
      omega
    have hm_odd : ¬ 2 ∣ m := by
      intro h
      obtain ⟨u, hu⟩ := h
      exact h4n (by use u; rw [hm, hu]; ring)
    have hcop : Nat.Coprime 2 m :=
      (by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr hm_odd
    refine ⟨hm1, ?_, ?_⟩
    · intro h
      rw [hm] at h
      have h0 : m = 0 := by omega
      rw [h0] at hm1
      exact Nat.lt_irrefl 0 hm1
    · rw [hm, Nat.totient_mul hcop, phi2]; exact (Nat.one_mul _).symm
  · use 2 * x
    have hcop : Nat.Coprime 2 x :=
      (by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2
    refine ⟨by positivity, ?_, ?_⟩
    · intro h; omega
    · rw [Nat.totient_mul hcop, phi2]; exact Nat.one_mul _

/-- HthirteenDeep7p: the nine-disjunct stub with the 13^4-world collapsed
into (13^4 | x, 4 | x, resid134 x). -/
def HthirteenDeep7p : Prop :=
  ∀ x : ℕ, 0 < x →
    (13 ^ 4 ∣ x ∧ 4 ∣ x ∧ resid134 x
     ∨ 24337 ∣ x
     ∨ 157 ^ 2 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 157 ^ 2 ∣ x ∧ 342733 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 342733 ^ 2 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 1873 ∣ x
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ 13 ∣ x ∧ ¬ 13 ^ 2 ∣ x
       ∧ 157 ∣ x ∧ ¬ 157 ^ 2 ∣ x ∧ 1873 ∣ x ∧ 4 ∣ x
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ ¬ 13 ∣ x ∧ ¬ 157 ∣ x
       ∧ 4 ∣ x ∧ ¬ 8 ∣ x ∧ 3 ∣ x ∧ 27 ∣ x
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ ¬ 13 ^ 4 ∣ x ∧ 13 ^ 3 ∣ x
       ∧ 3 ∣ x ∧ ¬ 157 ∣ x ∧ 4 ∣ x ∧ 7 ∣ x ∧ (¬ 8 ∣ x ∨ ¬ 9 ∣ x)) →
      ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

theorem shrink14 (h : HthirteenDeep7p) :
    OMA.R_oeis_a014197_R1_H2_R1_H2_R13.HthirteenDeep7 := by
  intro x hx hd
  rcases hd with h134 | h24337 | h157sq | hc4 | hc5 | hc6 | hc7 | hc8 | hc9
  · -- D1: 13^4 | x. Split on 4 | x.
    by_cases h4 : 4 ∣ x
    · rcases deep134_split x hx h4 h134 with hres | hy
      · exact h x hx (Or.inl ⟨h134, h4, hres⟩)
      · exact hy
    · exact doubling_partner x hx h4
  · exact h x hx (Or.inr (Or.inl h24337))
  · exact h x hx (Or.inr (Or.inr (Or.inl h157sq)))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inl hc4))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc5)))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc6))))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl hc7)))))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl hc8))))))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr hc9))))))))

theorem main14 : HthirteenDeep7p →
    OMA.R_oeis_a014197_R1_H2_R1_H2_R3.Hdeep →
    OMA.R_oeis_a014197_R1_H2_R1.H2 :=
  fun h7p hdeep =>
    OMA.R_oeis_a014197_R1_H2_R1_H2_R13.main13 (shrink14 h7p) hdeep


end OMA.R_oeis_a014197_R1_H2_R1_H2_R14
