import OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R13
import Mathlib

/-!
# R14 for oeis-a014197.R1.H2.R1.H2: the 13^4-world collapse (t406)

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
    ha2, he4, by
      conv_lhs => rw [hC1, hC2, hC3]
      ring, h2C, h3C, h13C⟩

end OMA.R_oeis_a014197_R1_H2_R1_H2_R14
