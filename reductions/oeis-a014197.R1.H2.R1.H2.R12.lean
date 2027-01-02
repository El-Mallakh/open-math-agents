import OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R11
import Mathlib

/-!
# R12 for oeis-a014197.R1.H2.R1.H2: the parity shrink + the corner kills
# (t404)

Credit: @El-Mallakh.

Three moves on top of R11 (t403):

1. PARITY SHRINK. R11's residuals R5 and R6 both carry `¬ 4 ∣ x` - but
   S6/S7 (partner_double / partner_half) close EVERY ¬4∣x world by a
   parity case split (¬2∣x gives y = 2x; 2∣∣x gives y = x/2). R11's
   routing parked those worlds as residuals without trying the parity
   closures. HthirteenDeep5 (12 disjuncts) therefore shrinks to the
   TEN-disjunct HthirteenDeep6: R5/R6 vanish; R1/R4 sharpen with
   `∧ 4 ∣ x`.

2. R3-CORNER KILL. In the R3 world (¬13, ¬157, 4∣x, 3∣x) the 2-adic
   block swaps close everything except the (v2 = 2, v3 ≥ 3) corner:
   F1: φ(2^a·3) = φ(2^(a+1)) (a ≥ 2);
   L2: φ(2²·3²) = φ(13);
   F2: φ(2^a·3^c) = φ(2^(a-2)·13·3^(c-1)) (a ≥ 3, c ≥ 2).
   c = 1 closes for every a ≥ 2 (F1); c = 2 closes for every a ≥ 2
   (a = 2 -> L2, a ≥ 3 -> F2); c ≥ 3 closes for a ≥ 3 (F2). The
   residual sharpens to R3corner = [2029²∣x, ¬24337, ¬13, ¬157, 4∣x,
   ¬8∣x, 3∣x, 27∣x].

3. R2 GATE-CORNER KILL (the t404 B-absorption probes). Two NEW
   symbolic phi-twin families (probe-verified over grids a = 2..10,
   c = 1..6 before kernelization):
   W2a: φ(2^a·3^c·13³·157) = φ(2^(a+2)·3^(c+1)·13⁴) (a ≥ 2, c ≥ 1)
     - ratio 316368/316368, the banked S4 core;
   W2b: φ(2^a·7·13³·157) = φ(2^(a-1)·157·24337) (a ≥ 2) - 24337 is a
     never-prime of the R2 world; 157 absorbed exactly.
   The 3∣x half of R2 closes for EVERY c; the 7-only half closes for
   7∣∣x. The residual sharpens to R2corner = [2029²∣x, ¬24337, ¬13⁴,
   13³∣x, 157∣∣x, 4∣x, ¬3∣x, 49∣x].

R1 stays (probe-verified dead at absorption depth 2), R4 stays whole
(its families close everything except (v2 = 2, 13³∣x, 27∣x) - t405).

All φ identities probe-verified in .oma/scratch/probe_t404.lean
(RC=0, zero warnings) BEFORE this file, per the standing lesson.
-/

namespace OMA.R_oeis_a014197_R1_H2_R1_H2_R12

open OMA.R_oeis_a014197_R1_H2_R1_H2_R11 (partner_double partner_half)

open OMA.R_oeis_a014197_R1_H2_R1_H2_R6 (swap_general)

set_option linter.style.haveILetI false

/-- F1: the 2-adic swap 2^a·3 <-> 2^(a+1) (both phi = 2^a), a >= 2. -/
lemma phi_f1 (a : ℕ) (ha : 2 ≤ a) :
    Nat.totient (2 ^ a * 3) = Nat.totient (2 ^ (a + 1)) := by
  rw [Nat.totient_mul ((by norm_num : Nat.Coprime 2 3).pow_left a),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < a),
    Nat.totient_prime (by norm_num : Nat.Prime 3),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < a + 1),
    show (a + 1 - 1 : ℕ) = a by omega,
    show a = (a - 1) + 1 by omega, pow_add (2 : ℕ),
    show (a - 1 + 1 - 1 : ℕ) = a - 1 by omega]
  ring

/-- L2: φ(2²·3²) = φ(13) = 12. -/
lemma phi_l2 : Nat.totient (2 ^ 2 * 3 ^ 2) = Nat.totient 13 := by
  rw [Nat.totient_mul ((by norm_num : Nat.Coprime (2 ^ 2) 3).pow_right 2),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num : 0 < 2),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num : 0 < 2),
    Nat.totient_prime (by norm_num : Nat.Prime 13)]
  norm_num

/-- F2: φ(2^a·3^c) = φ(2^(a-2)·13·3^(c-1)) (both = 2^a·3^(c-1)),
a >= 3, c >= 2. Uses the never-prime 13 of the R3 world. -/
lemma phi_f2 (a c : ℕ) (ha : 3 ≤ a) (hc : 2 ≤ c) :
    Nat.totient (2 ^ a * 3 ^ c)
      = Nat.totient (2 ^ (a - 2) * 13 * 3 ^ (c - 1)) := by
  obtain ⟨b, hb⟩ : ∃ b, a = b + 3 := ⟨a - 3, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
  subst hb
  subst hd
  rw [show b + 3 - 2 = b + 1 by omega, show d + 2 - 1 = d + 1 by omega]
  have h23 : Nat.Coprime (2 ^ (b + 3)) (3 ^ (d + 2)) :=
    (((by norm_num : Nat.Coprime 2 3).pow_right (d + 2)).pow_left (b + 3))
  have hR : Nat.Coprime (2 ^ (b + 1) * 13) (3 ^ (d + 1)) :=
    Nat.Coprime.mul_left
      ((((by norm_num : Nat.Coprime 2 3).pow_right (d + 1)).pow_left (b + 1)))
      ((by norm_num : Nat.Coprime 13 3).pow_right (d + 1))
  have hR2 : Nat.Coprime (2 ^ (b + 1)) 13 :=
    (by norm_num : Nat.Coprime 2 13).pow_left (b + 1)
  rw [Nat.totient_mul h23,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 3),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < d + 2),
    Nat.totient_mul hR,
    Nat.totient_mul hR2,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 1),
    Nat.totient_prime (by norm_num : Nat.Prime 13),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < d + 1),
    show (b + 3 - 1 : ℕ) = b + 2 by omega,
    show (d + 2 - 1 : ℕ) = d + 1 by omega,
    show (b + 1 - 1 : ℕ) = b by omega,
    show (d + 1 - 1 : ℕ) = d by omega,
    pow_add (2 : ℕ) b 2, pow_add (3 : ℕ) d 1]
  ring

/-- W2a family: φ(2^a·3^c·13³·157) = φ(2^(a+2)·3^(c+1)·13⁴)
(both = 2^(a+2)·3^c·105456), a >= 2, c >= 1. -/
lemma phi_w2a (a c : ℕ) (ha : 2 ≤ a) (hc : 1 ≤ c) :
    Nat.totient (2 ^ a * 3 ^ c * 13 ^ 3 * 157)
      = Nat.totient (2 ^ (a + 2) * 3 ^ (c + 1) * 13 ^ 4) := by
  have h2_157 : Nat.Coprime (2 ^ a) 157 :=
    (by norm_num : Nat.Coprime 2 157).pow_left a
  have h3_157 : Nat.Coprime (3 ^ c) 157 :=
    (by norm_num : Nat.Coprime 3 157).pow_left c
  have h13_157 : Nat.Coprime (13 ^ 3) 157 :=
    (by norm_num : Nat.Coprime 13 157).pow_left 3
  have h23_13 : Nat.Coprime (2 ^ a * 3 ^ c) (13 ^ 3) :=
    Nat.Coprime.mul_left
      ((((by norm_num : Nat.Coprime 2 13).pow_left a).pow_right 3))
      ((((by norm_num : Nat.Coprime 3 13).pow_left c).pow_right 3))
  have hcL : Nat.Coprime (2 ^ a * 3 ^ c * 13 ^ 3) 157 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left h2_157 h3_157) h13_157
  have h23R : Nat.Coprime (2 ^ (a + 2) * 3 ^ (c + 1)) (13 ^ 4) :=
    Nat.Coprime.mul_left
      ((((by norm_num : Nat.Coprime 2 13).pow_left (a + 2)).pow_right 4))
      ((((by norm_num : Nat.Coprime 3 13).pow_left (c + 1)).pow_right 4))
  have h23 : Nat.Coprime (2 ^ (a + 2)) (3 ^ (c + 1)) :=
    (((by norm_num : Nat.Coprime 2 3).pow_right (c + 1)).pow_left (a + 2))
  have h23L : Nat.Coprime (2 ^ a) (3 ^ c) :=
    (((by norm_num : Nat.Coprime 2 3).pow_right c).pow_left a)
  rw [Nat.totient_mul hcL,
    Nat.totient_mul h23_13,
    Nat.totient_mul h23L,
    Nat.totient_mul h23R,
    Nat.totient_mul h23,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < a),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < c),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num : 0 < 3),
    Nat.totient_prime (by norm_num : Nat.Prime 157),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < a + 2),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < c + 1),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num : 0 < 4),
    show (a + 2 - 1 : ℕ) = a + 1 by omega,
    show (c + 1 - 1 : ℕ) = c by omega,
    show (3 : ℕ) - 1 = 2 by norm_num, show (4 : ℕ) - 1 = 3 by norm_num,
    show a + 1 = (a - 1) + 2 by omega, pow_add (2 : ℕ)]
  conv_rhs => rw [show (c : ℕ) = (c - 1) + 1 by omega, pow_add (3 : ℕ)]
  ring

/-- W2b family: φ(2^a·7·13³·157) = φ(2^(a-1)·157·24337)
(both = 2^a·949104), a >= 2. 24337 is a never-prime of the R2 world. -/
lemma phi_w2b (a : ℕ) (ha : 2 ≤ a) :
    Nat.totient (2 ^ a * 7 * 13 ^ 3 * 157)
      = Nat.totient (2 ^ (a - 1) * 157 * 24337) := by
  obtain ⟨b, hb⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  subst hb
  rw [show b + 2 - 1 = b + 1 by omega]
  have h2_157 : Nat.Coprime (2 ^ (b + 2) * 7 * 13 ^ 3) 157 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        ((by norm_num : Nat.Coprime 2 157).pow_left (b + 2))
        (by norm_num : Nat.Coprime 7 157))
      ((by norm_num : Nat.Coprime (13:ℕ) 157).pow_left 3)
  have h23_13 : Nat.Coprime (2 ^ (b + 2) * 7) (13 ^ 3) :=
    Nat.Coprime.mul_left
      (((by norm_num : Nat.Coprime 2 13).pow_left (b + 2)).pow_right 3)
      ((by norm_num : Nat.Coprime 7 13).pow_right 3)
  have h27 : Nat.Coprime (2 ^ (b + 2)) 7 :=
    (by norm_num : Nat.Coprime 2 7).pow_left (b + 2)
  have hT : Nat.Coprime (2 ^ (b + 1)) 157 :=
    (by norm_num : Nat.Coprime 2 157).pow_left (b + 1)
  have hT2 : Nat.Coprime (2 ^ (b + 1) * 157) 24337 :=
    Nat.Coprime.mul_left ((by norm_num : Nat.Coprime 2 24337).pow_left (b + 1))
      (by norm_num : Nat.Coprime (157 : ℕ) 24337)
  rw [Nat.totient_mul h2_157,
    Nat.totient_mul h23_13,
    Nat.totient_mul h27,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 2),
    Nat.totient_prime (by norm_num : Nat.Prime 7),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num : 0 < 3),
    Nat.totient_prime (by norm_num : Nat.Prime 157),
    Nat.totient_mul hT2,
    Nat.totient_mul hT,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 1),
    Nat.totient_prime (by norm_num : Nat.Prime 157),
    Nat.totient_prime (by norm_num : Nat.Prime 24337),
    show (b + 2 - 1 : ℕ) = b + 1 by omega,
    show (b + 1 - 1 : ℕ) = b by omega,
    pow_add (2 : ℕ) b 1]
  ring

/-! ### The R3 world: 2-3 block split and the corner kills -/

/-- Split off the full 2- and 3-blocks of x: x = 2^a·3^c·C with
a = padicValNat 2 x >= 2, c = padicValNat 3 x >= 1, C coprime to 6. -/
lemma split23 (x : ℕ) (hx : 0 < x) (h4 : 4 ∣ x) (h3 : 3 ∣ x) :
    ∃ C, 2 ≤ padicValNat 2 x ∧ 1 ≤ padicValNat 3 x
      ∧ x = 2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * C
      ∧ ¬ 2 ∣ C ∧ ¬ 3 ∣ C := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx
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
  have hp3d1 : 3 ^ padicValNat 3 x ∣ 2 ^ padicValNat 2 x * C1 := by
    rw [← hC1]
    exact hp3
  have hp3C1 : 3 ^ padicValNat 3 x ∣ C1 :=
    hc32.dvd_of_dvd_mul_left hp3d1
  obtain ⟨C, hC⟩ := hp3C1
  have h3C : ¬ 3 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact pow_succ_padicValNat_not_dvd (p := 3) hx0
      ⟨2 ^ padicValNat 2 x * u, by
        conv_lhs => rw [hC1, hC, hu]
        rw [pow_succ']
        ring⟩
  have h2C : ¬ 2 ∣ C :=
    fun h => h2C1 (by rw [hC]; exact dvd_mul_of_dvd_right h (3 ^ padicValNat 3 x))
  refine ⟨C, (padicValNat_dvd_iff_le (p := 2) hx0).mp h4,
    (padicValNat_dvd_iff_le (p := 3) hx0).mp h3, ?_, h2C, h3C⟩
  conv_lhs => rw [hC1, hC]
  ring

/-- The F1 swap in full: 4∣x, 3∣x with padicValNat 3 x = 1: partner
via 2^a·3 <-> 2^(a+1). -/
lemma r3_f1 (x : ℕ) (hx : 0 < x) (h4 : 4 ∣ x) (h3 : 3 ∣ x)
    (hc1 : padicValNat 3 x = 1) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  obtain ⟨C, ha2, _, hxC, h2C, h3C⟩ := split23 x hx h4 h3
  rw [hc1, pow_one] at hxC
  have hc3' : Nat.Coprime 3 C :=
    (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C
  have hc2 : Nat.Coprime (2 ^ padicValNat 2 x) C :=
    (((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2C).pow_left _)
  have hcT : Nat.Coprime (2 ^ (padicValNat 2 x + 1)) C :=
    (((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2C).pow_left _)
  have hne : 2 ^ (padicValNat 2 x + 1) ≠ 2 ^ padicValNat 2 x * 3 := by
    intro h
    have e1 : (2:ℕ) ^ (padicValNat 2 x + 1)
        = 2 ^ padicValNat 2 x * 2 := by rw [pow_succ]
    rw [e1] at h
    have h2' := Nat.mul_left_cancel (by positivity : 0 < 2 ^ padicValNat 2 x) h
    norm_num at h2'
  exact swap_general x (2 ^ padicValNat 2 x * 3)
    (2 ^ (padicValNat 2 x + 1)) C hxC hx
    (Nat.Coprime.mul_left hc2 hc3') hcT (phi_f1 _ ha2) hne

/-- The F2 swap in full: a >= 3, c >= 2: partner via
2^a·3^c <-> 2^(a-2)·13·3^(c-1) (13 is the world's never-prime). -/
lemma swap_f2 (x : ℕ) (hx : 0 < x) (h4 : 4 ∣ x) (h3 : 3 ∣ x)
    (h13n : ¬ 13 ∣ x) (ha : 3 ≤ padicValNat 2 x) (hc : 2 ≤ padicValNat 3 x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  obtain ⟨C, _, _, hxC, h2C, h3C⟩ := split23 x hx h4 h3
  have hc13 : ¬ 13 ∣ C := by
    intro h13C
    have hd : 13 ∣ 2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * C :=
      dvd_mul_of_dvd_right h13C _
    rw [← hxC] at hd
    exact h13n hd
  have hc2 : Nat.Coprime (2 ^ padicValNat 2 x) C :=
    (((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2C).pow_left _)
  have hc3 : Nat.Coprime (3 ^ padicValNat 3 x) C :=
    (((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C).pow_left _)
  have hc13C : Nat.Coprime 13 C :=
    (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr hc13
  have hcT : Nat.Coprime (2 ^ (padicValNat 2 x - 2) * 13 *
      3 ^ (padicValNat 3 x - 1)) C :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2C).pow_left _)
        hc13C)
      (((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C).pow_left _)
  have hne : 2 ^ (padicValNat 2 x - 2) * 13 * 3 ^ (padicValNat 3 x - 1)
      ≠ 2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x := by
    have e1 : (2:ℕ) ^ padicValNat 2 x = 2 ^ (padicValNat 2 x - 2) * 4 := by
      rw [show padicValNat 2 x = (padicValNat 2 x - 2) + 2 by omega,
        pow_add]
      norm_num
    have e2 : (3:ℕ) ^ padicValNat 3 x
        = 3 ^ (padicValNat 3 x - 1) * 3 := by
      rw [show padicValNat 3 x = (padicValNat 3 x - 1) + 1 by omega,
        pow_add]
      norm_num
    intro h
    rw [e1, e2] at h
    have h2 : 2 ^ (padicValNat 2 x - 2) * 4 *
        (3 ^ (padicValNat 3 x - 1) * 3)
        = 2 ^ (padicValNat 2 x - 2) * 3 ^ (padicValNat 3 x - 1) * 12 := by
      ring
    rw [h2] at h
    have h3 : 2 ^ (padicValNat 2 x - 2) * 13 * 3 ^ (padicValNat 3 x - 1)
        = 2 ^ (padicValNat 2 x - 2) * 3 ^ (padicValNat 3 x - 1) * 13 := by
      ring
    rw [h3] at h
    have h4' := Nat.mul_left_cancel
      (by positivity : 0 < 2 ^ (padicValNat 2 x - 2) *
        3 ^ (padicValNat 3 x - 1)) h
    norm_num at h4'
  exact swap_general x (2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x)
    (2 ^ (padicValNat 2 x - 2) * 13 * 3 ^ (padicValNat 3 x - 1)) C hxC hx
    (Nat.Coprime.mul_left hc2 hc3) hcT (phi_f2 _ _ ha hc) hne

/-- The L2 swap in full: a = 2, c = 2: partner via 2²·3² <-> 13. -/
lemma swap_l2 (x : ℕ) (hx : 0 < x) (h4 : 4 ∣ x) (h3 : 3 ∣ x)
    (h13n : ¬ 13 ∣ x) (ha : padicValNat 2 x = 2) (hc : padicValNat 3 x = 2) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  obtain ⟨C, _, _, hxC, h2C, h3C⟩ := split23 x hx h4 h3
  rw [ha, hc] at hxC
  have hc13 : ¬ 13 ∣ C := by
    intro h13C
    have hd : 13 ∣ 2 ^ 2 * 3 ^ 2 * C := dvd_mul_of_dvd_right h13C _
    rw [← hxC] at hd
    exact h13n hd
  have hc2 : Nat.Coprime (2 ^ 2) C :=
    ((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2C).pow_left 2
  have hc3 : Nat.Coprime (3 ^ 2) C :=
    ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C).pow_left 2
  have hc13C : Nat.Coprime 13 C :=
    (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr hc13
  have hne : (13:ℕ) ≠ 2 ^ 2 * 3 ^ 2 := by norm_num
  exact swap_general x (2 ^ 2 * 3 ^ 2) 13 C hxC hx
    (Nat.Coprime.mul_left hc2 hc3) hc13C phi_l2 hne

/-- The c <= 2 kill: c = 1 -> F1; c = 2 -> L2 (a = 2) or F2 (a >= 3). -/
lemma r3_c_le_2 (x : ℕ) (hx : 0 < x) (h4 : 4 ∣ x) (h3 : 3 ∣ x)
    (h13n : ¬ 13 ∣ x) (hc : padicValNat 3 x ≤ 2) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  by_cases hce : padicValNat 3 x = 2
  · by_cases h8 : 8 ∣ x
    · exact swap_f2 x hx h4 h3 h13n
        ((padicValNat_dvd_iff_le (p := 2) (n := 3) (Nat.ne_of_gt hx)).mp
          (by exact h8 : 2 ^ 3 ∣ x))
        (by omega)
    · exact swap_l2 x hx h4 h3 h13n
        (by
          have h2 : 2 ≤ padicValNat 2 x :=
            (padicValNat_dvd_iff_le (p := 2) (n := 2) (Nat.ne_of_gt hx)).mp
              (by exact h4 : 2 ^ 2 ∣ x)
          have hlt : ¬ 3 ≤ padicValNat 2 x :=
            (padicValNat_dvd_iff_le (p := 2) (n := 3) (Nat.ne_of_gt hx)).not.mp
              (by exact h8 : ¬ 2 ^ 3 ∣ x)
          omega)
        hce
  · exact r3_f1 x hx h4 h3 (by
      have h1 : 1 ≤ padicValNat 3 x :=
        (padicValNat_dvd_iff_le (p := 3) (n := 1) (Nat.ne_of_gt hx)).mp h3
      omega)

/-- The a >= 3 kill: c = 1 -> F1; c >= 2 -> F2. -/
lemma r3_a_ge_3 (x : ℕ) (hx : 0 < x) (h4 : 4 ∣ x) (h3 : 3 ∣ x)
    (h13n : ¬ 13 ∣ x) (ha : 3 ≤ padicValNat 2 x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  by_cases hc2 : 2 ≤ padicValNat 3 x
  · exact swap_f2 x hx h4 h3 h13n ha hc2
  · exact r3_f1 x hx h4 h3 (by
      have h1 : 1 ≤ padicValNat 3 x :=
        (padicValNat_dvd_iff_le (p := 3) (n := 1) (Nat.ne_of_gt hx)).mp h3
      omega)

/-- The R3 world with the corner excluded always has a partner:
8∣x -> r3_a_ge_3; ¬27∣x -> r3_c_le_2. -/
lemma r3_partner (x : ℕ) (hx : 0 < x) (h4 : 4 ∣ x) (h3 : 3 ∣ x)
    (h13n : ¬ 13 ∣ x) (hcorner : 8 ∣ x ∨ ¬ 27 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  rcases hcorner with h8 | h27n
  · exact r3_a_ge_3 x hx h4 h3 h13n
      ((padicValNat_dvd_iff_le (p := 2) (n := 3) (Nat.ne_of_gt hx)).mp
        (by exact h8 : 2 ^ 3 ∣ x))
  · exact r3_c_le_2 x hx h4 h3 h13n
      (by
        have hlt : ¬ 3 ≤ padicValNat 3 x :=
          (padicValNat_dvd_iff_le (p := 3) (n := 3) (Nat.ne_of_gt hx)).not.mp
            (by exact h27n : ¬ 3 ^ 3 ∣ x)
        omega)

/-! ### The W2a world: 4∣x, 3∣x, 13³∣∣x, 157∣∣x -/

/-- swapW2a: the world [2029²∣x, 4∣x, 3∣x, 13³∣∣x, 157∣∣x] always has
a partner, via the W2a family 2^a·3^c·13³·157 <-> 2^(a+2)·3^(c+1)·13⁴.
No gate at all - this is the t404 B-absorption kill of R2's 3∣x half. -/
lemma swapW2a (x : ℕ) (hx : 0 < x) (h4 : 4 ∣ x) (h3 : 3 ∣ x)
    (h13tu : 13 ^ 3 ∣ x) (h13qu : ¬ 13 ^ 4 ∣ x) (h157 : 157 ∣ x)
    (h157cu : ¬ 157 ^ 2 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have ha2 : 2 ≤ padicValNat 2 x :=
    (padicValNat_dvd_iff_le (p := 2) hx0).mp h4
  have hc1 : 1 ≤ padicValNat 3 x :=
    (padicValNat_dvd_iff_le (p := 3) hx0).mp h3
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
  have hp3d1 : 3 ^ padicValNat 3 x ∣ 2 ^ padicValNat 2 x * C1 := by
    rw [← hC1]
    exact hp3
  have hp3C1 : 3 ^ padicValNat 3 x ∣ C1 :=
    hc32.dvd_of_dvd_mul_left hp3d1
  obtain ⟨C2, hC2⟩ := hp3C1
  have h3C2 : ¬ 3 ∣ C2 := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact pow_succ_padicValNat_not_dvd (p := 3) hx0
      ⟨2 ^ padicValNat 2 x * u, by
        conv_lhs => rw [hC1, hC2, hu]
        rw [pow_succ']
        ring⟩
  have hc132 : Nat.Coprime (13 ^ 3) (2 ^ padicValNat 2 x) :=
    ((by norm_num : Nat.Coprime 13 2).pow_left 3).pow_right _
  have h13d1 : 13 ^ 3 ∣ C1 := by
    have hd : 13 ^ 3 ∣ 2 ^ padicValNat 2 x * C1 := by
      rw [← hC1]
      exact h13tu
    exact hc132.dvd_of_dvd_mul_left hd
  have hc133 : Nat.Coprime (13 ^ 3) (3 ^ padicValNat 3 x) :=
    ((by norm_num : Nat.Coprime 13 3).pow_left 3).pow_right _
  have h13C2 : 13 ^ 3 ∣ C2 := by
    have hd : 13 ^ 3 ∣ 3 ^ padicValNat 3 x * C2 := by
      rw [← hC2]
      exact h13d1
    exact hc133.dvd_of_dvd_mul_left hd
  obtain ⟨C3, hC3⟩ := h13C2
  have h13C3 : ¬ 13 ∣ C3 := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h13qu ⟨2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * u, by
      conv_lhs => rw [hC1, hC2, hC3, hu]
      rw [show (13:ℕ) ^ 4 = 13 ^ 3 * 13 by ring]
      ring⟩
  have hc1572 : Nat.Coprime 157 (2 ^ padicValNat 2 x) :=
    (by norm_num : Nat.Coprime 157 2).pow_right _
  have h157d1 : 157 ∣ C1 := by
    have hd : 157 ∣ 2 ^ padicValNat 2 x * C1 := by
      rw [← hC1]
      exact h157
    exact hc1572.dvd_of_dvd_mul_left hd
  have hc1573 : Nat.Coprime 157 (3 ^ padicValNat 3 x) :=
    (by norm_num : Nat.Coprime 157 3).pow_right _
  have h157d2 : 157 ∣ C2 := by
    have hd : 157 ∣ 3 ^ padicValNat 3 x * C2 := by
      rw [← hC2]
      exact h157d1
    exact hc1573.dvd_of_dvd_mul_left hd
  have hc15713 : Nat.Coprime 157 (13 ^ 3) :=
    (by norm_num : Nat.Coprime 157 13).pow_right 3
  have h157C3 : 157 ∣ C3 := by
    have hd : 157 ∣ 13 ^ 3 * C3 := by
      rw [← hC3]
      exact h157d2
    exact hc15713.dvd_of_dvd_mul_left hd
  obtain ⟨C, hC4⟩ := h157C3
  have h157C : ¬ 157 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h157cu ⟨2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * 13 ^ 3 * u, by
      conv_lhs => rw [hC1, hC2, hC3, hC4, hu]
      rw [show (157:ℕ) ^ 2 = 157 * 157 by ring]
      ring⟩
  have h2C2 : ¬ 2 ∣ C2 :=
    fun h => h2C1 (by rw [hC2]; exact dvd_mul_of_dvd_right h _)
  have h2C3 : ¬ 2 ∣ C3 :=
    fun h => h2C2 (by rw [hC3]; exact dvd_mul_of_dvd_right h _)
  have h2C : ¬ 2 ∣ C :=
    fun h => h2C3 (by rw [hC4]; exact dvd_mul_of_dvd_right h _)
  have h3C3 : ¬ 3 ∣ C3 :=
    fun h => h3C2 (by rw [hC3]; exact dvd_mul_of_dvd_right h _)
  have h3C : ¬ 3 ∣ C :=
    fun h => h3C3 (by rw [hC4]; exact dvd_mul_of_dvd_right h _)
  have h13C : ¬ 13 ∣ C :=
    fun h => h13C3 (by rw [hC4]; exact dvd_mul_of_dvd_right h _)
  have hxC : x = 2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * 13 ^ 3 * 157 * C := by
    conv_lhs => rw [hC1, hC2, hC3, hC4]
    ring
  have hcB : Nat.Coprime
      (2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * 13 ^ 3 * 157) C :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          (((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2C).pow_left _)
          (((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C).pow_left _))
        (((by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C).pow_left _))
      ((by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr h157C)
  have hcT : Nat.Coprime
      (2 ^ (padicValNat 2 x + 2) * 3 ^ (padicValNat 3 x + 1) * 13 ^ 4) C :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2C).pow_left _)
        (((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C).pow_left _))
      (((by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C).pow_left _)
  have hne : 2 ^ (padicValNat 2 x + 2) * 3 ^ (padicValNat 3 x + 1) * 13 ^ 4
      ≠ 2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * 13 ^ 3 * 157 := by
    intro h
    have e1 : (2:ℕ) ^ (padicValNat 2 x + 2) = 2 ^ padicValNat 2 x * 4 := by
      rw [pow_add]
      norm_num
    have e2 : (3:ℕ) ^ (padicValNat 3 x + 1) = 3 ^ padicValNat 3 x * 3 := by
      rw [pow_add]
      norm_num
    have e3 : (13:ℕ) ^ 4 = 13 ^ 3 * 13 := by
      rw [show (4:ℕ) = 3 + 1 by norm_num, pow_add]
      norm_num
    rw [e1, e2, e3] at h
    have h2 : 2 ^ padicValNat 2 x * 4 * (3 ^ padicValNat 3 x * 3) *
        (13 ^ 3 * 13)
        = 2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * 13 ^ 3 * 156 := by
      ring
    rw [h2] at h
    have h3' := Nat.mul_left_cancel
      (by positivity : 0 < 2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * 13 ^ 3)
      h
    norm_num at h3'
  exact swap_general
    x (2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * 13 ^ 3 * 157)
    (2 ^ (padicValNat 2 x + 2) * 3 ^ (padicValNat 3 x + 1) * 13 ^ 4) C hxC hx
    hcB hcT (phi_w2a _ _ ha2 hc1) hne

/-! ### The W2b world: 4∣x, 7∣∣x, 13³∣∣x, 157∣∣x, ¬24337∣x -/

set_option maxHeartbeats 800000 in
/-- swapW2b: the 7-only half of R2 with 7∣∣x always has a partner, via
the W2b family 2^a·7·13³·157 <-> 2^(a-1)·157·24337 (24337 is the
world's never-prime). -/
lemma swapW2b (x : ℕ) (hx : 0 < x) (h4 : 4 ∣ x) (h7 : 7 ∣ x)
    (h7cu : ¬ 49 ∣ x) (h13tu : 13 ^ 3 ∣ x) (h13qu : ¬ 13 ^ 4 ∣ x)
    (h157 : 157 ∣ x) (h157cu : ¬ 157 ^ 2 ∣ x) (h24n : ¬ 24337 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have ha2 : 2 ≤ padicValNat 2 x :=
    (padicValNat_dvd_iff_le (p := 2) hx0).mp h4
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
  have hc72 : Nat.Coprime 7 (2 ^ padicValNat 2 x) :=
    (by norm_num : Nat.Coprime 7 2).pow_right _
  have h7d1 : 7 ∣ 2 ^ padicValNat 2 x * C1 := by
    rw [← hC1]
    exact h7
  have h7C1 : 7 ∣ C1 := hc72.dvd_of_dvd_mul_left h7d1
  obtain ⟨C2, hC2⟩ := h7C1
  have h7C2 : ¬ 7 ∣ C2 := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h7cu ⟨2 ^ padicValNat 2 x * u, by
      conv_lhs => rw [hC1, hC2, hu]
      rw [show (49:ℕ) = 7 * 7 by ring]
      ring⟩
  have hc132 : Nat.Coprime (13 ^ 3) (2 ^ padicValNat 2 x) :=
    ((by norm_num : Nat.Coprime 13 2).pow_left 3).pow_right _
  have h13d1 : 13 ^ 3 ∣ C1 := by
    have hd : 13 ^ 3 ∣ 2 ^ padicValNat 2 x * C1 := by
      rw [← hC1]
      exact h13tu
    exact hc132.dvd_of_dvd_mul_left hd
  have hc137 : Nat.Coprime (13 ^ 3) 7 :=
    (by norm_num : Nat.Coprime (13 : ℕ) 7).pow_right 3
  have h13C2 : 13 ^ 3 ∣ C2 := by
    have hd : 13 ^ 3 ∣ 7 * C2 := by
      rw [← hC2]
      exact h13d1
    exact hc137.dvd_of_dvd_mul_left hd
  obtain ⟨C3, hC3⟩ := h13C2
  have h13C3 : ¬ 13 ∣ C3 := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h13qu ⟨2 ^ padicValNat 2 x * 7 * u, by
      conv_lhs => rw [hC1, hC2, hC3, hu]
      rw [show (13:ℕ) ^ 4 = 13 ^ 3 * 13 by ring]
      ring⟩
  have hc1572 : Nat.Coprime 157 (2 ^ padicValNat 2 x) :=
    (by norm_num : Nat.Coprime 157 2).pow_right _
  have h157d1 : 157 ∣ C1 := by
    have hd : 157 ∣ 2 ^ padicValNat 2 x * C1 := by
      rw [← hC1]
      exact h157
    exact hc1572.dvd_of_dvd_mul_left hd
  have hc1577 : Nat.Coprime 157 7 :=
    by norm_num
  have h157d2 : 157 ∣ C2 := by
    have hd : 157 ∣ 7 * C2 := by
      rw [← hC2]
      exact h157d1
    exact hc1577.dvd_of_dvd_mul_left hd
  have hc15713 : Nat.Coprime 157 (13 ^ 3) :=
    (by norm_num : Nat.Coprime 157 13).pow_right 3
  have h157C3 : 157 ∣ C3 := by
    have hd : 157 ∣ 13 ^ 3 * C3 := by
      rw [← hC3]
      exact h157d2
    exact hc15713.dvd_of_dvd_mul_left hd
  obtain ⟨C, hC4⟩ := h157C3
  have h157C : ¬ 157 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h157cu ⟨2 ^ padicValNat 2 x * 7 * 13 ^ 3 * u, by
      conv_lhs => rw [hC1, hC2, hC3, hC4, hu]
      rw [show (157:ℕ) ^ 2 = 157 * 157 by ring]
      ring⟩
  have h2C2 : ¬ 2 ∣ C2 :=
    fun h => h2C1 (by rw [hC2]; exact dvd_mul_of_dvd_right h _)
  have h2C3 : ¬ 2 ∣ C3 :=
    fun h => h2C2 (by rw [hC3]; exact dvd_mul_of_dvd_right h _)
  have h2C : ¬ 2 ∣ C :=
    fun h => h2C3 (by rw [hC4]; exact dvd_mul_of_dvd_right h _)
  have h7C3 : ¬ 7 ∣ C3 :=
    fun h => h7C2 (by rw [hC3]; exact dvd_mul_of_dvd_right h _)
  have h7C : ¬ 7 ∣ C :=
    fun h => h7C3 (by rw [hC4]; exact dvd_mul_of_dvd_right h _)
  have h13C : ¬ 13 ∣ C :=
    fun h => h13C3 (by rw [hC4]; exact dvd_mul_of_dvd_right h _)
  have h24C : ¬ 24337 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h24n ⟨2 ^ padicValNat 2 x * 7 * 13 ^ 3 * 157 * u, by
      conv_lhs => rw [hC1, hC2, hC3, hC4, hu]
      ring⟩
  have hxC : x = 2 ^ padicValNat 2 x * 7 * 13 ^ 3 * 157 * C := by
    conv_lhs => rw [hC1, hC2, hC3, hC4]
    ring
  have hcB : Nat.Coprime (2 ^ padicValNat 2 x * 7 * 13 ^ 3 * 157) C :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          (((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2C).pow_left _)
          ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr h7C))
        (((by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C).pow_left _))
      ((by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr h157C)
  have hcT : Nat.Coprime (2 ^ (padicValNat 2 x - 1) * 157 * 24337) C :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2C).pow_left _)
        ((by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr h157C))
      ((by norm_num : Nat.Prime 24337).coprime_iff_not_dvd.mpr h24C)
  have hne : 2 ^ (padicValNat 2 x - 1) * 157 * 24337
      ≠ 2 ^ padicValNat 2 x * 7 * 13 ^ 3 * 157 := by
    intro h
    have e1 : (2:ℕ) ^ padicValNat 2 x
        = 2 ^ (padicValNat 2 x - 1) * 2 := by
      rw [(Nat.sub_add_cancel (Nat.le_of_succ_le ha2)).symm, pow_add]
      norm_num
    rw [e1] at h
    have h2 : 2 ^ (padicValNat 2 x - 1) * 2 * 7 * 13 ^ 3 * 157
        = 2 ^ (padicValNat 2 x - 1) * 157 * 30758 := by
      have h13 : (13:ℕ) ^ 3 = 2197 := by norm_num
      rw [h13]
      ring
    rw [h2] at h
    have h3' := Nat.mul_left_cancel
      (by positivity : 0 < 2 ^ (padicValNat 2 x - 1) * 157) h
    norm_num at h3'
  exact swap_general x (2 ^ padicValNat 2 x * 7 * 13 ^ 3 * 157)
    (2 ^ (padicValNat 2 x - 1) * 157 * 24337) C hxC hx
    hcB hcT (phi_w2b _ ha2) hne

/-! ### The ten-disjunct residual, the parity shrink, and the wire -/

/-- HthirteenDeep6: the TEN-disjunct residual after the t404 kills.
Disjuncts 1-6 are R11's old ones (unchanged). Disjuncts 7-10 are the
sharp residuals: R1' (R1 sharpened by parity), R2corner (the 7^2, ¬3
corner of R2), R3corner (the (v2=2, v3>=3) corner of R3), R4' (R4
sharpened by parity). R5/R6 of HthirteenDeep5 are GONE: every ¬4∣x
world closes via partner_double / partner_half. -/
def HthirteenDeep6 : Prop :=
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
     -- R1' (R1 sharpened: ¬4∣x closes via S6/S7)
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ 13 ∣ x ∧ ¬ 13 ^ 2 ∣ x
       ∧ 157 ∣ x ∧ ¬ 157 ^ 2 ∣ x ∧ 1873 ∣ x ∧ 4 ∣ x
     -- R2corner: 3∣x closes via W2a; 7∣∣x closes via W2b
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ ¬ 13 ^ 4 ∣ x ∧ 13 ^ 3 ∣ x
       ∧ 157 ∣ x ∧ ¬ 157 ^ 2 ∣ x ∧ 4 ∣ x ∧ ¬ 3 ∣ x ∧ 49 ∣ x
     -- R3corner: the (v2 = 2, v3 >= 3) corner of the R3 world
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ ¬ 13 ∣ x ∧ ¬ 157 ∣ x
       ∧ 4 ∣ x ∧ ¬ 8 ∣ x ∧ 3 ∣ x ∧ 27 ∣ x
     -- R4' (R4 sharpened: ¬4∣x closes via S6/S7)
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ ¬ 13 ^ 4 ∣ x ∧ 13 ∣ x
       ∧ 3 ∣ x ∧ ¬ 157 ∣ x ∧ 4 ∣ x) →
      ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

set_option maxHeartbeats 800000 in
/-- THE PARITY SHRINK: HthirteenDeep6 implies HthirteenDeep5. The R5/R6
disjuncts of HthirteenDeep5 (both carry ¬4∣x) close by parity; R1/R2/R3/
R4 route through the new kills or land in the sharp residuals. -/
theorem shrink (h : HthirteenDeep6) :
    OMA.R_oeis_a014197_R1_H2_R1_H2_R11.HthirteenDeep5 := by
  intro x hx hd
  rcases hd with h13qu | h24337 | h157sq | hc4 | hc5 | hc6
    | hR1 | hR2 | hR3 | hR4 | hR5 | hR6
  · exact h x hx (Or.inl h13qu)
  · exact h x hx (Or.inr (Or.inl h24337))
  · exact h x hx (Or.inr (Or.inr (Or.inl h157sq)))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inl hc4))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc5)))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc6))))))
  · -- H5-R1: route on 4∣x, else parity
    obtain ⟨h2sq, h24n, h13, h13du, h157, h157cu, h1873⟩ := hR1
    by_cases h4 : 4 ∣ x
    · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h2sq, h24n, h13, h13du, h157, h157cu, h1873, h4⟩)))))))
    · by_cases h2 : 2 ∣ x
      · exact partner_half x hx h2 h4
      · exact partner_double x hx h2
  · -- H5-R2: 4∣x? no -> parity; 3∣x -> W2a; 7∣∣x -> W2b; else R2corner
    obtain ⟨h2sq, h24n, h13qu, h13tu, h157, h157cu, h37⟩ := hR2
    by_cases h4 : 4 ∣ x
    · by_cases h3 : 3 ∣ x
      · exact swapW2a x hx h4 h3 h13tu h13qu h157 h157cu
      · have h7 : 7 ∣ x := by
          rcases h37 with h3' | h7'
          · exact absurd h3' h3
          · exact h7'
        by_cases h49 : 49 ∣ x
        · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨h2sq, h24n, h13qu, h13tu, h157, h157cu,
              h4, h3, h49⟩))))))))
        · exact swapW2b x hx h4 h7 h49 h13tu h13qu h157 h157cu h24n
    · by_cases h2 : 2 ∣ x
      · exact partner_half x hx h2 h4
      · exact partner_double x hx h2
  · -- H5-R3: 8∣x or ¬27∣x -> r3_partner; else R3corner
    obtain ⟨h2sq, h24n, h13n, h157n, h4, h3⟩ := hR3
    by_cases h8 : 8 ∣ x
    · exact r3_partner x hx h4 h3 h13n (Or.inl h8)
    · by_cases h27 : 27 ∣ x
      · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨h2sq, h24n, h13n, h157n, h4, h8, h3,
            h27⟩)))))))))
      · exact r3_partner x hx h4 h3 h13n (Or.inr h27)
  · -- H5-R4: route on 4∣x, else parity
    obtain ⟨h2sq, h24n, h13qu, h13, h3, h157n⟩ := hR4
    by_cases h4 : 4 ∣ x
    · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr ⟨h2sq, h24n, h13qu, h13, h3,
          h157n, h4⟩)))))))))
    · by_cases h2 : 2 ∣ x
      · exact partner_half x hx h2 h4
      · exact partner_double x hx h2
  · -- H5-R5: ¬4∣x in the disjunct -> parity
    obtain ⟨_, _, _, _, _, h4⟩ := hR5
    by_cases h2 : 2 ∣ x
    · exact partner_half x hx h2 h4
    · exact partner_double x hx h2
  · -- H5-R6: ¬4∣x in the disjunct -> parity
    obtain ⟨_, _, _, _, _, h4, _⟩ := hR6
    by_cases h2 : 2 ∣ x
    · exact partner_half x hx h2 h4
    · exact partner_double x hx h2

/-- The wire: HthirteenDeep6 upgrades R5's HthirteenDeep2 (via shrink +
R11's thirteen8_of_deep5), which R5.main feeds together with R3's Hdeep
into the parent H2. -/
theorem main12 : HthirteenDeep6 →
    OMA.R_oeis_a014197_R1_H2_R1_H2_R3.Hdeep →
    OMA.R_oeis_a014197_R1_H2_R1.H2 :=
  fun h6 hdeep =>
    OMA.R_oeis_a014197_R1_H2_R1_H2_R11.main11 (shrink h6) hdeep

end OMA.R_oeis_a014197_R1_H2_R1_H2_R12
