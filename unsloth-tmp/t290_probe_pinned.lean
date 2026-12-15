import Mathlib

/-!
# t290 probe - PINNED-TREE identities for the equation n + 1 = 3*phi(n)
# (H2 wall = step P9.R2.H2, attack vector (i) groundwork: exact-integer invariant
#  over the finitely branching pinned tree - formalizes the t82 banked structure
#  (desk note 2628375 / NOTES turn 82) from Python evidence into kernel-checked lemmas)

# Setup: n = r * m with r prime, r not dividing m, n squarefree, and
#   heq : n + 1 = 3 * phi(n).  Pin the TOP factor r; m = n / r carries the rest.
# Then (all identities verified EXACT in Python this turn, sympy polynomial division
#  of both claims by the equation gives quotient -1, remainder 0):
#   (1) phi(n) = (r - 1) * phi(m)                       [totient_mul + totient_prime]
#   (2) m < 3 * phi(m)                                  [subtraction safety: (r-1)*3phi = r*m+1 > r*m >= (r-1)*m]
#   (3) r * (3*phi(m) - m) = 3*phi(m) + 1               [the determining identity r*D = 3*phi(m)+1]
#   (4) (3*phi(m) - m) * (r - 1) = m + 1                [hence D | m+1 and r-1 = (m+1)/D]
#   (5) D := 3*phi(m) - m is odd (when phi(m) even, m odd) and >= 1
# With D := 3*phi(m) - m these are exactly the t82 facts: D | 3*phi(m)+1,
# r = (3*phi(m)+1)/D, r-1 = (m+1)/D - the pinned solution tree of desk note 2628375.
#
# Python evidence this turn (t290): the bare equation n+1 = 3*phi(n) has the single
# solution n = 2 up to 3*10^7 (excluded here: factor 2 < 7), and ZERO solutions with
# n % 96 = 95 - the equation is rigid exactly as the H2 wall says.
#
# Application (H2 context, next): r = n.primeFactors.max' (the top factor, in L since
# |L| >= 845), m = n / r, and the H2 hypotheses supply factor_ge_7 (factors >= 7, so
# m odd and phi(m) even for m > 1) plus mod4_parity as the tree filter. The identities
# below are the invariant backbone any exact-integer search over the pinned tree needs.

-/

open Nat

lemma pinned_totient (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m) :
    (r * m).totient = (r - 1) * m.totient := by
  have hcop : Coprime r m := (Nat.Prime.coprime_iff_not_dvd hr).mpr hrn
  rw [Nat.totient_mul hcop, Nat.totient_prime hr]

lemma pinned_eq_form (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (r - 1) * (3 * m.totient) = r * m + 1 := by
  have ht := pinned_totient r m hr hrn
  rw [ht] at heq
  have h : 3 * ((r - 1) * m.totient) = (r - 1) * (3 * m.totient) := by ring
  rw [h] at heq
  exact heq.symm

lemma pinned_three_phi_gt (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : m < 3 * m.totient := by
  have h1 := pinned_eq_form r m hr hrn heq
  have hr1 : 0 < r - 1 := by have := hr.two_le; omega
  have hle : (r - 1) * m ≤ r * m := Nat.mul_le_mul_right m (by omega)
  have hgt : r * m < (r - 1) * (3 * m.totient) := by omega
  have h2 : (r - 1) * m < (r - 1) * (3 * m.totient) := by omega
  exact Nat.lt_of_mul_lt_mul_left h2

lemma pinned_D_id_1 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    r * (3 * m.totient - m) = 3 * m.totient + 1 := by
  have h1 := pinned_eq_form r m hr hrn heq
  have hsub : r * (3 * m.totient - m) = r * (3 * m.totient) - r * m := by
    rw [Nat.mul_sub]
  have hrge : 1 ≤ r := hr.one_le
  have hrf : r * (3 * m.totient) = (r * m + 1) + 3 * m.totient := by
    have h1' : (r - 1) + 1 = r := Nat.sub_add_cancel hrge
    calc r * (3 * m.totient)
        = ((r - 1) + 1) * (3 * m.totient) := by rw [h1']
      _ = (r - 1) * (3 * m.totient) + 1 * (3 * m.totient) := by rw [Nat.add_mul]
      _ = (r - 1) * (3 * m.totient) + 3 * m.totient := by rw [one_mul]
      _ = (r * m + 1) + 3 * m.totient := by rw [h1]
  rw [hsub, hrf]
  have hre : (r * m + 1) + 3 * m.totient = r * m + (1 + 3 * m.totient) := by
    rw [Nat.add_assoc]
  rw [hre, Nat.add_sub_cancel_left]
  exact Nat.add_comm 1 (3 * m.totient)

lemma pinned_D_id_2 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (3 * m.totient - m) * (r - 1) = m + 1 := by
  have h1 := pinned_eq_form r m hr hrn heq
  have hr1 : 1 ≤ r := hr.one_le
  have hme : m ≤ r * m := by
    calc m = 1 * m := (Nat.one_mul m).symm
      _ ≤ r * m := Nat.mul_le_mul_right m hr1
  have hsub : (3 * m.totient - m) * (r - 1) = 3 * m.totient * (r - 1) - m * (r - 1) := by
    rw [Nat.sub_mul]
  have hcomm : 3 * m.totient * (r - 1) = (r - 1) * (3 * m.totient) := by ring
  have hmd : m * (r - 1) = r * m - m := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm m r]
  rw [hsub, hcomm, h1, hmd]
  omega

lemma pinned_D_dvd (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (3 * m.totient - m) ∣ m + 1 ∧ (3 * m.totient - m) ∣ 3 * m.totient + 1 := by
  have i2 := pinned_D_id_2 r m hr hrn heq
  have i1 := pinned_D_id_1 r m hr hrn heq
  constructor
  · exact ⟨r - 1, i2.symm⟩
  · exact ⟨r, i1.symm.trans (Nat.mul_comm r (3 * m.totient - m))⟩

lemma pinned_D_odd (m : ℕ) (hle : m ≤ 3 * m.totient) (hphi : 2 ∣ m.totient)
    (hmodd : m % 2 = 1) : (3 * m.totient - m) % 2 = 1 := by
  obtain ⟨k, hk⟩ := hphi
  omega

lemma pinned_D_pos (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : 1 ≤ 3 * m.totient - m := by
  have hgt := pinned_three_phi_gt r m hr hrn heq
  omega
