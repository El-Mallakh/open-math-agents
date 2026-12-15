import Mathlib

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-!
# t292 probe - the DEFECT RECURSION (the tree recursion engine) + the D=1 DESCENT

The H2 wall (step P9.R2.H2): n + 1 = 3*phi(n) with n squarefree, n % 96 = 95,
3,5 not | n, |L| >= 845 (L = factors > 541) has no solution. t290/t291 kernel-verified
the pinned identities at the TOP factor (n = r*m, D := 3*phi(m)-m: r*D = 3*phi(m)+1,
D*(r-1) = m+1). This probe builds the TREE RECURSION one level down and the descent.

(1) The general-delta refactor: for a PARENT with defect d (3*phi(P) = P + d), pinned
    at P = r*M' (r prime, r not | M'), the SAME algebra as t290 gives
      pinned_defect_eq_form  (r-1)*(3*phi(M')) = r*M' + d
      pinned_defect_D_lt     M' < 3*phi(M')            [d >= 1: subtraction safety]
      pinned_defect_id_1     r*(3*phi(M')-M') = 3*phi(M') + d
      pinned_defect_id_2     (3*phi(M')-M')*(r-1) = d + M'   [THE RECURSION]
    (t290 = the d = 1 instance; with d := D1 these ARE the level-2 identities.)

(2) The m-level pinned structure (the t291 queue's ask): m1 = r2*m2 (r2 = top factor
    of m1), D1 := 3*phi(m1)-m1, D2 := 3*phi(m2)-m2:
      pinned_level1_eq_form     (r2-1)*(3*phi(m2)) = r2*m2 + D1
      pinned_level2_recursion   D2*(r2-1) = D1 + m2     [the defect recursion]
      pinned_level2_id_1        r2*D2 = 3*phi(m2) + D1
      pinned_level2_D2_pos      m2 < 3*phi(m2)          [D2 >= 1 - positivity propagates]

(3) The D=1 DESCENT (the wall's first branch dies): D1 = 1 forces
      pinned_descent_solution   m1 + 1 = 3*phi(m1)      [m1 is itself a solution]
      pinned_descent_r          r1 = m1 + 2
    Combined with h1_kill (t289, the |L| <= 844 density branch) this kills the D=1
    branch of the wall: at |L| = 845 the cofactor m1 is a solution with |L(m1)| = 844
    -> h1_kill; at |L| >= 846 strong induction on |L| (the D=1 branch reduces to the
    wall itself). The irreducible core is then the D >= 3 branch.

(4) The Finset substrates for that assembly:
      pinned_L_split        |L(r*m)| = |L(m)| + [r > 541]   (the t291 filter pattern)
      pinned_cofactor_card  |factors(m)| = |factors(r*m)| - 1

Python pre-check this turn (t292_defect_check.py, exact integers, dependency-free):
R1/R2/R3 (the recursion + multiplicativity) verified on 1830 random level-2 nodes,
0 failures; the descent scan m1 <= 3e6: the ONLY D1=1 value is m1 = 2 (r1 = 4 NOT
prime - no odd D1=1 tree node at small scale, consistent with t290/t291); the
L-split + cofactor card on 1844 random nodes, 0 failures.

Copies below are kernel-verified pieces from t290_probe_pinned.lean (RC=0):
pinned_totient / pinned_eq_form / pinned_three_phi_gt. The general-delta lemmas use
the same tactic patterns with d abstracted; the id_2 omega closer needs the
M' <= r*M' hypothesis in context (kept, as in t290 - omega otherwise sees r*M' and
M' as independent atoms and the truncated subtraction breaks).
-/

open Nat

-- ============ copies (t290_probe_pinned.lean, RC=0) ============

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

-- ============ NEW: the general-delta pinned identities (the recursion engine) ============

lemma pinned_defect_eq_form (r M' d : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ M')
    (heq : 3 * (r * M').totient = r * M' + d) :
    (r - 1) * (3 * M'.totient) = r * M' + d := by
  have ht := pinned_totient r M' hr hrn
  rw [ht] at heq
  have h : 3 * ((r - 1) * M'.totient) = (r - 1) * (3 * M'.totient) := by ring
  rw [h] at heq
  exact heq

lemma pinned_defect_D_lt (r M' d : ℕ) (hr : r.Prime) (_hrn : ¬ r ∣ M') (hd : 1 ≤ d)
    (heq : (r - 1) * (3 * M'.totient) = r * M' + d) :
    M' < 3 * M'.totient := by
  have hr1 : 0 < r - 1 := by have := hr.two_le; omega
  have hle : (r - 1) * M' ≤ r * M' := Nat.mul_le_mul_right M' (by omega)
  have hgt : r * M' < (r - 1) * (3 * M'.totient) := by omega
  have h2 : (r - 1) * M' < (r - 1) * (3 * M'.totient) := by omega
  exact Nat.lt_of_mul_lt_mul_left h2

lemma pinned_defect_id_1 (r M' d : ℕ) (hr : r.Prime) (_hrn : ¬ r ∣ M')
    (heq : (r - 1) * (3 * M'.totient) = r * M' + d) :
    r * (3 * M'.totient - M') = 3 * M'.totient + d := by
  have hsub : r * (3 * M'.totient - M') = r * (3 * M'.totient) - r * M' := by
    rw [Nat.mul_sub]
  have hrge : 1 ≤ r := hr.one_le
  have hrf : r * (3 * M'.totient) = (r * M' + d) + 3 * M'.totient := by
    have h1' : (r - 1) + 1 = r := Nat.sub_add_cancel hrge
    calc r * (3 * M'.totient)
        = ((r - 1) + 1) * (3 * M'.totient) := by rw [h1']
      _ = (r - 1) * (3 * M'.totient) + 1 * (3 * M'.totient) := by rw [Nat.add_mul]
      _ = (r - 1) * (3 * M'.totient) + 3 * M'.totient := by rw [one_mul]
      _ = (r * M' + d) + 3 * M'.totient := by rw [heq]
  rw [hsub, hrf]
  have hre : (r * M' + d) + 3 * M'.totient = r * M' + (d + 3 * M'.totient) := by
    rw [Nat.add_assoc]
  rw [hre, Nat.add_sub_cancel_left]
  exact Nat.add_comm d (3 * M'.totient)

lemma pinned_defect_id_2 (r M' d : ℕ) (hr : r.Prime) (_hrn : ¬ r ∣ M')
    (heq : (r - 1) * (3 * M'.totient) = r * M' + d) :
    (3 * M'.totient - M') * (r - 1) = d + M' := by
  have hr1 : 1 ≤ r := hr.one_le
  have hme : M' ≤ r * M' := by
    calc M' = 1 * M' := (Nat.one_mul M').symm
      _ ≤ r * M' := Nat.mul_le_mul_right M' hr1
  have hsub : (3 * M'.totient - M') * (r - 1)
      = 3 * M'.totient * (r - 1) - M' * (r - 1) := by
    rw [Nat.sub_mul]
  have hcomm : 3 * M'.totient * (r - 1) = (r - 1) * (3 * M'.totient) := by ring
  have hmd : M' * (r - 1) = r * M' - M' := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm M' r]
  rw [hsub, hcomm, heq, hmd]
  omega

-- ============ NEW: the m-level (level-2) pinned structure ============

lemma pinned_level1_eq_form (m1 r2 m2 d : ℕ) (hr2 : r2.Prime) (hr2n : ¬ r2 ∣ m2)
    (hm1 : m1 = r2 * m2) (hd : d = 3 * m1.totient - m1)
    (hle : m1 ≤ 3 * m1.totient) :
    (r2 - 1) * (3 * m2.totient) = r2 * m2 + d := by
  have ht := pinned_totient r2 m2 hr2 hr2n
  have hphi : m1.totient = (r2 - 1) * m2.totient := by
    rw [hm1]; exact ht
  have hsum : m1 + d = 3 * m1.totient := by
    have h1 : (3 * m1.totient - m1) + m1 = 3 * m1.totient := Nat.sub_add_cancel hle
    rw [← hd] at h1
    omega
  calc (r2 - 1) * (3 * m2.totient)
      = 3 * ((r2 - 1) * m2.totient) := by ring
    _ = 3 * m1.totient := by rw [← hphi]
    _ = m1 + d := hsum.symm
    _ = r2 * m2 + d := by rw [hm1]

lemma pinned_level2_recursion (m1 r2 m2 d : ℕ) (hr2 : r2.Prime) (hr2n : ¬ r2 ∣ m2)
    (hm1 : m1 = r2 * m2) (hd : d = 3 * m1.totient - m1)
    (hle : m1 ≤ 3 * m1.totient) :
    (3 * m2.totient - m2) * (r2 - 1) = d + m2 :=
  pinned_defect_id_2 r2 m2 d hr2 hr2n
    (pinned_level1_eq_form m1 r2 m2 d hr2 hr2n hm1 hd hle)

lemma pinned_level2_id_1 (m1 r2 m2 d : ℕ) (hr2 : r2.Prime) (hr2n : ¬ r2 ∣ m2)
    (hm1 : m1 = r2 * m2) (hd : d = 3 * m1.totient - m1)
    (hle : m1 ≤ 3 * m1.totient) :
    r2 * (3 * m2.totient - m2) = 3 * m2.totient + d :=
  pinned_defect_id_1 r2 m2 d hr2 hr2n
    (pinned_level1_eq_form m1 r2 m2 d hr2 hr2n hm1 hd hle)

lemma pinned_level2_D2_pos (m1 r2 m2 d : ℕ) (hr2 : r2.Prime) (hr2n : ¬ r2 ∣ m2)
    (hm1 : m1 = r2 * m2) (hd : d = 3 * m1.totient - m1)
    (hle : m1 ≤ 3 * m1.totient) (hd1 : 1 ≤ d) :
    m2 < 3 * m2.totient :=
  pinned_defect_D_lt r2 m2 d hr2 hr2n hd1
    (pinned_level1_eq_form m1 r2 m2 d hr2 hr2n hm1 hd hle)

-- ============ NEW: the D=1 descent (the wall's first branch) ============

lemma pinned_descent_solution (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hD : 3 * m.totient - m = 1) :
    m + 1 = 3 * m.totient := by
  have hlt := pinned_three_phi_gt r m hr hrn heq
  have hle : m ≤ 3 * m.totient := Nat.le_of_lt hlt
  have h1 : (3 * m.totient - m) + m = 3 * m.totient := Nat.sub_add_cancel hle
  rw [hD] at h1
  omega

lemma pinned_descent_r (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hD : 3 * m.totient - m = 1) :
    r = m + 2 := by
  have heq' := pinned_eq_form r m hr hrn heq
  have i2 := pinned_defect_id_2 r m 1 hr hrn heq'
  rw [hD, Nat.one_mul] at i2
  omega

-- ============ NEW: the Finset substrates (the descent-kill assembly) ============

lemma pinned_L_split (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m) (hm0 : m ≠ 0) :
    ((r * m).primeFactors.filter (fun q => 541 < q)).card
    = (m.primeFactors.filter (fun q => 541 < q)).card + (if 541 < r then 1 else 0) := by
  have hr0 : r ≠ 0 := Nat.Prime.ne_zero hr
  have hpf : (r * m).primeFactors = ({r} : Finset ℕ) ∪ m.primeFactors := by
    rw [Nat.primeFactors_mul hr0 hm0, hr.primeFactors]
  have hdisj : Disjoint (({r} : Finset ℕ).filter (fun q => 541 < q))
      (m.primeFactors.filter (fun q => 541 < q)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hx1 : x = r := Finset.mem_singleton.mp (Finset.mem_filter.mp hx).1
    have hx2 : x ∈ m.primeFactors := (Finset.mem_filter.mp hx').1
    subst hx1
    exact hrn (Nat.dvd_of_mem_primeFactors hx2)
  rw [hpf, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
    Finset.filter_singleton]
  by_cases hr541 : 541 < r
  · rw [if_pos hr541, Finset.card_singleton, if_pos hr541]
    omega
  · rw [if_neg hr541, Finset.card_empty, if_neg hr541]
    omega

lemma pinned_cofactor_card (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m) (hm0 : m ≠ 0) :
    m.primeFactors.card = (r * m).primeFactors.card - 1 := by
  have hr0 : r ≠ 0 := Nat.Prime.ne_zero hr
  have hpf : (r * m).primeFactors = ({r} : Finset ℕ) ∪ m.primeFactors := by
    rw [Nat.primeFactors_mul hr0 hm0, hr.primeFactors]
  have hdisj : Disjoint ({r} : Finset ℕ) m.primeFactors := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hx1 : x = r := Finset.mem_singleton.mp hx
    subst hx1
    exact hrn (Nat.dvd_of_mem_primeFactors hx')
  rw [hpf, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  omega
