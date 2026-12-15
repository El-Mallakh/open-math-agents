import Mathlib

namespace T269Promotion

/-- t269: COFACTOR POSITIVITY + THE TWO RE-ENTRY IDENTITIES WITH EXPLICIT
COFACTOR. For squarefree m with 3*phi(m) = m+d and prime r | m, the quantity
C = 3*phi(m/r) - m/r is a GENUINE difference (m/r <= 3*phi(m/r) is forced)
and
    (I1)  (r-1) * C = m/r + d
    (I2)  r * C = 3*phi(m/r) + d
These are the t268 re-entry congruences (core_reentry_congruences) with their
common cofactor made explicit - the sub-descent shape the promotion needs. -/
lemma core_cofactor_id (m r d : ℕ) (hr : r ∈ m.primeFactors) (hmsq : Squarefree m)
    (heq : 3 * m.totient = m + d) :
    m / r ≤ 3 * (m / r).totient
      ∧ (r - 1) * (3 * (m / r).totient - m / r) = m / r + d
      ∧ r * (3 * (m / r).totient - m / r) = 3 * (m / r).totient + d := by
  have hrpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrm : r ∣ m := Nat.dvd_of_mem_primeFactors hr
  have hr2 : 2 ≤ r := hrpr.two_le
  have hm0 : m ≠ 0 := by
    intro h
    subst h
    have hu := hmsq 2 (Nat.dvd_zero 4)
    rw [Nat.isUnit_iff] at hu
    omega
  have hrm' : r * (m / r) = m := Nat.mul_div_cancel' hrm
  have hmp : 0 < m / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrm) (by omega)
  have hnd : ¬ r ∣ m / r := by
    intro h
    obtain ⟨t, ht⟩ := h
    have h1 : m = r * (m / r) := hrm'.symm
    have hpp : r * r ∣ m := ⟨t, by rw [h1, ht]; ring⟩
    have hu := hmsq r hpp
    rw [Nat.isUnit_iff] at hu
    omega
  have hcr : Nat.Coprime r (m / r) := (hrpr.coprime_iff_not_dvd).mpr hnd
  have hphi : m.totient = (r - 1) * (m / r).totient := by
    have h2 : (r * (m / r)).totient = m.totient := by rw [hrm']
    rw [← h2, Nat.totient_mul hcr, Nat.totient_prime hrpr]
  -- positivity: if 3*phi(m/r) < m/r then (r-1)*3*phi(m/r) < (r-1)*(m/r),
  -- but (r-1)*3*phi(m/r) = 3*phi(m) = m+d = (r-1)*(m/r) + (m/r) + d
  have hpos : m / r ≤ 3 * (m / r).totient := by
    by_contra h
    have hlt : 3 * (m / r).totient < m / r := by omega
    have h1 : (r - 1) * (3 * (m / r).totient) < (r - 1) * (m / r) :=
      Nat.mul_lt_mul_of_pos_left hlt (by omega)
    have h2 : (r - 1) * (3 * (m / r).totient) = 3 * m.totient := by
      rw [hphi]; ring
    rw [h2, heq] at h1
    have e2 : r * (m / r) = (r - 1) * (m / r) + (m / r) := by
      have hr1 : (r - 1) + 1 = r := by omega
      have h4 : ((r - 1) + 1) * (m / r) = (r - 1) * (m / r) + (m / r) := by
        rw [add_mul, one_mul]
      rw [hr1] at h4
      exact h4
    omega
  -- (I1)
  have hI1 : (r - 1) * (3 * (m / r).totient - m / r) = m / r + d := by
    have e1 : (r - 1) * (3 * (m / r).totient - m / r)
        = (r - 1) * (3 * (m / r).totient) - (r - 1) * (m / r) :=
      Nat.mul_sub_left_distrib _ _ _
    have e2 : (r - 1) * (3 * (m / r).totient) = 3 * m.totient := by
      rw [hphi]; ring
    have e3 : m = (r - 1) * (m / r) + (m / r) := by
      have hr1 : (r - 1) + 1 = r := by omega
      have h4 : ((r - 1) + 1) * (m / r) = (r - 1) * (m / r) + (m / r) := by
        rw [add_mul, one_mul]
      rw [hr1] at h4
      omega
    rw [e1, e2, heq]
    omega
  -- (I2)
  have hI2 : r * (3 * (m / r).totient - m / r) = 3 * (m / r).totient + d := by
    have e1 : r * (3 * (m / r).totient - m / r)
        = r * (3 * (m / r).totient) - r * (m / r) := Nat.mul_sub_left_distrib _ _ _
    rw [e1, hrm']
    have hge : m ≤ 3 * ((r - 1) * (m / r).totient) := by
      have e : 3 * ((r - 1) * (m / r).totient) = 3 * m.totient := by
        rw [hphi]
      rw [e]
      omega
    have e3 : r * (3 * (m / r).totient)
        = 3 * (m / r).totient + 3 * ((r - 1) * (m / r).totient) := by
      have hsplit : r * (3 * (m / r).totient)
          = ((r - 1) + 1) * (3 * (m / r).totient) := by
        congr 1
        omega
      rw [hsplit, add_mul, one_mul]
      ring
    rw [e3]
    generalize hX : 3 * ((r - 1) * (m / r).totient) = X
    have hge' : m ≤ X := by rw [← hX]; exact hge
    have hXd : X = m + d := by
      rw [← hX]
      have e : 3 * ((r - 1) * (m / r).totient) = 3 * m.totient := by
        rw [hphi]
      rw [e]
      exact heq
    omega
  exact ⟨hpos, hI1, hI2⟩

/-- t269: THE PROMOTION IS CONDITIONAL - SUB-DESCENT PAIR EXISTS GIVEN (STAR).
If the re-entry cofactor C = 3*phi(m/r) - m/r divides m/r + 1 (the single
sharp condition the whole d >= 3 core reduces to), then q' := (m/r+1)/C + 1
is a genuine sub-level descent partner:
    C * (q'-1) = m/r + 1   and   q' * C = 3*phi(m/r) + 1,
exactly the descent equations (II),(I) of the top level with (C, q', m/r) in
place of (d, q, m) - the descent pair REPLICATES. -/
lemma core_subdescent_pair (m r d : ℕ) (hr : r ∈ m.primeFactors)
    (hmsq : Squarefree m) (heq : 3 * m.totient = m + d)
    (hstar : (3 * (m / r).totient - m / r) ∣ m / r + 1) :
    ∃ q', 2 ≤ q' ∧ (3 * (m / r).totient - m / r) * (q' - 1) = m / r + 1
      ∧ q' * (3 * (m / r).totient - m / r) = 3 * (m / r).totient + 1 := by
  obtain ⟨hpos, hI1, -⟩ := core_cofactor_id m r d hr hmsq heq
  set C := 3 * (m / r).totient - m / r with hCdef
  have hrpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hr2 : 2 ≤ r := hrpr.two_le
  have hrm : r ∣ m := Nat.dvd_of_mem_primeFactors hr
  have hm0 : m ≠ 0 := by
    intro h
    subst h
    have hu := hmsq 2 (Nat.dvd_zero 4)
    rw [Nat.isUnit_iff] at hu
    omega
  have hmp : 0 < m / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrm) (by omega)
  have hC1 : 1 ≤ C := by
    by_contra h
    have hC0 : C = 0 := by omega
    have e : (r - 1) * C = m / r + d := hI1
    rw [hC0] at e
    omega
  have hCle : C ≤ m / r + 1 := Nat.le_of_dvd (by omega) hstar
  have hdiv : 0 < (m / r + 1) / C := Nat.div_pos hCle hC1
  have hmul : C * ((m / r + 1) / C) = m / r + 1 := Nat.mul_div_cancel' hstar
  have hCadd : C + m / r = 3 * (m / r).totient := by
    have e := Nat.sub_add_cancel hpos
    omega
  refine ⟨(m / r + 1) / C + 1, by omega, ?_, ?_⟩
  · have e : ((m / r + 1) / C + 1 - 1) = (m / r + 1) / C := by omega
    rw [e]
    omega
  · have e1 : ((m / r + 1) / C + 1) * C = (m / r + 1) + C := by
      have e2 : ((m / r + 1) / C + 1) * C
          = ((m / r + 1) / C) * C + 1 * C := by rw [add_mul]
      rw [e2]
      have e3 : 1 * C = C := by ring
      rw [e3]
      have e4 : ((m / r + 1) / C) * C = C * ((m / r + 1) / C) := by ring
      rw [e4, hmul]
    omega

/-- t269: THE SIZE BOUND IS FREE. Any sub-level partner q' of the re-entry
cofactor satisfies q' <= r: C*(q'-1) = m/r+1 <= m/r+d = (r-1)*C and C >= 1.
So the promoted sub-solution n' = q'*(m/r) obeys n' <= r*(m/r) = m < k -
the descent is well-founded with NO extra size argument. -/
lemma core_subdescent_size (m r d : ℕ) (hr : r ∈ m.primeFactors)
    (hmsq : Squarefree m) (heq : 3 * m.totient = m + d) (hd1 : 1 ≤ d) (q' : ℕ)
    (hstar : (3 * (m / r).totient - m / r) ∣ m / r + 1)
    (hpair : (3 * (m / r).totient - m / r) * (q' - 1) = m / r + 1) :
    q' ≤ r := by
  obtain ⟨-, hI1, -⟩ := core_cofactor_id m r d hr hmsq heq
  have hrpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hr2 : 2 ≤ r := hrpr.two_le
  have hrm : r ∣ m := Nat.dvd_of_mem_primeFactors hr
  have hm0 : m ≠ 0 := by
    intro h
    subst h
    have hu := hmsq 2 (Nat.dvd_zero 4)
    rw [Nat.isUnit_iff] at hu
    omega
  have hmp : 0 < m / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrm) (by omega)
  set C := 3 * (m / r).totient - m / r with hCdef
  have hC1 : 1 ≤ C := by
    by_contra h
    have hC0 : C = 0 := by omega
    have e : (r - 1) * C = m / r + d := hI1
    rw [hC0] at e
    omega
  have e1 : m / r + 1 ≤ m / r + d := by omega
  have e2 : (r - 1) * C = m / r + d := hI1
  have e3 : C * (r - 1) = (r - 1) * C := by ring
  have e4 : C * (q' - 1) ≤ C * (r - 1) := by omega
  have e5 : (q' - 1) * C ≤ (r - 1) * C := by
    have a : (q' - 1) * C = C * (q' - 1) := by ring
    have b : (r - 1) * C = C * (r - 1) := by ring
    omega
  have h6 : q' - 1 ≤ r - 1 := Nat.le_of_mul_le_mul_right e5 hC1
  omega

/-- t269: THE SUB-SOLUTION. Given the sub-level descent equation
C*(q'-1) = m/r+1 (hpair1; the companion hpair2 : q'*C = 3*phi(m/r)+1 is
derivable from it) and q' prime with q' !| m/r, the number n' = q'*(m/r) is
a genuine solution of the SAME equation: n' + 1 = 3*phi(n'). -/
lemma core_sub_solution (m r q' : ℕ) (hq : Nat.Prime q') (hnd : ¬ q' ∣ m / r)
    (hpos : m / r ≤ 3 * (m / r).totient)
    (hpair1 : (3 * (m / r).totient - m / r) * (q' - 1) = m / r + 1) :
    q' * (m / r) + 1 = 3 * (q' * (m / r)).totient := by
  have hcr : Nat.Coprime q' (m / r) := (hq.coprime_iff_not_dvd).mpr hnd
  have hphi : (q' * (m / r)).totient = (q' - 1) * (m / r).totient := by
    rw [Nat.totient_mul hcr, Nat.totient_prime hq]
  have hCadd : (3 * (m / r).totient - m / r) + m / r = 3 * (m / r).totient :=
    Nat.sub_add_cancel hpos
  have e1 : 3 * (q' * (m / r)).totient = 3 * ((q' - 1) * (m / r).totient) := by
    rw [hphi]
  have e2 : 3 * ((q' - 1) * (m / r).totient)
      = (q' - 1) * (3 * (m / r).totient) := by ring
  have e3 : (q' - 1) * (3 * (m / r).totient)
      = (q' - 1) * ((3 * (m / r).totient - m / r) + m / r) := by rw [hCadd]
  have e4 : (q' - 1) * ((3 * (m / r).totient - m / r) + m / r)
      = (q' - 1) * (3 * (m / r).totient - m / r) + (q' - 1) * (m / r) := by
    rw [Nat.mul_add]
  have e5 : (q' - 1) * (3 * (m / r).totient - m / r) = m / r + 1 := by
    have e : (3 * (m / r).totient - m / r) * (q' - 1)
        = (q' - 1) * (3 * (m / r).totient - m / r) := by ring
    omega
  have e6 : (q' - 1) * (m / r) + (m / r) = q' * (m / r) := by
    have hq1 : q' - 1 + 1 = q' := by
      by_contra h
      have h0 : q' = 0 := by omega
      subst h0
      omega
    have h4 : (q' - 1 + 1) * (m / r) = (q' - 1) * (m / r) + (m / r) := by
      rw [add_mul, one_mul]
    rw [hq1] at h4
    exact h4.symm
  omega

/-- t269: THE WALL, LOCALIZED. In the core world (d >= 1) the promotion
condition (STAR) C | m/r+1 is EQUIVALENT to C | d-1 - a single sharp
divisibility between the re-entry cofactor and d-1. This is the exact delta
between the proved re-entry congruences and a genuine sub-solution. -/
lemma core_star_equiv (m r d : ℕ) (hr : r ∈ m.primeFactors) (hmsq : Squarefree m)
    (heq : 3 * m.totient = m + d) (hd1 : 1 ≤ d) :
    (3 * (m / r).totient - m / r) ∣ m / r + 1 ↔
    (3 * (m / r).totient - m / r) ∣ d - 1 := by
  obtain ⟨-, hI1, -⟩ := core_cofactor_id m r d hr hmsq heq
  have hdiv : (3 * (m / r).totient - m / r) ∣
      (r - 1) * (3 * (m / r).totient - m / r) := ⟨r - 1, by ring⟩
  have e2a : (m / r + 1) + (d - 1)
      = (r - 1) * (3 * (m / r).totient - m / r) := by omega
  have e2b : (d - 1) + (m / r + 1)
      = (r - 1) * (3 * (m / r).totient - m / r) := by omega
  constructor
  · intro h
    have e : (3 * (m / r).totient - m / r) ∣ (m / r + 1) + (d - 1) := by
      rw [e2a]; exact hdiv
    exact (Nat.dvd_add_iff_right h).mpr e
  · intro h
    have e : (3 * (m / r).totient - m / r) ∣ (d - 1) + (m / r + 1) := by
      rw [e2b]; exact hdiv
    exact (Nat.dvd_add_iff_right h).mpr e

end T269Promotion
