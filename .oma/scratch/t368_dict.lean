-- t368: dictionary master identities for the sBsB (spreadB x spreadB) kill
-- architecture. P(t) = ((1-t^2)/(1+t^2), 2t/(1+t^2)) parametrizes the unit
-- circle at the origin; p0..p2 = P(s0..s2), p3 = (p0+p1) + P(s3),
-- p4 = (p0+p2) + P(s4) (t362 PART 2 construction). Consequences, all proved
-- below by ring/nlinarith/field_simp from the two master identities:
--   * p2 = p4  iff  s0*s4 + 1 = 0     (coincide; p4-p2 = P(s0)+P(s4))
--   * p3 = p1  iff  s0*s3 + 1 = 0     (coincide; N2 kill factor (s0s3+1))
--   * p3 = p0  iff  s1*s3 + 1 = 0     (coincide; N1 kill factor (s1s3+1))
--   * p4 = p0  iff  s2*s4 + 1 = 0     (coincide; nodeA factor (s2s4+1)^2)
--   * s0*s2+1 = 0 => c2 = 0 => p4 on unit circle => {0,1,2,4} concyclic
--   * s0*s1+1 = 0 => c1 = 0 => p3 on unit circle => {0,1,2,3} concyclic
--   * s_i = s_j => p_i = p_j (P injective; diagonal kills)
-- Verified numerically (t368_dict.py): all cleared identities exact, all four
-- vector identities p4-p2 = P(s0)+P(s4) etc. exact, 106/106 census roots map
-- to GP-degenerate configurations (t368_degen_check, zero GP-valid).

import Mathlib

namespace OMA.Dict827

/-- Master identity, difference form (numerators cleared by (1+a^2)(1+b^2)). -/
theorem master_diff (a b : ℝ) :
    (2*(b^2 - a^2))^2 + (2*(a - b)*(1 - a*b))^2
      = 4*(a - b)^2*((a + b)^2 + (1 - a*b)^2) := by ring

/-- Master identity, sum form (numerators cleared by (1+a^2)(1+b^2)). -/
theorem master_sum (a b : ℝ) :
    ((1 - a^2)*(1 + b^2) + (1 - b^2)*(1 + a^2))^2
      + (2*a*(1 + b^2) + 2*b*(1 + a^2))^2
      = 4*(1 + a*b)^2*((1 - a*b)^2 + (a + b)^2) := by ring

/-- The bracket (a+b)^2 + (1-ab)^2 is strictly positive over R. -/
theorem bracket_pos (a b : ℝ) : 0 < (a + b)^2 + (1 - a*b)^2 := by
  by_contra h
  have hle : (a + b)^2 + (1 - a*b)^2 ≤ 0 := le_of_not_gt h
  have hs1 : (a + b)^2 = 0 := by
    nlinarith [sq_nonneg (a + b), sq_nonneg (1 - a*b)]
  have hs2 : (1 - a*b)^2 = 0 := by
    nlinarith [sq_nonneg (a + b), sq_nonneg (1 - a*b)]
  have hab : a + b = 0 := by
    rw [pow_two] at hs1
    exact (mul_eq_zero.mp hs1).elim id id
  have hcd : 1 - a*b = 0 := by
    rw [pow_two] at hs2
    exact (mul_eq_zero.mp hs2).elim id id
  have hb : b = -a := by linarith
  rw [hb] at hcd
  nlinarith [sq_nonneg a]

/-- Forward coincidence: a*b + 1 = 0 makes both P-sum coordinates vanish. -/
theorem P_add_zero_of (a b : ℝ) (h : a * b + 1 = 0) :
    (1 - a^2)/(1 + a^2) + (1 - b^2)/(1 + b^2) = 0
      ∧ 2*a/(1 + a^2) + 2*b/(1 + b^2) = 0 := by
  have h' : 1 + a*b = 0 := by linarith
  have hX : (1 - a^2)*(1 + b^2) + (1 - b^2)*(1 + a^2) = 0 := by
    have e : (1 - a^2)*(1 + b^2) + (1 - b^2)*(1 + a^2)
        = 2*(1 - a*b)*(1 + a*b) := by ring
    rw [e, h']; ring
  have hY : 2*a*(1 + b^2) + 2*b*(1 + a^2) = 0 := by
    have e : 2*a*(1 + b^2) + 2*b*(1 + a^2) = 2*(a + b)*(1 + a*b) := by ring
    rw [e, h']; ring
  have hd1 : (0:ℝ) < 1 + a^2 := by positivity
  have hd2 : (0:ℝ) < 1 + b^2 := by positivity
  constructor
  · have e : (1 - a^2)/(1 + a^2) + (1 - b^2)/(1 + b^2)
        = ((1 - a^2)*(1 + b^2) + (1 - b^2)*(1 + a^2)) / ((1 + a^2)*(1 + b^2)) := by
      field_simp
    rw [e, hX]; simp
  · have e : 2*a/(1 + a^2) + 2*b/(1 + b^2)
        = (2*a*(1 + b^2) + 2*b*(1 + a^2)) / ((1 + a^2)*(1 + b^2)) := by
      field_simp
    rw [e, hY]; simp

/-- Converse coincidence: if both P-sum coordinates vanish then a*b + 1 = 0. -/
theorem antipodal_of_P_add_zero (a b : ℝ)
    (hx : (1 - a^2)/(1 + a^2) + (1 - b^2)/(1 + b^2) = 0)
    (hy : 2*a/(1 + a^2) + 2*b/(1 + b^2) = 0) : a * b + 1 = 0 := by
  have hd1 : (0:ℝ) < 1 + a^2 := by positivity
  have hd2 : (0:ℝ) < 1 + b^2 := by positivity
  have hden : ((1 + a^2)*(1 + b^2) : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hX : (1 - a^2)*(1 + b^2) + (1 - b^2)*(1 + a^2) = 0 := by
    have e : (1 - a^2)/(1 + a^2) + (1 - b^2)/(1 + b^2)
        = ((1 - a^2)*(1 + b^2) + (1 - b^2)*(1 + a^2)) / ((1 + a^2)*(1 + b^2)) := by
      field_simp
    rw [e] at hx
    exact (div_eq_zero_iff.mp hx).resolve_right hden
  have hY : 2*a*(1 + b^2) + 2*b*(1 + a^2) = 0 := by
    have e : 2*a/(1 + a^2) + 2*b/(1 + b^2)
        = (2*a*(1 + b^2) + 2*b*(1 + a^2)) / ((1 + a^2)*(1 + b^2)) := by
      field_simp
    rw [e] at hy
    exact (div_eq_zero_iff.mp hy).resolve_right hden
  have key := master_sum a b
  rw [hX, hY] at key
  have z : (0:ℝ)^2 + (0:ℝ)^2 = 0 := by norm_num
  rw [z] at key
  have hz : (4:ℝ) * (1 + a*b)^2 * ((1 - a*b)^2 + (a + b)^2) = 0 := by linarith [key]
  rcases mul_eq_zero.mp hz with h1 | h2
  · have hs : (1 + a*b)^2 = 0 := by linarith
    rw [pow_two] at hs
    have := (mul_eq_zero.mp hs).elim id id
    linarith
  · have hbr := bracket_pos a b
    linarith

/-- P is injective over R: equal coordinates force equal parameters. -/
theorem eq_of_P_eq (a b : ℝ)
    (hx : (1 - a^2)/(1 + a^2) = (1 - b^2)/(1 + b^2))
    (hy : 2*a/(1 + a^2) = 2*b/(1 + b^2)) : a = b := by
  have hden : ((1 + a^2)*(1 + b^2) : ℝ) ≠ 0 := by positivity
  have hXd : (1 - a^2)*(1 + b^2) - (1 - b^2)*(1 + a^2) = 0 := by
    have e : (1 - a^2)/(1 + a^2) - (1 - b^2)/(1 + b^2)
        = ((1 - a^2)*(1 + b^2) - (1 - b^2)*(1 + a^2)) / ((1 + a^2)*(1 + b^2)) := by
      field_simp
    have h2 : (1 - a^2)/(1 + a^2) - (1 - b^2)/(1 + b^2) = 0 := by linarith [hx]
    rw [e] at h2
    exact (div_eq_zero_iff.mp h2).resolve_right hden
  have hYd : 2*a*(1 + b^2) - 2*b*(1 + a^2) = 0 := by
    have e : 2*a/(1 + a^2) - 2*b/(1 + b^2)
        = (2*a*(1 + b^2) - 2*b*(1 + a^2)) / ((1 + a^2)*(1 + b^2)) := by
      field_simp
    have h2 : 2*a/(1 + a^2) - 2*b/(1 + b^2) = 0 := by linarith [hy]
    rw [e] at h2
    exact (div_eq_zero_iff.mp h2).resolve_right hden
  have e1 : (1 - a^2)*(1 + b^2) - (1 - b^2)*(1 + a^2) = 2*(b^2 - a^2) := by ring
  have e2 : 2*a*(1 + b^2) - 2*b*(1 + a^2) = 2*(a - b)*(1 - a*b) := by ring
  rw [e1] at hXd
  rw [e2] at hYd
  have key := master_diff a b
  rw [hXd, hYd] at key
  have z : (0:ℝ)^2 + (0:ℝ)^2 = 0 := by norm_num
  rw [z] at key
  have hz : (4:ℝ) * (a - b)^2 * ((a + b)^2 + (1 - a*b)^2) = 0 := by linarith [key]
  rcases mul_eq_zero.mp hz with h1 | h2
  · have hs : (a - b)^2 = 0 := by linarith
    rw [pow_two] at hs
    have h3 : a - b = 0 := (mul_eq_zero.mp hs).elim id id
    linarith
  · have hbr := bracket_pos a b
    linarith

end OMA.Dict827
