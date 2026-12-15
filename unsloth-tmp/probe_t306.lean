import Mathlib

/-!
# t306 PROBE r4 - calculus + norm_num patterns for the sharpened F3 (Route B).
r3 fixes: HDEN indent parameterized (r3's fixed 4-space template broke P3's nested hder
block); dead branches cut (funext/norm_num flagged never-executed -> warning profile must
stay empty). Live chains: `first | rfl | (site-specific simp; field_simp; ring)`.
-/

set_option maxHeartbeats 800000

open Set Real

-- P6: constant-chain endpoint (1093/1092 <= c)
example : (1093:ℝ)/1092 ≤ (25023:ℝ)/25000 := by norm_num

-- P7: log_div inversion pattern (for Rlog_gt)
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : -Real.log (a/b) = Real.log (b/a) := by
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb), Real.log_div (ne_of_gt hb) (ne_of_gt ha)]
  ring

-- P8: interior of Icc
example : interior (Icc (0:ℝ) 1) = Ioo (0:ℝ) 1 := interior_Icc

-- P1: derivative of psi at x in (0,1)
example (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t : ℝ => t + t*t/(2*(1-t)) + Real.log (1-t)) (x^2/(2*(1-x)^2)) x := by
  have hx1' : (1:ℝ) - x ≠ 0 := by have := hx.2; linarith
  have hden : HasDerivAt (fun t : ℝ => (2:ℝ)*(1-t)) (-2) x := by
    have := ((hasDerivAt_id' (x := x)).const_sub (1:ℝ)).const_mul (2:ℝ)
    convert this using 1 <;> first | rfl | ring
  have hne : (2:ℝ)*(1-x) ≠ 0 := mul_ne_zero (by norm_num) hx1'
  have hfrac := ((hasDerivAt_id' (x := x)).mul (hasDerivAt_id' (x := x))).div hden hne
  have hlog := ((hasDerivAt_id' (x := x)).const_sub (1:ℝ)).log hx1'
  have := (hasDerivAt_id' (x := x)).add hfrac |>.add hlog
  convert this using 1 <;> first | rfl | (simp only [Pi.mul_apply]; field_simp; ring)

-- P2: derivative of g at u > 0
example (u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun t : ℝ => Real.log (1+t) - (t - t^2/2 + t^3/3 - t^4/4)) (u^4/(1+u)) u := by
  have hne : (1:ℝ) + u ≠ 0 := by linarith
  have hlog := ((hasDerivAt_const u (1:ℝ)).add (hasDerivAt_id' (x := u))).log hne
  have hp2 := (hasDerivAt_pow 2 u).div_const (2:ℝ)
  have hp3 := (hasDerivAt_pow 3 u).div_const (3:ℝ)
  have hp4 := (hasDerivAt_pow 4 u).div_const (4:ℝ)
  have hpoly := ((hasDerivAt_id' (x := u)).sub hp2 |>.add hp3).sub hp4
  have := hlog.sub hpoly
  convert this using 1 <;> first | rfl | (simp only [Pi.add_apply, show (2:ℕ)-1 = 1 from rfl, show (3:ℕ)-1 = 2 from rfl, show (4:ℕ)-1 = 3 from rfl]; field_simp; ring)

-- P3: END-TO-END Lemma A
example (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    -Real.log (1-x) ≤ x + x^2/(2*(1-x)) := by
  have hder : ∀ t ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun s : ℝ => s + s*s/(2*(1-s)) + Real.log (1-s)) (t^2/(2*(1-t)^2)) t := by
    intro t ht
    have ht1' : (1:ℝ) - t ≠ 0 := by have := ht.2; linarith
    have hden : HasDerivAt (fun s : ℝ => (2:ℝ)*(1-s)) (-2) t := by
      have := ((hasDerivAt_id' (x := t)).const_sub (1:ℝ)).const_mul (2:ℝ)
      convert this using 1 <;> first | rfl | ring
    have hne : (2:ℝ)*(1-t) ≠ 0 := mul_ne_zero (by norm_num) ht1'
    have hfrac := ((hasDerivAt_id' (x := t)).mul (hasDerivAt_id' (x := t))).div hden hne
    have hlog := ((hasDerivAt_id' (x := t)).const_sub (1:ℝ)).log ht1'
    have := (hasDerivAt_id' (x := t)).add hfrac |>.add hlog
    convert this using 1 <;> first | rfl | (simp only [Pi.mul_apply]; field_simp; ring)
  have hmono : MonotoneOn (fun t : ℝ => t + t*t/(2*(1-t)) + Real.log (1-t)) (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) x) ?hcont ?hdiff ?hnn
    · have hne : ∀ t ∈ Icc (0:ℝ) x, (2:ℝ)*(1-t) ≠ 0 := by
        intro t ht; have : t ≤ x := ht.2
        have : (1:ℝ) - t ≠ 0 := by linarith
        exact mul_ne_zero (by norm_num) this
      have hne2 : ∀ t ∈ Icc (0:ℝ) x, (1:ℝ)-t ≠ 0 := by
        intro t ht; have : t ≤ x := ht.2; linarith
      exact ((continuousOn_id.add
        ((continuous_id.mul continuous_id).continuousOn.div
          ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn) hne)).add
        ((continuousOn_const.sub continuousOn_id).log hne2))
    · rw [interior_Icc]
      exact fun t ht => (hder t ⟨ht.1, by linarith [ht.2, hx1]⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hder t ⟨ht.1, by linarith [ht.2, hx1]⟩).deriv]
      exact div_nonneg (sq_nonneg _) (by positivity)
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) x := ⟨le_rfl, by linarith⟩
  have hxf : x ∈ Icc (0:ℝ) x := ⟨by linarith, le_rfl⟩
  have := hmono h0 hxf (by linarith)
  have hle : (0:ℝ) ≤ x + x*x/(2*(1-x)) + Real.log (1-x) := by simpa using this
  simp only [pow_two]
  linarith

-- P4: END-TO-END Lemma B
example (u : ℝ) (hu : 0 ≤ u) : u - u^2/2 + u^3/3 - u^4/4 ≤ Real.log (1+u) := by
  obtain hu0 | h0 := eq_or_lt_of_le hu
  · subst hu0
    simp
  · have hder : ∀ t ∈ Ioo (0:ℝ) u,
        HasDerivAt (fun s : ℝ => Real.log (1+s) - (s - s^2/2 + s^3/3 - s^4/4))
          (t^4/(1+t)) t := by
      intro t ht
      have hne : (1:ℝ) + t ≠ 0 := by have := ht.1; linarith
      have hlog := ((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id' (x := t))).log hne
      have hp2 := (hasDerivAt_pow 2 t).div_const (2:ℝ)
      have hp3 := (hasDerivAt_pow 3 t).div_const (3:ℝ)
      have hp4 := (hasDerivAt_pow 4 t).div_const (4:ℝ)
      have hpoly := ((hasDerivAt_id' (x := t)).sub hp2 |>.add hp3).sub hp4
      have := hlog.sub hpoly
      convert this using 1 <;> first | rfl | (simp only [Pi.add_apply, show (2:ℕ)-1 = 1 from rfl, show (3:ℕ)-1 = 2 from rfl, show (4:ℕ)-1 = 3 from rfl]; field_simp; ring)
    have hmono : MonotoneOn (fun t : ℝ => Real.log (1+t) - (t - t^2/2 + t^3/3 - t^4/4)) (Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) u) ?hcont ?hdiff ?hnn
      · have hne : ∀ t ∈ Icc (0:ℝ) u, (1:ℝ)+t ≠ 0 := by
          intro t ht; have : (0:ℝ) ≤ t := ht.1; linarith
        have hlogC : ContinuousOn (fun t : ℝ => Real.log (1+t)) (Icc 0 u) :=
          (continuousOn_const.add continuousOn_id).log hne
        have hpolyC : ContinuousOn (fun t : ℝ => t - t^2/2 + t^3/3 - t^4/4) (Icc 0 u) :=
          (by continuity : Continuous (fun t : ℝ => t - t^2/2 + t^3/3 - t^4/4)).continuousOn
        exact hlogC.sub hpolyC
      · rw [interior_Icc]
        exact fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hder t ht).deriv]
        exact div_nonneg (by positivity) (by linarith [ht.1])
    have h0' : (0:ℝ) ∈ Icc (0:ℝ) u := ⟨le_rfl, by linarith⟩
    have huf : u ∈ Icc (0:ℝ) u := ⟨by linarith, le_rfl⟩
    have := hmono h0' huf (by linarith)
    have hle : (0:ℝ) ≤ Real.log (1+u) - (u - u^2/2 + u^3/3 - u^4/4) := by simpa using this
    linarith

-- P5: HEAVY norm_num (the Rlog_gt certification step)
def Pun6 : ℕ := 63135871162842097884179581124881327952924984584024728848728095770393155902912238387361453954790415812307887794828142967219275046006114059741217487766133667609172037
def Pud6 : ℕ := 66482853354911894431616795194010113426248343067962575975534080720576401114931523456835168717835770121284587474040376241479529529344000000000000000000000000000000000
noncomputable def u6 : ℝ := ((Pud6:ℝ) - Pun6) / (Pun6:ℝ)

example : u6 - u6^2/2 + u6^3/3 - u6^4/4 > (51607/10^6 : ℝ) * (25023/25000) := by
  simp only [u6, Pun6, Pud6]
  norm_num

example : (0:ℝ) ≤ u6 := by
  simp only [u6]
  apply div_nonneg
  · simp only [Pun6, Pud6]; norm_num
  · simp only [Pun6]; norm_num

example : u6 - u6^2/2 + u6^3/3 - u6^4/4 > (1291361961:ℝ)/25000000000 := by
  simp only [u6, Pun6, Pud6]
  norm_num
