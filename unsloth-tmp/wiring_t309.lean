-- wiring_t309.lean (t309) - END-TO-END kernel file for leaf
-- oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 ("13-in-S branch kill").
-- = t306 analysis section VERBATIM (H2core_sharp_t306.lean, set_option line to
-- EOF: factor/Pun/Pud/uPu + 10 analytic theorems incl. sum_lower_gt_decimal)
-- + t307/t308 census+glue section VERBATIM (glue_bridge_t308.lean, abbrev
-- ValidPrime to EOF: ValidPrime + census + R_to_Q + census_step)
-- + NEW t309 wiring section (probe-validated: probe_t309.lean r1 RC=1 ->
-- r2 RC=0 zero warnings). Zero name collisions between source sections
-- (asserted below). Zero sorry. Pin: Mathlib v4.33.1.

import Mathlib

set_option maxHeartbeats 800000

open Set Real

-- ============ Data (t304 literals, extracted programmatically - never hand-typed) ============

noncomputable def factor (q : ℕ) : ℝ := ((q - 1 : ℝ)) / q

def Pun : ℕ := 63135871162842097884179581124881327952924984584024728848728095770393155902912238387361453954790415812307887794828142967219275046006114059741217487766133667609172037

def Pud : ℕ := 66482853354911894431616795194010113426248343067962575975534080720576401114931523456835168717835770121284587474040376241479529529344000000000000000000000000000000000

/-- u = (Pud - Pun)/Pun: -log(Pu) = log(1+u); Lemma B at this u certifies
-log(Pu) > (51607/10^6)*(25023/25000) via the quartic partial sum. -/
noncomputable def uPu : ℝ := ((Pud:ℝ) - Pun)/(Pun:ℝ)


-- ============ Lemma A (psi-monotonicity, Route B core) ============

/-- **Lemma A**: for x in (0,1), -log(1-x) <= x + x^2/(2*(1-x)).
Per-prime use (x = 1/q, q >= 547): -log(1-1/q) <= (1/q)*(1 + 1/(2*(q-1)))
<= (1/q)*(1093/1092) <= (c/q) with c = 25023/25000.
Proof: psi(t) = t + t*t/(2*(1-t)) + log(1-t) has psi(0) = 0 and psi >= 0 on
Icc 0 x via monotoneOn_of_deriv_nonneg (convex_Icc; interior_Icc; the HasDerivAt
chain for psi' = t^2/(2*(1-t)^2) >= 0 uses hasDerivAt_id'/.mul/.div/.const_sub/
.log and `convert this using 1 <;> first | rfl | (simp only [Pi.mul_apply];
field_simp; ring)` - the rfl branch closes instance residuals by defeq). -/
theorem neg_log_one_sub_le (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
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



-- ============ Lemma B (quartic lower bound for log(1+u)) ============

/-- **Lemma B**: for u >= 0, S4(u) := u - u^2/2 + u^3/3 - u^4/4 <= log(1+u).
g = log(1+t) - S4(t): g(0) = 0, g'(t) = t^4/(1+t) >= 0 on (0,infty) -> g monotone
on Icc 0 u. Kernel route to `neg_log_Pu_gt` below (S4 at u = (Pud-Pun)/Pun clears
the 0.05165447844... threshold with exact margin ~4.2e-7; S2 misses by 4.7e-5). -/
theorem log_one_add_ge (u : ℝ) (hu : 0 ≤ u) :
    u - u^2/2 + u^3/3 - u^4/4 ≤ Real.log (1+u) := by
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



-- ============ Per-prime sharpened bound ============

theorem factor_ne_zero (q : ℕ) (hq : 547 ≤ q) : factor q ≠ 0 := by
  have hqR : (547:ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0:ℝ) < factor q := by
    simp only [factor]
    exact div_pos (by linarith) (by linarith)
  linarith

/-- **F3-sharp (per-factor)**: for q >= 547, log(factor q) >= -(25023/25000)*(1/q).
Chain: Lemma A at x = 1/q; 1/q + (1/q)^2/(2*(1-1/q)) = (1/q)*(1 + 1/(2*(q-1)))
(field_simp + ring); 1 + 1/(2*(q-1)) <= 1093/1092 (one_div_le_one_div_of_le from
q >= 547); 1093/1092 <= 25023/25000 (norm_num, margin 29/6825000). -/
theorem factor_log_bound_sharp (q : ℕ) (hq : 547 ≤ q) :
    Real.log (factor q) ≥ -(25023/25000 : ℝ) * (1/(q:ℝ)) := by
  have hqR : (547:ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0:ℝ) < q := by linarith
  have hq0 : (q:ℝ) ≠ 0 := ne_of_gt hqpos
  have hx0 : (0 : ℝ) < 1/(q:ℝ) := by positivity
  have hx1 : 1/(q:ℝ) < 1 := (div_lt_one hqpos).mpr (by linarith)
  have hne1 : (1:ℝ) - 1/(q:ℝ) ≠ 0 := by linarith
  have hne2 : (2:ℝ)*(1 - 1/(q:ℝ)) ≠ 0 := mul_ne_zero (by norm_num) hne1
  have hqm1 : (q:ℝ) - 1 ≠ 0 := by linarith
  have hne3 : (2:ℝ)*((q:ℝ)-1) ≠ 0 := mul_ne_zero (by norm_num) hqm1
  have hA := neg_log_one_sub_le (1/(q:ℝ)) hx0 hx1
  have hfac : factor q = 1 - 1/(q:ℝ) := by
    simp only [factor]
    field_simp
  have hEq : 1/(q:ℝ) + (1/(q:ℝ))^2/(2*(1 - 1/(q:ℝ)))
      = (1/(q:ℝ)) * (1 + 1/(2*((q:ℝ)-1))) := by
    field_simp
  have hB : 1 + 1/(2*((q:ℝ)-1)) ≤ (1093:ℝ)/1092 := by
    have h1092 : (1092:ℝ) ≤ 2*((q:ℝ)-1) := by linarith
    have h2 : 1/(2*((q:ℝ)-1)) ≤ 1/(1092:ℝ) :=
      one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (1092:ℝ)) h1092
    linarith
  have hC : (1093:ℝ)/1092 ≤ (25023:ℝ)/25000 := by norm_num
  have hE : 1/(q:ℝ) + (1/(q:ℝ))^2/(2*(1 - 1/(q:ℝ)))
      ≤ (25023/25000:ℝ) * (1/(q:ℝ)) := by
    rw [hEq]
    have hBC : 1 + 1/(2*((q:ℝ)-1)) ≤ (25023:ℝ)/25000 := by linarith [hB, hC]
    have := mul_le_mul_of_nonneg_right hBC (by positivity : (0:ℝ) ≤ 1/(q:ℝ))
    linarith
  rw [hfac]
  linarith [hA, hE]


-- ============ F3 sharpened: the three sum bounds ============

/-- **F3-sharp (clean analytic)**: if every q in L is >= 547 and P = prod_L factor
satisfies 0 < P <= Pu, then sum_L 1/q >= (1-Pu)*(25000/25023) = 0.0502972666...
(t304's algebraic route gave (1-Pu)*546/547 = 0.0502515...; same spine, sharper
per-factor constant). -/
theorem sum_lower_sharp (L : Finset ℕ) (hL : ∀ q ∈ L, 547 ≤ q)
    (P : ℝ) (hPdef : P = ∏ q ∈ L, factor q) (hPpos : 0 < P)
    (hPLE : P ≤ (Pun:ℝ)/(Pud:ℝ)) :
    ∑ q ∈ L, (1:ℝ)/q ≥ (1 - (Pun:ℝ)/(Pud:ℝ)) * (25000/25023 : ℝ) := by
  have hnz : ∀ q ∈ L, factor q ≠ 0 := fun q hq => factor_ne_zero q (hL q hq)
  have hsum2 : ∑ q ∈ L, (-(25023/25000:ℝ)) * (1/(q:ℝ)) ≤ ∑ q ∈ L, Real.log (factor q) :=
    Finset.sum_le_sum (fun q hq => factor_log_bound_sharp q (hL q hq))
  have hsum3 : ∑ q ∈ L, (-(25023/25000:ℝ)) * (1/(q:ℝ))
      = (-(25023/25000:ℝ)) * ∑ q ∈ L, (1:ℝ)/q := by
    rw [← Finset.mul_sum]
  have hsum4 : (-(25023/25000:ℝ)) * ∑ q ∈ L, (1:ℝ)/q
      = -((25023/25000:ℝ) * ∑ q ∈ L, (1:ℝ)/q) := by ring
  have hlogP : Real.log P = ∑ q ∈ L, Real.log (factor q) := by
    rw [hPdef]
    exact Real.log_prod hnz
  have h3 : -Real.log P ≤ (25023/25000:ℝ) * ∑ q ∈ L, (1:ℝ)/q := by
    linarith [hsum2, hsum3, hsum4, hlogP]
  have hPu : (0:ℝ) < (Pun:ℝ)/(Pud:ℝ) := by
    simp only [Pun, Pud]
    norm_num
  have h4 : -Real.log ((Pun:ℝ)/(Pud:ℝ)) ≥ 1 - (Pun:ℝ)/(Pud:ℝ) := by
    have h6 : Real.log ((Pun:ℝ)/(Pud:ℝ)) ≤ (Pun:ℝ)/(Pud:ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hPu
    linarith
  have h7 : Real.log P ≤ Real.log ((Pun:ℝ)/(Pud:ℝ)) :=
    Real.log_le_log hPpos hPLE
  have h8 : 1 - (Pun:ℝ)/(Pud:ℝ) ≤ (25023/25000:ℝ) * ∑ q ∈ L, (1:ℝ)/q := by
    linarith [h3, h4, h7]
  have htrans : (1 - (Pun:ℝ)/(Pud:ℝ)) * (25000/25023:ℝ)
      = (1 - (Pun:ℝ)/(Pud:ℝ)) / (25023/25000:ℝ) := by
    field_simp
  rw [htrans, ge_iff_le]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < (25023:ℝ)/25000)]
  rw [mul_comm] at h8
  exact h8

/-- **F3-clean-sharp**: the human form, strengthened intermediate: sum_L 1/q >= 1/20
(certified: (1-Pu)*(25000/25023) >= 1/20 by norm_num on the 164-digit literals). -/
theorem sum_lower_clean_sharp (L : Finset ℕ) (hL : ∀ q ∈ L, 547 ≤ q)
    (P : ℝ) (hPdef : P = ∏ q ∈ L, factor q) (hPpos : 0 < P)
    (hPLE : P ≤ (Pun:ℝ)/(Pud:ℝ)) :
    ∑ q ∈ L, (1:ℝ)/q ≥ 1/20 := by
  have hR : (1 - (Pun:ℝ)/(Pud:ℝ)) * (25000/25023:ℝ) ≥ 1/20 := by
    have hPud : (0:ℝ) < (Pud:ℝ) := by
      simp only [Pud]
      norm_num
    have h1 : (1:ℝ) - (Pun:ℝ)/(Pud:ℝ) = ((Pud:ℝ) - Pun)/(Pud:ℝ) := by
      rw [← div_self (ne_of_gt hPud), sub_div]
    rw [h1, div_mul_div_comm]
    rw [ge_iff_le, div_le_div_iff₀ (by norm_num : (0:ℝ) < 20)
      (by simp only [Pud]; positivity)]
    simp only [Pun, Pud]
    norm_num
  exact hR.trans (sum_lower_sharp L hL P hPdef hPpos hPLE)

/-- **F3-analytic**: the recovered analytic bound sum_L 1/q >= -log(Pu)/c =
0.0516075020... (spine: c*sum >= -sum log(factor q) = -log P >= -log Pu; divide
by c > 0). -/
theorem sum_lower_Rlog (L : Finset ℕ) (hL : ∀ q ∈ L, 547 ≤ q)
    (P : ℝ) (hPdef : P = ∏ q ∈ L, factor q) (hPpos : 0 < P)
    (hPLE : P ≤ (Pun:ℝ)/(Pud:ℝ)) :
    ∑ q ∈ L, (1:ℝ)/q ≥ -Real.log ((Pun:ℝ)/(Pud:ℝ)) / (25023/25000:ℝ) := by
  have hnz : ∀ q ∈ L, factor q ≠ 0 := fun q hq => factor_ne_zero q (hL q hq)
  have hsum2 : ∑ q ∈ L, (-(25023/25000:ℝ)) * (1/(q:ℝ)) ≤ ∑ q ∈ L, Real.log (factor q) :=
    Finset.sum_le_sum (fun q hq => factor_log_bound_sharp q (hL q hq))
  have hsum3 : ∑ q ∈ L, (-(25023/25000:ℝ)) * (1/(q:ℝ))
      = (-(25023/25000:ℝ)) * ∑ q ∈ L, (1:ℝ)/q := by
    rw [← Finset.mul_sum]
  have hsum4 : (-(25023/25000:ℝ)) * ∑ q ∈ L, (1:ℝ)/q
      = -((25023/25000:ℝ) * ∑ q ∈ L, (1:ℝ)/q) := by ring
  have hlogP : Real.log P = ∑ q ∈ L, Real.log (factor q) := by
    rw [hPdef]
    exact Real.log_prod hnz
  have h3 : -Real.log P ≤ (25023/25000:ℝ) * ∑ q ∈ L, (1:ℝ)/q := by
    linarith [hsum2, hsum3, hsum4, hlogP]
  have h4 : -Real.log ((Pun:ℝ)/(Pud:ℝ)) ≤ -Real.log P :=
    neg_le_neg (Real.log_le_log hPpos hPLE)
  have hc : (0:ℝ) < (25023:ℝ)/25000 := by norm_num
  rw [ge_iff_le, div_le_iff₀ hc, mul_comm]
  linarith [h3, h4]


-- ============ Decimal certification: R_log > 0.051607 in the kernel ============

/-- -log(Pu) > (51607/10^6)*(25023/25000) = 0.0516544784...:
-log(Pu) = log(Pud/Pun) = log(1+uPu); Lemma B gives log(1+uPu) >= S4(uPu);
S4(uPu) > threshold by ONE norm_num on the 164-digit literals (exact margin
4.223e-07 - the quartic is the lowest viable even partial sum). -/
theorem neg_log_Pu_gt :
    -Real.log ((Pun:ℝ)/(Pud:ℝ)) > (51607/10^6 : ℝ) * (25023/25000) := by
  have hPu : (0:ℝ) < (Pun:ℝ)/(Pud:ℝ) := by
    simp only [Pun, Pud]
    norm_num
  have hPud : (0:ℝ) < (Pud:ℝ) := by
    simp only [Pud]
    norm_num
  have hPun : (0:ℝ) < (Pun:ℝ) := by
    simp only [Pun]
    norm_num
  have hinv : -Real.log ((Pun:ℝ)/(Pud:ℝ)) = Real.log ((Pud:ℝ)/(Pun:ℝ)) := by
    rw [Real.log_div (ne_of_gt hPun) (ne_of_gt hPud),
      Real.log_div (ne_of_gt hPud) (ne_of_gt hPun)]
    ring
  have hsplit : (Pud:ℝ)/(Pun:ℝ) = 1 + uPu := by
    simp only [uPu]
    field_simp
    ring
  have hu : (0:ℝ) ≤ uPu := by
    simp only [uPu]
    apply div_nonneg
    · simp only [Pun, Pud]
      norm_num
    · simp only [Pun]
      norm_num
  have hB := log_one_add_ge uPu hu
  have hnum : uPu - uPu^2/2 + uPu^3/3 - uPu^4/4 > (51607/10^6 : ℝ) * (25023/25000) := by
    simp only [uPu, Pun, Pud]
    norm_num
  rw [hinv, hsplit]
  linarith [hB, hnum]

/-- R_log > 0.051607: -log(Pu)/c > 51607/10^6 (c = 25023/25000). -/
theorem R_log_gt : -Real.log ((Pun:ℝ)/(Pud:ℝ)) / (25023/25000:ℝ) > 51607/10^6 := by
  have hc : (0:ℝ) < (25023:ℝ)/25000 := by norm_num
  rw [gt_iff_lt, lt_div_iff₀ hc]
  linarith [neg_log_Pu_gt]

/-- **CENSUS BRIDGE**: any L as in F3-sharp has sum_L 1/q > 51607/10^6 = 0.051607.
With the t305 exact-Fraction census (valid L-primes p > 541, p % 13 != 1):
the 33 smallest valid primes sum to 0.0505204 < 0.051607 (insufficient), the
34 smallest to 0.0518141 >= 0.0516545... (clears the true threshold
-log(Pu)/c = 0.0516075020...). Hence L cannot avoid the 34th valid prime -
one prime slot tighter than the algebraic route (t304: 33 slots). -/
theorem sum_lower_gt_decimal (L : Finset ℕ) (hL : ∀ q ∈ L, 547 ≤ q)
    (P : ℝ) (hPdef : P = ∏ q ∈ L, factor q) (hPpos : 0 < P)
    (hPLE : P ≤ (Pun:ℝ)/(Pud:ℝ)) :
    ∑ q ∈ L, (1:ℝ)/q > 51607/10^6 := by
  have h1 := sum_lower_Rlog L hL P hPdef hPpos hPLE
  have h2 := R_log_gt
  linarith

-- axiom profile (evidence): expect [propext, Classical.choice, Quot.sound]
#print axioms neg_log_one_sub_le
#print axioms log_one_add_ge
#print axioms factor_ne_zero
#print axioms factor_log_bound_sharp
#print axioms sum_lower_sharp
#print axioms sum_lower_clean_sharp
#print axioms sum_lower_Rlog
#print axioms neg_log_Pu_gt
#print axioms R_log_gt
#print axioms sum_lower_gt_decimal

-- ============ t307/t308 census + glue section (verbatim) ============

abbrev ValidPrime (p : ℕ) : Prop := Nat.Prime p ∧ 541 < p ∧ p % 13 ≠ 1

instance : DecidablePred ValidPrime := inferInstance

/-- The (k+1)-th valid L-prime, 0-indexed; 0 for k >= 34 (never used there). -/
def nthV (k : ℕ) : ℕ := [557, 563, 569, 571, 577, 587, 593, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773].getD k 0

/-- The bottom-34 valid L-primes as a Finset (557 ... 773). -/
def validBottom34 : Finset ℕ := (Finset.range 34).image nthV

/-- The valid L-primes below 773 (the bottom-33), as a List for membership decides. -/
def validList33 : List ℕ := [557, 563, 569, 571, 577, 587, 593, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769]

/-- Prefix mass chain: structural recursion, kernel-friendly. -/
def chain : ℕ → ℚ
  | 0 => 0
  | k + 1 => chain k + (1 : ℚ) / (nthV k : ℚ)

theorem chain_succ (k : ℕ) : chain (k + 1) = chain k + (1 : ℚ) / (nthV k : ℚ) := rfl

-- Bounded decide facts (getD evaluation only - no primality inside):
theorem nthV_le_773 : ∀ k ∈ Finset.range 34, nthV k ≤ 773 := by decide

theorem nthV_injOn_bdd : ∀ a ∈ Finset.range 34, ∀ b ∈ Finset.range 34, nthV a = nthV b → a = b := by decide

theorem nthV_pos_bdd : ∀ i ∈ Finset.range 34, 0 < nthV i := by decide

-- Primality facts: interval_cases + norm_num (the prime plugin). `decide` on
-- Nat.Prime hits maxRecDepth per the banked lesson; minFac decide gets stuck.
theorem nthV_valid : ∀ i ∈ Finset.range 34, ValidPrime (nthV i) := by
  intro i hi
  have hil : i < 34 := Finset.mem_range.mp hi
  interval_cases i
  all_goals simp [nthV]
  all_goals exact ⟨by norm_num, by norm_num, by norm_num⟩

-- Completeness of the table: every valid prime below 773 is in validList33.
-- omega discharges q <= 541 (from 541 < q) AND the q % 13 = 1 exclusions
-- (547, 599) via its literal-mod handling; norm_num refutes the composites.
theorem validList33_complete (q : ℕ) (hq : ValidPrime q) (h : q ∈ Finset.range 773) :
    q ∈ validList33 := by
  have hq773 : q < 773 := Finset.mem_range.mp h
  interval_cases q
  all_goals first
    | decide
    | (exfalso; omega)
    | (exfalso; exact absurd hq.1 (by norm_num))

-- Rank counting at full scale: the list-membership hypothesis keeps the decide
-- free of primality evaluation (short-circuit + shallow getD reduction).
set_option maxRecDepth 200000 in
theorem rank_membership_bdd :
    ∀ q ∈ Finset.range 773, q ∈ validList33 → ∀ k ∈ Finset.range 34, q < nthV k →
      q ∈ (Finset.range k).image nthV := by decide

theorem rank_membership (q k : ℕ) (hq : ValidPrime q) (hk : k < 34) (hlt : q < nthV k) :
    q ∈ (Finset.range k).image nthV := by
  have hle : nthV k ≤ 773 := nthV_le_773 k (Finset.mem_range.mpr hk)
  have hq773 : q ∈ Finset.range 773 := Finset.mem_range.mpr (by omega)
  exact rank_membership_bdd q hq773 (validList33_complete q hq hq773) k (Finset.mem_range.mpr hk) hlt

-- AUDIT + BOUNDS: the t305/t306 decimal numbers, kernel-certified by norm_num
-- (0.05052044902488441 / 0.051814110085686475).
theorem chain33_exact : chain 33 = (46695532492170885947776025892973326015981465871793935293549538514455870635376886409323561913 : ℚ) / (924289736007106418205510654188064743316812219768540867012992905885137760471625607592692872637 : ℚ) := by simp [chain, nthV]; norm_num

theorem chain34_exact : chain 34 = (37019936352455201255836378669456445753670485338665252848926786177559525761617958801999806231386 : ℚ) / (714475965933493261272859735687374046583895845881082090201043516249211488844566594669151590548401 : ℚ) := by simp [chain, nthV]; norm_num

theorem chain33_lt_bound : chain 33 < (51607 : ℚ) / 1000000 := by simp [chain, nthV]; norm_num

theorem chain34_gt_bound : (51607 : ℚ) / 1000000 < chain 34 := by simp [chain, nthV]; norm_num

theorem chain_mono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 33) : chain a ≤ chain b := by
  have key : ∀ d : ℕ, ∀ hd : d ≤ 33 - a, chain a ≤ chain (a + d) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      have hd' : d ≤ 33 - a := by omega
      have h1 : a + (d + 1) = (a + d) + 1 := by omega
      rw [h1, chain_succ]
      have hpos : 0 ≤ (1 : ℚ) / (nthV (a + d) : ℚ) := by
        have hlt : a + d < 34 := by omega
        have hnth : 0 < nthV (a + d) := nthV_pos_bdd (a + d) (Finset.mem_range.mpr hlt)
        exact le_of_lt (one_div_pos.mpr (by exact_mod_cast hnth))
      exact le_trans (ih hd') (le_add_of_nonneg_right hpos)
  obtain ⟨d, hd⟩ := Nat.le.dest hab
  have hdle : d ≤ 33 - a := by omega
  have hres := key d hdle
  rw [hd] at hres
  exact hres

-- The core greedy bound: any set of valid primes with card <= 33 has mass <= chain 33.
theorem sum_le_chain_33 (L : Finset ℕ) (hL : ∀ q ∈ L, ValidPrime q) (hcard : L.card ≤ 33) :
    ∑ q ∈ L, (1 : ℚ) / (q : ℚ) ≤ chain 33 := by
  have key : ∀ k : ℕ, k ≤ 33 → ∀ s : Finset ℕ, s.card = k → (∀ q ∈ s, ValidPrime q) →
      ∑ q ∈ s, (1 : ℚ) / (q : ℚ) ≤ chain k := by
    intro k
    induction k with
    | zero =>
      intro _ s hs _
      have : s = ∅ := Finset.card_eq_zero.mp hs
      subst this
      simp [chain]
    | succ k ih =>
      intro hk33 s hs hsL
      have hpos : 0 < s.card := by omega
      have hne : s.Nonempty := Finset.card_pos.mp hpos
      have hMmem : s.max' hne ∈ s := Finset.max'_mem _ hne
      have hsCard : (s.erase (s.max' hne)).card = k := by
        rw [Finset.card_erase_of_mem hMmem, hs]
        omega
      have hsum : ∑ q ∈ s, (1 : ℚ) / (q : ℚ)
          = (1 : ℚ) / (s.max' hne : ℚ) + ∑ q ∈ s.erase (s.max' hne), (1 : ℚ) / (q : ℚ) := by
        conv_lhs => rw [← Finset.insert_erase hMmem]
        rw [Finset.sum_insert (Finset.notMem_erase _ s)]
      have hIH : ∑ q ∈ s.erase (s.max' hne), (1 : ℚ) / (q : ℚ) ≤ chain k :=
        ih (by omega) _ hsCard (fun q hq => hsL q (Finset.mem_of_mem_erase hq))
      have hnthv : ValidPrime (nthV k) := nthV_valid k (Finset.mem_range.mpr (by omega))
      have hnthk : nthV k ≤ s.max' hne := by
        by_contra hcon
        push Not at hcon
        have hsub : s ⊆ (Finset.range k).image nthV := by
          intro q hq
          exact rank_membership q k (hsL q hq) (by omega) (by
            have := Finset.le_max' s q hq
            omega)
        have hcl : s.card ≤ ((Finset.range k).image nthV).card := Finset.card_le_card hsub
        have him : ((Finset.range k).image nthV).card ≤ k :=
          le_trans Finset.card_image_le (by rw [Finset.card_range])
        omega
      have hdiv : (1 : ℚ) / (s.max' hne : ℚ) ≤ (1 : ℚ) / (nthV k : ℚ) := by
        apply one_div_le_one_div_of_le
        · exact_mod_cast (by have := hnthv.2.1; omega : 0 < nthV k)
        · exact_mod_cast hnthk
      calc ∑ q ∈ s, (1 : ℚ) / (q : ℚ)
          = (1 : ℚ) / (s.max' hne : ℚ) + ∑ q ∈ s.erase (s.max' hne), (1 : ℚ) / (q : ℚ) := hsum
        _ ≤ (1 : ℚ) / (nthV k : ℚ) + chain k := add_le_add hdiv hIH
        _ = chain (k + 1) := by rw [add_comm]; exact (chain_succ k).symm
  exact le_trans (key L.card hcard L rfl hL) (chain_mono L.card 33 hcard (by norm_num))

/-- PUNCHLINE: mass > 51607/10^6 forces at least 34 valid L-primes. -/
theorem census_card_ge_34 (L : Finset ℕ) (hL : ∀ q ∈ L, ValidPrime q)
    (hS : (51607 : ℚ) / 1000000 < ∑ q ∈ L, (1 : ℚ) / (q : ℚ)) : 34 ≤ L.card := by
  by_contra hcon
  push Not at hcon
  have h1 : ∑ q ∈ L, (1 : ℚ) / (q : ℚ) ≤ chain 33 := sum_le_chain_33 L hL (by omega)
  have h2 : chain 33 < (51607 : ℚ) / 1000000 := chain33_lt_bound
  linarith

theorem bottom34_card : validBottom34.card = 34 := by
  show ((Finset.range 34).image nthV).card = 34
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range 34
  · intro x hx y hy hxy
    exact nthV_injOn_bdd x (Finset.mem_range.mpr (Finset.mem_range.mp hx))
      y (Finset.mem_range.mpr (Finset.mem_range.mp hy)) hxy

/-- Bounded-universe form: inside the bottom-34, excess mass forces equality. -/
theorem eq_bottom34_of_mass (L : Finset ℕ) (hsub : L ⊆ validBottom34)
    (hS : (51607 : ℚ) / 1000000 < ∑ q ∈ L, (1 : ℚ) / (q : ℚ)) : L = validBottom34 := by
  have hL : ∀ q ∈ L, ValidPrime q := by
    intro q hq
    rcases Finset.mem_image.mp (hsub hq) with ⟨i, hi, rfl⟩
    exact nthV_valid i hi
  have hcard : 34 ≤ L.card := census_card_ge_34 L hL hS
  have hle : L.card ≤ validBottom34.card := Finset.card_le_card hsub
  have h34 : validBottom34.card = 34 := bottom34_card
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

-- axiom profile (evidence): expect [propext, Classical.choice, Quot.sound]
#print axioms chain_succ
#print axioms nthV_le_773
#print axioms nthV_injOn_bdd
#print axioms nthV_pos_bdd
#print axioms nthV_valid
#print axioms validList33_complete
#print axioms rank_membership_bdd
#print axioms rank_membership
#print axioms chain33_exact
#print axioms chain34_exact
#print axioms chain33_lt_bound
#print axioms chain34_gt_bound
#print axioms chain_mono
#print axioms sum_le_chain_33
#print axioms census_card_ge_34
#print axioms bottom34_card
#print axioms eq_bottom34_of_mass

-- ============================================================
-- T308 GLUE SECTION: the R-to-Q cast step.
-- Closes the ONE documented non-kernel link (t307 NOTES item 2):
-- t306 `sum_lower_gt_decimal` certifies the real-side mass
--   sum_L 1/q > 51607/10^6  (L = large-prime Finset, R arithmetic);
-- census_card_ge_34 above consumes the rational-side
--   (51607:Q)/1000000 < sum_L 1/q.
-- `R_to_Q` is the transfer; `census_step` is the 1-line combination.
-- Pin: Mathlib v4.33.1 (C:/fc/formal-conjectures, lake env lean).
-- ============================================================

/-- Cast lemma: the rational reciprocal sum casts to the real one.
(No `Rat.cast_sum` exists at pin v4.33.1 - only Nat/Int/NNRat versions -
so this is Finset induction: sum_insert + cast_add/cast_div/cast_one/
cast_natCast. LESSON (probe r1): a single `rw [Finset.sum_insert ha]`
instantiates f ONCE (M := Q) and never touches the M := R occurrence;
`simp only [...]` traverses both sides.) -/
theorem cast_sum_one_div (L : Finset ℕ) :
    ((∑ q ∈ L, (1:ℚ)/(q:ℚ) : ℚ) : ℝ) = ∑ q ∈ L, (1:ℝ)/(q:ℝ) := by
  induction L using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Rat.cast_add, ih, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast]

/-- Literal cast: the real `51607/10^6` IS the cast of the rational
literal - plain `norm_num` (evaluates the power AND normalizes Rat.cast
of literals; `push_cast; norm_num` also passed probe r1, trimmed). -/
theorem lit_cast_t308 : ((51607/1000000 : ℚ) : ℝ) = (51607/10^6 : ℝ) := by
  norm_num

/-- **GLUE (t306 R -> t307 Q)**: the real-side mass inequality transfers
to the rational side. This is the 3-line step t307's NOTES queued.
Route: `cast_lt` (binder K, NOT alpha) backwards, then the sum-cast
lemma, then the literal cast. `exact_mod_cast` is DEAD here (t306
lesson re-confirmed at probe r1: mod_cast leaves "(51607:R)/up(10^6)"
vs "(51607:Q)/1000000" - it does not normalize the power). -/
theorem R_to_Q (L : Finset ℕ)
    (h : (51607/10^6 : ℝ) < ∑ q ∈ L, (1:ℝ)/(q:ℝ)) :
    (51607:ℚ)/1000000 < ∑ q ∈ L, (1:ℚ)/(q:ℚ) := by
  rw [← Rat.cast_lt (K := ℝ), cast_sum_one_div, lit_cast_t308]
  exact h

/-- **COMBINED (solution-side closure)**: ValidPrime membership + the
t306 R-side bridge (stated in its native `>` form - GT.gt feeds LT.lt by
defeq, probe P5) => at least 34 large primes. Any lane holding
`sum_lower_gt_decimal L hL P hPdef hPpos hPLE : sum_L 1/q > 51607/10^6`
closes with `census_step L hVP hR`. -/
theorem census_step (L : Finset ℕ) (hVP : ∀ q ∈ L, ValidPrime q)
    (hR : ∑ q ∈ L, (1:ℝ)/q > 51607/10^6) : 34 ≤ L.card :=
  census_card_ge_34 L hVP (R_to_Q L hR)

-- t308 axiom profile (evidence): expect [propext, Classical.choice, Quot.sound]
#print axioms cast_sum_one_div
#print axioms R_to_Q
#print axioms census_step

-- ============================================================================
-- t309 WIRING SECTION (new): the desk tie-in for this leaf. H1's hypotheses
-- feed the kit above as follows:
--   * h13 (13 in n.primeFactors) + hmut (mutual q % r != 1) give
--     q % 13 != 1 for every q in primeFactors  -> ValidPrime's mod clause;
--   * the >= 1024 filter bound gives 547 <= q (hence 541 < q) by omega;
--   * primality comes from Nat.prime_of_mem_primeFactors;
--   * t306's product hypothesis (P = prod factor, 0 < P <= Pun/Pud) yields
--     the mass bound sum 1/q > 51607/10^6 via sum_lower_gt_decimal;
--   * census_step then closes 34 <= (largeP n).card.
-- HONEST NOTE 1: this leaf ALSO hypothesizes 244 <= card(filter >= 1024),
-- which subsumes the 34 bound (big_subsumes below). The kit's force lands
-- on sibling nodes where the large-prime count is NOT a hypothesis.
-- HONEST NOTE 2: the remaining H1 steps - instantiating the product bound
-- for the actual large-prime set, and the final contradiction
-- n + 1 != 3 * n.totient from hdiv/h2pow/hmod/hmut - are the
-- literature-side work, outside this file.
-- ============================================================================

def largeP (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun q => 1024 ≤ q)

/-- The wiring core: H1's h13 + hmut + the filter bound make every large
prime a ValidPrime (t307's sieve predicate, verbatim). -/
theorem valid_of_mem_largeP (n : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (q : ℕ) (hq : q ∈ largeP n) : ValidPrime q := by
  obtain ⟨hqF, -⟩ := Finset.mem_filter.mp hq
  have hqB : 1024 ≤ q := (Finset.mem_filter.mp hq).2
  exact ⟨Nat.prime_of_mem_primeFactors hqF, by omega, hmut 13 h13 q hqF⟩

/-- Mass-bound route: any lane holding the t306 R-side mass bound for
largeP closes the census in one call. -/
theorem census_of_leaf_mass (n : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (hMass : ∑ q ∈ largeP n, (1:ℝ)/q > 51607/10^6) :
    34 ≤ (largeP n).card :=
  census_step (largeP n) (fun q hq => valid_of_mem_largeP n h13 hmut q hq) hMass

/-- Product-bound route: t306's product hypothesis (P = prod (q-1)/q over
largeP, positive, <= Pun/Pud) feeds sum_lower_gt_decimal, so the product
bound is the ONLY literature-side hypothesis left for the census stage. -/
theorem census_of_leaf_prod (n : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (P : ℝ) (hPdef : P = ∏ q ∈ largeP n, factor q) (hPpos : 0 < P)
    (hPLE : P ≤ (Pun:ℝ)/(Pud:ℝ)) :
    34 ≤ (largeP n).card :=
  census_step (largeP n) (fun q hq => valid_of_mem_largeP n h13 hmut q hq)
    (sum_lower_gt_decimal (largeP n) (fun q hq => by
      have h : 1024 ≤ q := (Finset.mem_filter.mp hq).2
      omega) P hPdef hPpos hPLE)

/-- The subsumption note: this leaf's own hbig hypothesis (244 <= card)
already implies the census bound. -/
theorem big_subsumes (k : ℕ) (h : 244 ≤ k) : 34 ≤ k := by omega

-- t309 axiom profile (evidence): expect subsets of [propext, Classical.choice, Quot.sound]
#print axioms valid_of_mem_largeP
#print axioms census_of_leaf_mass
#print axioms census_of_leaf_prod
#print axioms big_subsumes
