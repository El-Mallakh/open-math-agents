import Mathlib

/-!
# H2-core sharpened F3 (t306) - analytic corr, kernel-checked

Standalone companion to `H2core_window_t304.lean` (same pin: Mathlib v4.33.1,
C:/fc/formal-conjectures, `lake env lean`; standalone: NO dependency on OMA
statement modules or on the t304 file - the Pun/Pud literals are RE-DECLARED here,
extracted programmatically from the t304 source by unsloth-tmp/gen_t306_lean.py).

Leaf: `oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
(core equation family: n+1 = 3*phi(n), squarefree n, S(n) = n.primeFactors,
L1: q % r != 1 for all q, r in S(n), 13 in S(n), n % 96 = 95, not-3|n, not-5|n,
98 <= |S|, 244 <= |{q in S : 1024 <= q}|; window split A := S cap [7,541],
L := S cap (541,inf); every q in L satisfies q >= 547).

WHAT CHANGES vs t304's F3: t304 certified sum_L 1/q >= (1-Pu)*(546/547) =
0.0502515... via the ALGEBRAIC log bound -log(1-1/q) <= 1/(q-1) <= (547/546)/q
(Real.log_le_sub_one_of_pos). t305 pre-checked (exact Fraction arithmetic) and
t306 KERNEL-CHECKS the sharpened ANALYTIC route with c = 25023/25000:

  * Lemma A `neg_log_one_sub_le`: -log(1-x) <= x + x^2/(2*(1-x)) for x in (0,1)
    (psi(t) = t + t*t/(2*(1-t)) + log(1-t) is monotone: psi(0)=0,
    psi'(t) = t^2/(2*(1-t)^2) >= 0; monotoneOn_of_deriv_nonneg). At x = 1/q:
    -log(1-1/q) <= (1/q)*(1 + 1/(2*(q-1))) <= (1/q)*(1093/1092) for q >= 547,
    and 1093/1092 <= 25023/25000 (norm_num; margin 29/6825000). Hence
    `factor_log_bound_sharp`: log(factor q) >= -(25023/25000)*(1/q) for q >= 547 -
    the tightest kernel-certified constant here is 1093/1092 = 1.0009157509...,
    vs t304's 547/546 = 1.0018315... and the true sup h(547) = 1.0009151924...
  * `sum_lower_sharp`: sum_L 1/q >= (1-Pu)*(25000/25023) = 0.0502972666...
    (+0.0000458 over t304's 0.0502515; still rounds to the human form
    `sum_lower_clean_sharp`: sum_L 1/q >= 1/20, certified by norm_num on the
    164-digit literals).
  * `sum_lower_Rlog`: sum_L 1/q >= -log(Pu)/(25023/25000) = 0.0516075020...
    - the ANALYTIC recovered bound (t303's "0.051608" was 6-dp rounding of this).
  * Lemma B `log_one_add_ge`: S4(u) := u - u^2/2 + u^3/3 - u^4/4 <= log(1+u)
    for u >= 0 (g = log(1+t) - S4(t): g(0)=0, g'(t) = t^4/(1+t) >= 0, monotone).
    At u = (Pud-Pun)/Pun this certifies `neg_log_Pu_gt`:
    -log(Pu) > (51607/10^6)*(25023/25000) = 0.0516544784... by ONE norm_num call
    on the 164-digit literals (exact rational margin 4.223e-07; S4 is the lowest
    viable even partial sum - S2 misses by 4.7e-5). Hence `R_log_gt`:
    -log(Pu)/c > 51607/10^6 and the census bridge `sum_lower_gt_decimal`:
    sum_L 1/q > 51607/10^6 = 0.051607.
  * CENSUS (Python side, t305 exact Fractions): valid L-primes (p > 541,
    p % 13 != 1; 547 and 599 excluded) - the 34 smallest give sum 0.0518141
    >= 0.0516545... (threshold cleared, reproducing t303's 0.05181 claim
    EXACTLY), while the 33 smallest give 0.0505204 < 0.0516075 (insufficient
    for the analytic bound; sufficient for t304's 0.0502515 algebraic one).
    So under the sharpened kernel bound, L must carry reciprocal mass from
    AT LEAST the 34 smallest valid primes - the D >= 3 wall tightens by one
    prime slot vs the algebraic route.

Data provenance: Pun/Pud = t304's F2 literals (164/164 digits, Pu =
(1/3 + 1/(3*10^6))/P0 = 0.9496564599265577...); gen script asserts-clean:
|literals| = 164, N = 51607*25023/(10^6*25000) = 1291361961/25000000000,
1093/1092 <= 25023/25000, S4(u) > N with exact margin > 1e-7,
(1-Pu)*25000/25023 > 1/20. Probe evidence: unsloth-tmp/probe_t306.lean
compiled RC=0 zero warnings at the pin (compile_t306_probe_r4.log, 0 bytes).

THEOREMS (10): neg_log_one_sub_le (Lemma A), log_one_add_ge (Lemma B),
factor_ne_zero, factor_log_bound_sharp, sum_lower_sharp, sum_lower_clean_sharp,
sum_lower_Rlog, neg_log_Pu_gt, R_log_gt, sum_lower_gt_decimal.
-/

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
