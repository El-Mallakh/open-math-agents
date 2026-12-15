import Mathlib

/- t276: the parametric analytic bridge for the X=1.8e6 kernel certificate.
   log(1+w) <= sum_{k=1..n} (-1)^(k+1) w^k/k   (n odd, w >= 0),
   via 1/(1+t) <= sum_{k=0}^{n-1} (-t)^k (geom partial sum, n odd) + monotone integration.
   Per-prime instantiation downstream: w = 1/(q-1), n = n(q) (emitted odd, <= 17),
   then the exact rational comparison V^(n(q))_q <= U_q emitted as Nat data. -/
open Real Set Finset intervalIntegral MeasureTheory
open scoped Interval

theorem log_one_add_le_altSum (w : ℝ) (hw : 0 ≤ w) (n : ℕ) (hn : Odd n) :
    Real.log (1 + w) ≤ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * w ^ (k + 1) / (k + 1) := by
  -- (1) log(1+w) = ∫ x in 0..w, (1+x)⁻¹
  have hlog : Real.log (1 + w) = ∫ x in (0:ℝ)..w, (1 + x)⁻¹ := by
    have h1 : (∫ x in (0:ℝ)..w, (x + 1)⁻¹) = ∫ x in (0:ℝ)..w, ((1:ℝ) + x)⁻¹ := by
      congr 1; ext x; congr 1; ring
    have h2 : (∫ x in (0:ℝ)..w, (x + 1)⁻¹) = ∫ x in (0:ℝ)+1..w+1, (x:ℝ)⁻¹ :=
      integral_comp_add_right (f := fun x : ℝ => x⁻¹) 1
    have h3 : (0:ℝ) ∉ uIcc (1:ℝ) (w+1) := by
      rw [Set.uIcc_of_le (by linarith)]
      intro h
      have h1' : (1:ℝ) ≤ 0 := (Set.mem_Icc.mp h).1
      linarith
    have h4 : ∫ x in (1:ℝ)..w+1, (x:ℝ)⁻¹ = Real.log ((w+1)/1) := integral_inv h3
    calc Real.log (1 + w) = Real.log ((w+1)/1) := by rw [show (1+w:ℝ) = (w+1)/1 by ring]
      _ = ∫ x in (1:ℝ)..w+1, (x:ℝ)⁻¹ := h4.symm
      _ = ∫ x in (0:ℝ)+1..w+1, (x:ℝ)⁻¹ := by rw [show (0:ℝ)+1 = 1 by norm_num]
      _ = ∫ x in (0:ℝ)..w, (x+1)⁻¹ := h2.symm
      _ = ∫ x in (0:ℝ)..w, (1+x)⁻¹ := h1
  -- (2) pointwise: (1+t)⁻¹ <= ∑ k ∈ range n, (-t)^k  for t ∈ Icc 0 w
  have hpt : ∀ t ∈ Icc (0:ℝ) w, (1 + t)⁻¹ ≤ ∑ k ∈ Finset.range n, (-t) ^ k := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : (0:ℝ) < t + 1 := by linarith
    have hgeo : (∑ k ∈ Finset.range n, (-t) ^ k) * (t + 1) = t ^ n + 1 := by
      have hg := geom_sum_mul (-t) n
      rw [Odd.neg_pow hn t] at hg
      linear_combination -hg
    calc (1 + t)⁻¹ = 1 / (t + 1) := by ring
      _ ≤ (t ^ n + 1) / (t + 1) := by
          have h1le : (1:ℝ) ≤ t ^ n + 1 := by
            have := pow_nonneg ht0 n
            linarith
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right h1le (inv_nonneg.mpr (by linarith))
      _ = ∑ k ∈ Finset.range n, (-t) ^ k := by
          rw [div_eq_iff ht1.ne']
          exact hgeo.symm
  -- (3) integrability of the analytic side
  have hc1 : ContinuousOn (fun x : ℝ => (1:ℝ) + x) (uIcc (0:ℝ) w) :=
    (continuous_const.add continuous_id).continuousOn
  have hint1 : IntervalIntegrable (fun x : ℝ => (1 + x)⁻¹) volume 0 w :=
    (hc1.inv₀ (fun x hx => by
      have hx2 : x ∈ Icc (0:ℝ) w := by rwa [Set.uIcc_of_le hw] at hx
      linarith [hx2.1])).intervalIntegrable
  -- (4) the chain
  have hsum : (fun x : ℝ => ∑ k ∈ Finset.range n, (-x)^k)
      = (fun x : ℝ => ∑ k ∈ Finset.range n, (-1:ℝ)^k * x^k) := by
    ext x
    congr 1; ext k
    have : (-x:ℝ) = (-1:ℝ) * x := by ring
    rw [this, mul_pow]
  have hcont2 : Continuous (fun x : ℝ => ∑ k ∈ Finset.range n, (-x) ^ k) :=
    continuous_finsetSum (Finset.range n) (fun k _ => continuous_id.neg.pow k)
  calc Real.log (1 + w)
      = ∫ x in (0:ℝ)..w, (1 + x)⁻¹ := hlog
    _ ≤ ∫ x in (0:ℝ)..w, ∑ k ∈ Finset.range n, (-x) ^ k :=
        integral_mono_on hw hint1 (hcont2.intervalIntegrable 0 w) hpt
    _ = ∫ x in (0:ℝ)..w, ∑ k ∈ Finset.range n, (-1:ℝ)^k * x^k := by rw [hsum]
    _ = ∑ k ∈ Finset.range n, ∫ x in (0:ℝ)..w, (-1:ℝ)^k * x^k :=
        intervalIntegral.integral_finsetSum
          (fun k _ => ((continuous_const.mul (continuous_pow k) :
            Continuous (fun x : ℝ => (-1:ℝ)^k * x^k)).intervalIntegrable 0 w))
    _ = ∑ k ∈ Finset.range n, (-1:ℝ)^k * (w^(k+1) - (0:ℝ)^(k+1)) / (k+1) := by
        congr 1; ext k; rw [intervalIntegral.integral_const_mul, integral_pow]; ring
    _ = ∑ k ∈ Finset.range n, (-1:ℝ)^k * w^(k+1) / (k+1) := by
        congr 1; ext k; rw [zero_pow (Nat.succ_ne_zero k)]; ring

-- t276 GENERATED (gen_bridge_slice_t276.py, mode smoke): 3 prime instances.

example : Real.log ((7:ℝ)/(6:ℝ)) ≤ (154150679827260:ℝ)/1000000000000000 := by
  have hq : (7:ℝ)/(6:ℝ) = 1 + (1:ℝ)/(6:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(6:ℝ)) (by positivity) 17 (by decide)
  have hV : (∑ k ∈ Finset.range 17, (-1:ℝ)^k * ((1:ℝ)/(6:ℝ))^(k+1) / (k+1)) = (355213683067277149:ℝ)/(2304327710168580096:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (355213683067277149:ℝ)/(2304327710168580096:ℝ) ≤ (154150679827260:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((7:ℝ)/(6:ℝ))
      = Real.log (1 + (1:ℝ)/(6:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 17, (-1:ℝ)^k * ((1:ℝ)/(6:ℝ))^(k+1) / (k+1) := hL
    _ = (355213683067277149:ℝ)/(2304327710168580096:ℝ) := hV
    _ ≤ (154150679827260:ℝ)/1000000000000000 := hle

example : Real.log ((13:ℝ)/(12:ℝ)) ≤ (80042707673538:ℝ)/1000000000000000 := by
  have hq : (13:ℝ)/(12:ℝ) = 1 + (1:ℝ)/(12:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(12:ℝ)) (by positivity) 13 (by decide)
  have hV : (∑ k ∈ Finset.range 13, (-1:ℝ)^k * ((1:ℝ)/(12:ℝ))^(k+1) / (k+1)) = (3571912452947051:ℝ)/(44625082743521280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3571912452947051:ℝ)/(44625082743521280:ℝ) ≤ (80042707673538:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((13:ℝ)/(12:ℝ))
      = Real.log (1 + (1:ℝ)/(12:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 13, (-1:ℝ)^k * ((1:ℝ)/(12:ℝ))^(k+1) / (k+1) := hL
    _ = (3571912452947051:ℝ)/(44625082743521280:ℝ) := hV
    _ ≤ (80042707673538:ℝ)/1000000000000000 := hle

example : Real.log ((17:ℝ)/(16:ℝ)) ≤ (60624621816436:ℝ)/1000000000000000 := by
  have hq : (17:ℝ)/(16:ℝ) = 1 + (1:ℝ)/(16:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(16:ℝ)) (by positivity) 11 (by decide)
  have hV : (∑ k ∈ Finset.range 11, (-1:ℝ)^k * ((1:ℝ)/(16:ℝ))^(k+1) / (k+1)) = (3695490503629459:ℝ)/(60956924643901440:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3695490503629459:ℝ)/(60956924643901440:ℝ) ≤ (60624621816436:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((17:ℝ)/(16:ℝ))
      = Real.log (1 + (1:ℝ)/(16:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 11, (-1:ℝ)^k * ((1:ℝ)/(16:ℝ))^(k+1) / (k+1) := hL
    _ = (3695490503629459:ℝ)/(60956924643901440:ℝ) := hV
    _ ≤ (60624621816436:ℝ)/1000000000000000 := hle

