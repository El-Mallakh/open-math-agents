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

-- t276 GENERATED (gen_bridge_slice_t276.py, mode slice1000): 1000 prime instances.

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

example : Real.log ((19:ℝ)/(18:ℝ)) ≤ (54067221270277:ℝ)/1000000000000000 := by
  have hq : (19:ℝ)/(18:ℝ) = 1 + (1:ℝ)/(18:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(18:ℝ)) (by positivity) 11 (by decide)
  have hV : (∑ k ∈ Finset.range 11, (-1:ℝ)^k * ((1:ℝ)/(18:ℝ))^(k+1) / (k+1)) = (267560704830085:ℝ)/(4948667576100864:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (267560704830085:ℝ)/(4948667576100864:ℝ) ≤ (54067221270277:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((19:ℝ)/(18:ℝ))
      = Real.log (1 + (1:ℝ)/(18:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 11, (-1:ℝ)^k * ((1:ℝ)/(18:ℝ))^(k+1) / (k+1) := hL
    _ = (267560704830085:ℝ)/(4948667576100864:ℝ) := hV
    _ ≤ (54067221270277:ℝ)/1000000000000000 := hle

example : Real.log ((23:ℝ)/(22:ℝ)) ≤ (44451762570835:ℝ)/1000000000000000 := by
  have hq : (23:ℝ)/(22:ℝ) = 1 + (1:ℝ)/(22:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(22:ℝ)) (by positivity) 11 (by decide)
  have hV : (∑ k ∈ Finset.range 11, (-1:ℝ)^k * ((1:ℝ)/(22:ℝ))^(k+1) / (k+1)) = (89999835156447949:ℝ)/(2024662914390251520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (89999835156447949:ℝ)/(2024662914390251520:ℝ) ≤ (44451762570835:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((23:ℝ)/(22:ℝ))
      = Real.log (1 + (1:ℝ)/(22:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 11, (-1:ℝ)^k * ((1:ℝ)/(22:ℝ))^(k+1) / (k+1) := hL
    _ = (89999835156447949:ℝ)/(2024662914390251520:ℝ) := hV
    _ ≤ (44451762570835:ℝ)/1000000000000000 := hle

example : Real.log ((29:ℝ)/(28:ℝ)) ≤ (35091319811272:ℝ)/1000000000000000 := by
  have hq : (29:ℝ)/(28:ℝ) = 1 + (1:ℝ)/(28:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(28:ℝ)) (by positivity) 9 (by decide)
  have hV : (∑ k ∈ Finset.range 9, (-1:ℝ)^k * ((1:ℝ)/(28:ℝ))^(k+1) / (k+1)) = (33409078287343:ℝ)/(952061035806720:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (33409078287343:ℝ)/(952061035806720:ℝ) ≤ (35091319811272:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((29:ℝ)/(28:ℝ))
      = Real.log (1 + (1:ℝ)/(28:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 9, (-1:ℝ)^k * ((1:ℝ)/(28:ℝ))^(k+1) / (k+1) := hL
    _ = (33409078287343:ℝ)/(952061035806720:ℝ) := hV
    _ ≤ (35091319811272:ℝ)/1000000000000000 := hle

example : Real.log ((37:ℝ)/(36:ℝ)) ≤ (27398974188116:ℝ)/1000000000000000 := by
  have hq : (37:ℝ)/(36:ℝ) = 1 + (1:ℝ)/(36:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(36:ℝ)) (by positivity) 9 (by decide)
  have hV : (∑ k ∈ Finset.range 9, (-1:ℝ)^k * ((1:ℝ)/(36:ℝ))^(k+1) / (k+1)) = (1753062337721491:ℝ)/(63982772701102080:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1753062337721491:ℝ)/(63982772701102080:ℝ) ≤ (27398974188116:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((37:ℝ)/(36:ℝ))
      = Real.log (1 + (1:ℝ)/(36:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 9, (-1:ℝ)^k * ((1:ℝ)/(36:ℝ))^(k+1) / (k+1) := hL
    _ = (1753062337721491:ℝ)/(63982772701102080:ℝ) := hV
    _ ≤ (27398974188116:ℝ)/1000000000000000 := hle

example : Real.log ((43:ℝ)/(42:ℝ)) ≤ (23530497410196:ℝ)/1000000000000000 := by
  have hq : (43:ℝ)/(42:ℝ) = 1 + (1:ℝ)/(42:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(42:ℝ)) (by positivity) 9 (by decide)
  have hV : (∑ k ∈ Finset.range 9, (-1:ℝ)^k * ((1:ℝ)/(42:ℝ))^(k+1) / (k+1)) = (1722452390004611:ℝ)/(73200849092904960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1722452390004611:ℝ)/(73200849092904960:ℝ) ≤ (23530497410196:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((43:ℝ)/(42:ℝ))
      = Real.log (1 + (1:ℝ)/(42:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 9, (-1:ℝ)^k * ((1:ℝ)/(42:ℝ))^(k+1) / (k+1) := hL
    _ = (1722452390004611:ℝ)/(73200849092904960:ℝ) := hV
    _ ≤ (23530497410196:ℝ)/1000000000000000 := hle

example : Real.log ((47:ℝ)/(46:ℝ)) ≤ (21506205220965:ℝ)/1000000000000000 := by
  have hq : (47:ℝ)/(46:ℝ) = 1 + (1:ℝ)/(46:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(46:ℝ)) (by positivity) 9 (by decide)
  have hV : (∑ k ∈ Finset.range 9, (-1:ℝ)^k * ((1:ℝ)/(46:ℝ))^(k+1) / (k+1)) = (24989341722804287:ℝ)/(1161959604963010560:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (24989341722804287:ℝ)/(1161959604963010560:ℝ) ≤ (21506205220965:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((47:ℝ)/(46:ℝ))
      = Real.log (1 + (1:ℝ)/(46:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 9, (-1:ℝ)^k * ((1:ℝ)/(46:ℝ))^(k+1) / (k+1) := hL
    _ = (24989341722804287:ℝ)/(1161959604963010560:ℝ) := hV
    _ ≤ (21506205220965:ℝ)/1000000000000000 := hle

example : Real.log ((53:ℝ)/(52:ℝ)) ≤ (19048194970696:ℝ)/1000000000000000 := by
  have hq : (53:ℝ)/(52:ℝ) = 1 + (1:ℝ)/(52:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(52:ℝ)) (by positivity) 9 (by decide)
  have hV : (∑ k ∈ Finset.range 9, (-1:ℝ)^k * ((1:ℝ)/(52:ℝ))^(k+1) / (k+1)) = (33359879241154471:ℝ)/(1751340706690498560:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (33359879241154471:ℝ)/(1751340706690498560:ℝ) ≤ (19048194970696:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((53:ℝ)/(52:ℝ))
      = Real.log (1 + (1:ℝ)/(52:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 9, (-1:ℝ)^k * ((1:ℝ)/(52:ℝ))^(k+1) / (k+1) := hL
    _ = (33359879241154471:ℝ)/(1751340706690498560:ℝ) := hV
    _ ≤ (19048194970696:ℝ)/1000000000000000 := hle

example : Real.log ((59:ℝ)/(58:ℝ)) ≤ (17094433359302:ℝ)/1000000000000000 := by
  have hq : (59:ℝ)/(58:ℝ) = 1 + (1:ℝ)/(58:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(58:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(58:ℝ))^(k+1) / (k+1)) = (1981572506057:ℝ)/(115919168796480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1981572506057:ℝ)/(115919168796480:ℝ) ≤ (17094433359302:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((59:ℝ)/(58:ℝ))
      = Real.log (1 + (1:ℝ)/(58:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(58:ℝ))^(k+1) / (k+1) := hL
    _ = (1981572506057:ℝ)/(115919168796480:ℝ) := hV
    _ ≤ (17094433359302:ℝ)/1000000000000000 := hle

example : Real.log ((67:ℝ)/(66:ℝ)) ≤ (15037877364542:ℝ)/1000000000000000 := by
  have hq : (67:ℝ)/(66:ℝ) = 1 + (1:ℝ)/(66:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(66:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(66:ℝ))^(k+1) / (k+1)) = (1435595658461:ℝ)/(95465312268480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1435595658461:ℝ)/(95465312268480:ℝ) ≤ (15037877364542:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((67:ℝ)/(66:ℝ))
      = Real.log (1 + (1:ℝ)/(66:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(66:ℝ))^(k+1) / (k+1) := hL
    _ = (1435595658461:ℝ)/(95465312268480:ℝ) := hV
    _ ≤ (15037877364542:ℝ)/1000000000000000 := hle

example : Real.log ((73:ℝ)/(72:ℝ)) ≤ (13793322132337:ℝ)/1000000000000000 := by
  have hq : (73:ℝ)/(72:ℝ) = 1 + (1:ℝ)/(72:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(72:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(72:ℝ))^(k+1) / (k+1)) = (4842441672353:ℝ)/(351071455150080:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4842441672353:ℝ)/(351071455150080:ℝ) ≤ (13793322132337:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((73:ℝ)/(72:ℝ))
      = Real.log (1 + (1:ℝ)/(72:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(72:ℝ))^(k+1) / (k+1) := hL
    _ = (4842441672353:ℝ)/(351071455150080:ℝ) := hV
    _ ≤ (13793322132337:ℝ)/1000000000000000 := hle

example : Real.log ((79:ℝ)/(78:ℝ)) ≤ (12739025777431:ℝ)/1000000000000000 := by
  have hq : (79:ℝ)/(78:ℝ) = 1 + (1:ℝ)/(78:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(78:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(78:ℝ))^(k+1) / (k+1)) = (54388112537:ℝ)/(4269409096680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (54388112537:ℝ)/(4269409096680:ℝ) ≤ (12739025777431:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((79:ℝ)/(78:ℝ))
      = Real.log (1 + (1:ℝ)/(78:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(78:ℝ))^(k+1) / (k+1) := hL
    _ = (54388112537:ℝ)/(4269409096680:ℝ) := hV
    _ ≤ (12739025777431:ℝ)/1000000000000000 := hle

example : Real.log ((83:ℝ)/(82:ℝ)) ≤ (12121360532346:ℝ)/1000000000000000 := by
  have hq : (83:ℝ)/(82:ℝ) = 1 + (1:ℝ)/(82:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(82:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(82:ℝ))^(k+1) / (k+1)) = (15863815087187:ℝ)/(1308748720480320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (15863815087187:ℝ)/(1308748720480320:ℝ) ≤ (12121360532346:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((83:ℝ)/(82:ℝ))
      = Real.log (1 + (1:ℝ)/(82:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(82:ℝ))^(k+1) / (k+1) := hL
    _ = (15863815087187:ℝ)/(1308748720480320:ℝ) := hV
    _ ≤ (12121360532346:ℝ)/1000000000000000 := hle

example : Real.log ((89:ℝ)/(88:ℝ)) ≤ (11299555253935:ℝ)/1000000000000000 := by
  have hq : (89:ℝ)/(88:ℝ) = 1 + (1:ℝ)/(88:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(88:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(88:ℝ))^(k+1) / (k+1)) = (48487451062219:ℝ)/(4291093761884160:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (48487451062219:ℝ)/(4291093761884160:ℝ) ≤ (11299555253935:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((89:ℝ)/(88:ℝ))
      = Real.log (1 + (1:ℝ)/(88:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(88:ℝ))^(k+1) / (k+1) := hL
    _ = (48487451062219:ℝ)/(4291093761884160:ℝ) := hV
    _ ≤ (11299555253935:ℝ)/1000000000000000 := hle

example : Real.log ((97:ℝ)/(96:ℝ)) ≤ (10362787035548:ℝ)/1000000000000000 := by
  have hq : (97:ℝ)/(96:ℝ) = 1 + (1:ℝ)/(96:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(96:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(96:ℝ))^(k+1) / (k+1)) = (9084938548039:ℝ)/(876688724459520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (9084938548039:ℝ)/(876688724459520:ℝ) ≤ (10362787035548:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((97:ℝ)/(96:ℝ))
      = Real.log (1 + (1:ℝ)/(96:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(96:ℝ))^(k+1) / (k+1) := hL
    _ = (9084938548039:ℝ)/(876688724459520:ℝ) := hV
    _ ≤ (10362787035548:ℝ)/1000000000000000 := hle

example : Real.log ((103:ℝ)/(102:ℝ)) ≤ (9756174945366:ℝ)/1000000000000000 := by
  have hq : (103:ℝ)/(102:ℝ) = 1 + (1:ℝ)/(102:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(102:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(102:ℝ))^(k+1) / (k+1)) = (9805931039467:ℝ)/(1005099959193120:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (9805931039467:ℝ)/(1005099959193120:ℝ) ≤ (9756174945366:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((103:ℝ)/(102:ℝ))
      = Real.log (1 + (1:ℝ)/(102:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(102:ℝ))^(k+1) / (k+1) := hL
    _ = (9805931039467:ℝ)/(1005099959193120:ℝ) := hV
    _ ≤ (9756174945366:ℝ)/1000000000000000 := hle

example : Real.log ((107:ℝ)/(106:ℝ)) ≤ (9389740349841:ℝ)/1000000000000000 := by
  have hq : (107:ℝ)/(106:ℝ) = 1 + (1:ℝ)/(106:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(106:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(106:ℝ))^(k+1) / (k+1)) = (74123162998973:ℝ)/(7894058859704640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (74123162998973:ℝ)/(7894058859704640:ℝ) ≤ (9389740349841:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((107:ℝ)/(106:ℝ))
      = Real.log (1 + (1:ℝ)/(106:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(106:ℝ))^(k+1) / (k+1) := hL
    _ = (74123162998973:ℝ)/(7894058859704640:ℝ) := hV
    _ ≤ (9389740349841:ℝ)/1000000000000000 := hle

example : Real.log ((109:ℝ)/(108:ℝ)) ≤ (9216655104926:ℝ)/1000000000000000 := by
  have hq : (109:ℝ)/(108:ℝ) = 1 + (1:ℝ)/(108:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(108:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(108:ℝ))^(k+1) / (k+1)) = (55285045185263:ℝ)/(5998384940728320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (55285045185263:ℝ)/(5998384940728320:ℝ) ≤ (9216655104926:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((109:ℝ)/(108:ℝ))
      = Real.log (1 + (1:ℝ)/(108:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(108:ℝ))^(k+1) / (k+1) := hL
    _ = (55285045185263:ℝ)/(5998384940728320:ℝ) := hV
    _ ≤ (9216655104926:ℝ)/1000000000000000 := hle

example : Real.log ((113:ℝ)/(112:ℝ)) ≤ (8888947417248:ℝ)/1000000000000000 := by
  have hq : (113:ℝ)/(112:ℝ) = 1 + (1:ℝ)/(112:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(112:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(112:ℝ))^(k+1) / (k+1)) = (206331623260519:ℝ)/(23212154777763840:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (206331623260519:ℝ)/(23212154777763840:ℝ) ≤ (8888947417248:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((113:ℝ)/(112:ℝ))
      = Real.log (1 + (1:ℝ)/(112:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(112:ℝ))^(k+1) / (k+1) := hL
    _ = (206331623260519:ℝ)/(23212154777763840:ℝ) := hV
    _ ≤ (8888947417248:ℝ)/1000000000000000 := hle

example : Real.log ((127:ℝ)/(126:ℝ)) ≤ (7905179507115:ℝ)/1000000000000000 := by
  have hq : (127:ℝ)/(126:ℝ) = 1 + (1:ℝ)/(126:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(126:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(126:ℝ))^(k+1) / (k+1)) = (17437475455489:ℝ)/(2205829157933520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (17437475455489:ℝ)/(2205829157933520:ℝ) ≤ (7905179507115:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((127:ℝ)/(126:ℝ))
      = Real.log (1 + (1:ℝ)/(126:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(126:ℝ))^(k+1) / (k+1) := hL
    _ = (17437475455489:ℝ)/(2205829157933520:ℝ) := hV
    _ ≤ (7905179507115:ℝ)/1000000000000000 := hle

example : Real.log ((137:ℝ)/(136:ℝ)) ≤ (7326040092074:ℝ)/1000000000000000 := by
  have hq : (137:ℝ)/(136:ℝ) = 1 + (1:ℝ)/(136:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(136:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(136:ℝ))^(k+1) / (k+1)) = (661958782764931:ℝ)/(90356969719726080:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (661958782764931:ℝ)/(90356969719726080:ℝ) ≤ (7326040092074:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((137:ℝ)/(136:ℝ))
      = Real.log (1 + (1:ℝ)/(136:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(136:ℝ))^(k+1) / (k+1) := hL
    _ = (661958782764931:ℝ)/(90356969719726080:ℝ) := hV
    _ ≤ (7326040092074:ℝ)/1000000000000000 := hle

example : Real.log ((139:ℝ)/(138:ℝ)) ≤ (7220247973489:ℝ)/1000000000000000 := by
  have hq : (139:ℝ)/(138:ℝ) = 1 + (1:ℝ)/(138:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(138:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(138:ℝ))^(k+1) / (k+1)) = (120432518039399:ℝ)/(16679831285799360:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (120432518039399:ℝ)/(16679831285799360:ℝ) ≤ (7220247973489:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((139:ℝ)/(138:ℝ))
      = Real.log (1 + (1:ℝ)/(138:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(138:ℝ))^(k+1) / (k+1) := hL
    _ = (120432518039399:ℝ)/(16679831285799360:ℝ) := hV
    _ ≤ (7220247973489:ℝ)/1000000000000000 := hle

example : Real.log ((149:ℝ)/(148:ℝ)) ≤ (6734032181346:ℝ)/1000000000000000 := by
  have hq : (149:ℝ)/(148:ℝ) = 1 + (1:ℝ)/(148:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(148:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(148:ℝ))^(k+1) / (k+1)) = (1099756390697329:ℝ)/(163313206869442560:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1099756390697329:ℝ)/(163313206869442560:ℝ) ≤ (6734032181346:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((149:ℝ)/(148:ℝ))
      = Real.log (1 + (1:ℝ)/(148:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(148:ℝ))^(k+1) / (k+1) := hL
    _ = (1099756390697329:ℝ)/(163313206869442560:ℝ) := hV
    _ ≤ (6734032181346:ℝ)/1000000000000000 := hle

example : Real.log ((157:ℝ)/(156:ℝ)) ≤ (6389798098773:ℝ)/1000000000000000 := by
  have hq : (157:ℝ)/(156:ℝ) = 1 + (1:ℝ)/(156:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(156:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(156:ℝ))^(k+1) / (k+1)) = (502837164358807:ℝ)/(78693748470005760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (502837164358807:ℝ)/(78693748470005760:ℝ) ≤ (6389798098773:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((157:ℝ)/(156:ℝ))
      = Real.log (1 + (1:ℝ)/(156:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(156:ℝ))^(k+1) / (k+1) := hL
    _ = (502837164358807:ℝ)/(78693748470005760:ℝ) := hV
    _ ≤ (6389798098773:ℝ)/1000000000000000 := hle

example : Real.log ((163:ℝ)/(162:ℝ)) ≤ (6153865574380:ℝ)/1000000000000000 := by
  have hq : (163:ℝ)/(162:ℝ) = 1 + (1:ℝ)/(162:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(162:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(162:ℝ))^(k+1) / (k+1)) = (315348780411349:ℝ)/(51244015099112640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (315348780411349:ℝ)/(51244015099112640:ℝ) ≤ (6153865574380:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((163:ℝ)/(162:ℝ))
      = Real.log (1 + (1:ℝ)/(162:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(162:ℝ))^(k+1) / (k+1) := hL
    _ = (315348780411349:ℝ)/(51244015099112640:ℝ) := hV
    _ ≤ (6153865574380:ℝ)/1000000000000000 := hle

example : Real.log ((167:ℝ)/(166:ℝ)) ≤ (6006024060213:ℝ)/1000000000000000 := by
  have hq : (167:ℝ)/(166:ℝ) = 1 + (1:ℝ)/(166:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(166:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(166:ℝ))^(k+1) / (k+1)) = (547612044479929:ℝ)/(91177131325146720:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (547612044479929:ℝ)/(91177131325146720:ℝ) ≤ (6006024060213:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((167:ℝ)/(166:ℝ))
      = Real.log (1 + (1:ℝ)/(166:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(166:ℝ))^(k+1) / (k+1) := hL
    _ = (547612044479929:ℝ)/(91177131325146720:ℝ) := hV
    _ ≤ (6006024060213:ℝ)/1000000000000000 := hle

example : Real.log ((173:ℝ)/(172:ℝ)) ≤ (5797117684327:ℝ)/1000000000000000 := by
  have hq : (173:ℝ)/(172:ℝ) = 1 + (1:ℝ)/(172:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(172:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(172:ℝ))^(k+1) / (k+1)) = (2710819145721709:ℝ)/(467614993059594240:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2710819145721709:ℝ)/(467614993059594240:ℝ) ≤ (5797117684327:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((173:ℝ)/(172:ℝ))
      = Real.log (1 + (1:ℝ)/(172:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(172:ℝ))^(k+1) / (k+1) := hL
    _ = (2710819145721709:ℝ)/(467614993059594240:ℝ) := hV
    _ ≤ (5797117684327:ℝ)/1000000000000000 := hle

example : Real.log ((179:ℝ)/(178:ℝ)) ≤ (5602255548671:ℝ)/1000000000000000 := by
  have hq : (179:ℝ)/(178:ℝ) = 1 + (1:ℝ)/(178:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(178:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(178:ℝ))^(k+1) / (k+1)) = (1665184021828667:ℝ)/(297234570497954880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1665184021828667:ℝ)/(297234570497954880:ℝ) ≤ (5602255548671:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((179:ℝ)/(178:ℝ))
      = Real.log (1 + (1:ℝ)/(178:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(178:ℝ))^(k+1) / (k+1) := hL
    _ = (1665184021828667:ℝ)/(297234570497954880:ℝ) := hV
    _ ≤ (5602255548671:ℝ)/1000000000000000 := hle

example : Real.log ((193:ℝ)/(192:ℝ)) ≤ (5194816877106:ℝ)/1000000000000000 := by
  have hq : (193:ℝ)/(192:ℝ) = 1 + (1:ℝ)/(192:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(192:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(192:ℝ))^(k+1) / (k+1)) = (1748827154607013:ℝ)/(336648470192455680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1748827154607013:ℝ)/(336648470192455680:ℝ) ≤ (5194816877106:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((193:ℝ)/(192:ℝ))
      = Real.log (1 + (1:ℝ)/(192:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(192:ℝ))^(k+1) / (k+1) := hL
    _ = (1748827154607013:ℝ)/(336648470192455680:ℝ) := hV
    _ ≤ (5194816877106:ℝ)/1000000000000000 := hle

example : Real.log ((197:ℝ)/(196:ℝ)) ≤ (5089069507473:ℝ)/1000000000000000 := by
  have hq : (197:ℝ)/(196:ℝ) = 1 + (1:ℝ)/(196:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(196:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(196:ℝ))^(k+1) / (k+1)) = (5937726385789801:ℝ)/(1166760716683591680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5937726385789801:ℝ)/(1166760716683591680:ℝ) ≤ (5089069507473:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((197:ℝ)/(196:ℝ))
      = Real.log (1 + (1:ℝ)/(196:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(196:ℝ))^(k+1) / (k+1) := hL
    _ = (5937726385789801:ℝ)/(1166760716683591680:ℝ) := hV
    _ ≤ (5089069507473:ℝ)/1000000000000000 := hle

example : Real.log ((199:ℝ)/(198:ℝ)) ≤ (5037794029959:ℝ)/1000000000000000 := by
  have hq : (199:ℝ)/(198:ℝ) = 1 + (1:ℝ)/(198:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(198:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(198:ℝ))^(k+1) / (k+1)) = (525901963464167:ℝ)/(104391318965582880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (525901963464167:ℝ)/(104391318965582880:ℝ) ≤ (5037794029959:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((199:ℝ)/(198:ℝ))
      = Real.log (1 + (1:ℝ)/(198:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(198:ℝ))^(k+1) / (k+1) := hL
    _ = (525901963464167:ℝ)/(104391318965582880:ℝ) := hV
    _ ≤ (5037794029959:ℝ)/1000000000000000 := hle

example : Real.log ((223:ℝ)/(222:ℝ)) ≤ (4494389587841:ℝ)/1000000000000000 := by
  have hq : (223:ℝ)/(222:ℝ) = 1 + (1:ℝ)/(222:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(222:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(222:ℝ))^(k+1) / (k+1)) = (24234585047:ℝ)/(5392186096320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (24234585047:ℝ)/(5392186096320:ℝ) ≤ (4494389587841:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((223:ℝ)/(222:ℝ))
      = Real.log (1 + (1:ℝ)/(222:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(222:ℝ))^(k+1) / (k+1) := hL
    _ = (24234585047:ℝ)/(5392186096320:ℝ) := hV
    _ ≤ (4494389587841:ℝ)/1000000000000000 := hle

example : Real.log ((227:ℝ)/(226:ℝ)) ≤ (4415018209118:ℝ)/1000000000000000 := by
  have hq : (227:ℝ)/(226:ℝ) = 1 + (1:ℝ)/(226:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(226:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(226:ℝ))^(k+1) / (k+1)) = (6979926935551343:ℝ)/(1580950882861170240:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6979926935551343:ℝ)/(1580950882861170240:ℝ) ≤ (4415018209118:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((227:ℝ)/(226:ℝ))
      = Real.log (1 + (1:ℝ)/(226:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(226:ℝ))^(k+1) / (k+1) := hL
    _ = (6979926935551343:ℝ)/(1580950882861170240:ℝ) := hV
    _ ≤ (4415018209118:ℝ)/1000000000000000 := hle

example : Real.log ((229:ℝ)/(228:ℝ)) ≤ (4376374599800:ℝ)/1000000000000000 := by
  have hq : (229:ℝ)/(228:ℝ) = 1 + (1:ℝ)/(228:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(228:ℝ)) (by positivity) 7 (by decide)
  have hV : (∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(228:ℝ))^(k+1) / (k+1)) = (4905987779866003:ℝ)/(1121016418496593920:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4905987779866003:ℝ)/(1121016418496593920:ℝ) ≤ (4376374599800:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((229:ℝ)/(228:ℝ))
      = Real.log (1 + (1:ℝ)/(228:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 7, (-1:ℝ)^k * ((1:ℝ)/(228:ℝ))^(k+1) / (k+1) := hL
    _ = (4905987779866003:ℝ)/(1121016418496593920:ℝ) := hV
    _ ≤ (4376374599800:ℝ)/1000000000000000 := hle

example : Real.log ((233:ℝ)/(232:ℝ)) ≤ (4301081899392:ℝ)/1000000000000000 := by
  have hq : (233:ℝ)/(232:ℝ) = 1 + (1:ℝ)/(232:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(232:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(232:ℝ))^(k+1) / (k+1)) = (43361959133:ℝ)/(10081639956480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (43361959133:ℝ)/(10081639956480:ℝ) ≤ (4301081899392:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((233:ℝ)/(232:ℝ))
      = Real.log (1 + (1:ℝ)/(232:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(232:ℝ))^(k+1) / (k+1) := hL
    _ = (43361959133:ℝ)/(10081639956480:ℝ) := hV
    _ ≤ (4301081899392:ℝ)/1000000000000000 := hle

example : Real.log ((239:ℝ)/(238:ℝ)) ≤ (4192878260037:ℝ)/1000000000000000 := by
  have hq : (239:ℝ)/(238:ℝ) = 1 + (1:ℝ)/(238:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(238:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(238:ℝ))^(k+1) / (k+1)) = (96054627661:ℝ)/(22908995135040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (96054627661:ℝ)/(22908995135040:ℝ) ≤ (4192878260037:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((239:ℝ)/(238:ℝ))
      = Real.log (1 + (1:ℝ)/(238:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(238:ℝ))^(k+1) / (k+1) := hL
    _ = (96054627661:ℝ)/(22908995135040:ℝ) := hV
    _ ≤ (4192878260037:ℝ)/1000000000000000 := hle

example : Real.log ((257:ℝ)/(256:ℝ)) ≤ (3898640415659:ℝ)/1000000000000000 := by
  have hq : (257:ℝ)/(256:ℝ) = 1 + (1:ℝ)/(256:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(256:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(256:ℝ))^(k+1) / (k+1)) = (64299007043:ℝ)/(16492674416640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (64299007043:ℝ)/(16492674416640:ℝ) ≤ (3898640415659:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((257:ℝ)/(256:ℝ))
      = Real.log (1 + (1:ℝ)/(256:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(256:ℝ))^(k+1) / (k+1) := hL
    _ = (64299007043:ℝ)/(16492674416640:ℝ) := hV
    _ ≤ (3898640415659:ℝ)/1000000000000000 := hle

example : Real.log ((263:ℝ)/(262:ℝ)) ≤ (3809528416669:ℝ)/1000000000000000 := by
  have hq : (263:ℝ)/(262:ℝ) = 1 + (1:ℝ)/(262:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(262:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(262:ℝ))^(k+1) / (k+1)) = (141090875641:ℝ)/(37036310064960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (141090875641:ℝ)/(37036310064960:ℝ) ≤ (3809528416669:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((263:ℝ)/(262:ℝ))
      = Real.log (1 + (1:ℝ)/(262:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(262:ℝ))^(k+1) / (k+1) := hL
    _ = (141090875641:ℝ)/(37036310064960:ℝ) := hV
    _ ≤ (3809528416669:ℝ)/1000000000000000 := hle

example : Real.log ((269:ℝ)/(268:ℝ)) ≤ (3724399090984:ℝ)/1000000000000000 := by
  have hq : (269:ℝ)/(268:ℝ) = 1 + (1:ℝ)/(268:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(268:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(268:ℝ))^(k+1) / (k+1)) = (38618148259:ℝ)/(10368960821760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (38618148259:ℝ)/(10368960821760:ℝ) ≤ (3724399090984:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((269:ℝ)/(268:ℝ))
      = Real.log (1 + (1:ℝ)/(268:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(268:ℝ))^(k+1) / (k+1) := hL
    _ = (38618148259:ℝ)/(10368960821760:ℝ) := hV
    _ ≤ (3724399090984:ℝ)/1000000000000000 := hle

example : Real.log ((277:ℝ)/(276:ℝ)) ≤ (3616640470190:ℝ)/1000000000000000 := by
  have hq : (277:ℝ)/(276:ℝ) = 1 + (1:ℝ)/(276:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(276:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(276:ℝ))^(k+1) / (k+1)) = (3620185007:ℝ)/(1000980063360:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3620185007:ℝ)/(1000980063360:ℝ) ≤ (3616640470190:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((277:ℝ)/(276:ℝ))
      = Real.log (1 + (1:ℝ)/(276:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(276:ℝ))^(k+1) / (k+1) := hL
    _ = (3620185007:ℝ)/(1000980063360:ℝ) := hV
    _ ≤ (3616640470190:ℝ)/1000000000000000 := hle

example : Real.log ((283:ℝ)/(282:ℝ)) ≤ (3539826705126:ℝ)/1000000000000000 := by
  have hq : (283:ℝ)/(282:ℝ) = 1 + (1:ℝ)/(282:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(282:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(282:ℝ))^(k+1) / (k+1)) = (63128801297:ℝ)/(17833867744320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (63128801297:ℝ)/(17833867744320:ℝ) ≤ (3539826705126:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((283:ℝ)/(282:ℝ))
      = Real.log (1 + (1:ℝ)/(282:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(282:ℝ))^(k+1) / (k+1) := hL
    _ = (63128801297:ℝ)/(17833867744320:ℝ) := hV
    _ ≤ (3539826705126:ℝ)/1000000000000000 := hle

example : Real.log ((293:ℝ)/(292:ℝ)) ≤ (3418806748787:ℝ)/1000000000000000 := by
  have hq : (293:ℝ)/(292:ℝ) = 1 + (1:ℝ)/(292:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(292:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(292:ℝ))^(k+1) / (k+1)) = (27215735627:ℝ)/(7960594917120:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (27215735627:ℝ)/(7960594917120:ℝ) ≤ (3418806748787:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((293:ℝ)/(292:ℝ))
      = Real.log (1 + (1:ℝ)/(292:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(292:ℝ))^(k+1) / (k+1) := hL
    _ = (27215735627:ℝ)/(7960594917120:ℝ) := hV
    _ ≤ (3418806748787:ℝ)/1000000000000000 := hle

example : Real.log ((307:ℝ)/(306:ℝ)) ≤ (3262645634818:ℝ)/1000000000000000 := by
  have hq : (307:ℝ)/(306:ℝ) = 1 + (1:ℝ)/(306:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(306:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(306:ℝ))^(k+1) / (k+1)) = (87534053237:ℝ)/(26829163517760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (87534053237:ℝ)/(26829163517760:ℝ) ≤ (3262645634818:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((307:ℝ)/(306:ℝ))
      = Real.log (1 + (1:ℝ)/(306:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(306:ℝ))^(k+1) / (k+1) := hL
    _ = (87534053237:ℝ)/(26829163517760:ℝ) := hV
    _ ≤ (3262645634818:ℝ)/1000000000000000 := hle

example : Real.log ((313:ℝ)/(312:ℝ)) ≤ (3200002730672:ℝ)/1000000000000000 := by
  have hq : (313:ℝ)/(312:ℝ) = 1 + (1:ℝ)/(312:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(312:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(312:ℝ))^(k+1) / (k+1)) = (47303505211:ℝ)/(14782332764160:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (47303505211:ℝ)/(14782332764160:ℝ) ≤ (3200002730672:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((313:ℝ)/(312:ℝ))
      = Real.log (1 + (1:ℝ)/(312:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(312:ℝ))^(k+1) / (k+1) := hL
    _ = (47303505211:ℝ)/(14782332764160:ℝ) := hV
    _ ≤ (3200002730672:ℝ)/1000000000000000 := hle

example : Real.log ((317:ℝ)/(316:ℝ)) ≤ (3159560290370:ℝ)/1000000000000000 := by
  have hq : (317:ℝ)/(316:ℝ) = 1 + (1:ℝ)/(316:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(316:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(316:ℝ))^(k+1) / (k+1)) = (74666075209:ℝ)/(23631793144320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (74666075209:ℝ)/(23631793144320:ℝ) ≤ (3159560290370:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((317:ℝ)/(316:ℝ))
      = Real.log (1 + (1:ℝ)/(316:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(316:ℝ))^(k+1) / (k+1) := hL
    _ = (74666075209:ℝ)/(23631793144320:ℝ) := hV
    _ ≤ (3159560290370:ℝ)/1000000000000000 := hle

example : Real.log ((337:ℝ)/(336:ℝ)) ≤ (2971770389159:ℝ)/1000000000000000 := by
  have hq : (337:ℝ)/(336:ℝ) = 1 + (1:ℝ)/(336:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(336:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(336:ℝ))^(k+1) / (k+1)) = (63632889181:ℝ)/(21412451450880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (63632889181:ℝ)/(21412451450880:ℝ) ≤ (2971770389159:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((337:ℝ)/(336:ℝ))
      = Real.log (1 + (1:ℝ)/(336:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(336:ℝ))^(k+1) / (k+1) := hL
    _ = (63632889181:ℝ)/(21412451450880:ℝ) := hV
    _ ≤ (2971770389159:ℝ)/1000000000000000 := hle

example : Real.log ((347:ℝ)/(346:ℝ)) ≤ (2886004889136:ℝ)/1000000000000000 := by
  have hq : (347:ℝ)/(346:ℝ) = 1 + (1:ℝ)/(346:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(346:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(346:ℝ))^(k+1) / (k+1)) = (429337488211:ℝ)/(148765336409280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (429337488211:ℝ)/(148765336409280:ℝ) ≤ (2886004889136:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((347:ℝ)/(346:ℝ))
      = Real.log (1 + (1:ℝ)/(346:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(346:ℝ))^(k+1) / (k+1) := hL
    _ = (429337488211:ℝ)/(148765336409280:ℝ) := hV
    _ ≤ (2886004889136:ℝ)/1000000000000000 := hle

example : Real.log ((349:ℝ)/(348:ℝ)) ≤ (2869442427954:ℝ)/1000000000000000 := by
  have hq : (349:ℝ)/(348:ℝ) = 1 + (1:ℝ)/(348:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(348:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(348:ℝ))^(k+1) / (k+1)) = (36612867503:ℝ)/(12759575569920:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (36612867503:ℝ)/(12759575569920:ℝ) ≤ (2869442427954:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((349:ℝ)/(348:ℝ))
      = Real.log (1 + (1:ℝ)/(348:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(348:ℝ))^(k+1) / (k+1) := hL
    _ = (36612867503:ℝ)/(12759575569920:ℝ) := hV
    _ ≤ (2869442427954:ℝ)/1000000000000000 := hle

example : Real.log ((353:ℝ)/(352:ℝ)) ≤ (2836881335201:ℝ)/1000000000000000 := by
  have hq : (353:ℝ)/(352:ℝ) = 1 + (1:ℝ)/(352:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(352:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(352:ℝ))^(k+1) / (k+1)) = (229956529883:ℝ)/(81059622420480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (229956529883:ℝ)/(81059622420480:ℝ) ≤ (2836881335201:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((353:ℝ)/(352:ℝ))
      = Real.log (1 + (1:ℝ)/(352:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(352:ℝ))^(k+1) / (k+1) := hL
    _ = (229956529883:ℝ)/(81059622420480:ℝ) := hV
    _ ≤ (2836881335201:ℝ)/1000000000000000 := hle

example : Real.log ((359:ℝ)/(358:ℝ)) ≤ (2789402087580:ℝ)/1000000000000000 := by
  have hq : (359:ℝ)/(358:ℝ) = 1 + (1:ℝ)/(358:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(358:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(358:ℝ))^(k+1) / (k+1)) = (492093365161:ℝ)/(176415357023040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (492093365161:ℝ)/(176415357023040:ℝ) ≤ (2789402087580:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((359:ℝ)/(358:ℝ))
      = Real.log (1 + (1:ℝ)/(358:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(358:ℝ))^(k+1) / (k+1) := hL
    _ = (492093365161:ℝ)/(176415357023040:ℝ) := hV
    _ ≤ (2789402087580:ℝ)/1000000000000000 := hle

example : Real.log ((367:ℝ)/(366:ℝ)) ≤ (2728514653206:ℝ)/1000000000000000 := by
  have hq : (367:ℝ)/(366:ℝ) = 1 + (1:ℝ)/(366:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(366:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(366:ℝ))^(k+1) / (k+1)) = (179197405487:ℝ)/(65675808365760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (179197405487:ℝ)/(65675808365760:ℝ) ≤ (2728514653206:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((367:ℝ)/(366:ℝ))
      = Real.log (1 + (1:ℝ)/(366:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(366:ℝ))^(k+1) / (k+1) := hL
    _ = (179197405487:ℝ)/(65675808365760:ℝ) := hV
    _ ≤ (2728514653206:ℝ)/1000000000000000 := hle

example : Real.log ((373:ℝ)/(372:ℝ)) ≤ (2684565370670:ℝ)/1000000000000000 := by
  have hq : (373:ℝ)/(372:ℝ) = 1 + (1:ℝ)/(372:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(372:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(372:ℝ))^(k+1) / (k+1)) = (373524181:ℝ)/(139137673860:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (373524181:ℝ)/(139137673860:ℝ) ≤ (2684565370670:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((373:ℝ)/(372:ℝ))
      = Real.log (1 + (1:ℝ)/(372:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(372:ℝ))^(k+1) / (k+1) := hL
    _ = (373524181:ℝ)/(139137673860:ℝ) := hV
    _ ≤ (2684565370670:ℝ)/1000000000000000 := hle

example : Real.log ((379:ℝ)/(378:ℝ)) ≤ (2642009462840:ℝ)/1000000000000000 := by
  have hq : (379:ℝ)/(378:ℝ) = 1 + (1:ℝ)/(378:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(378:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(378:ℝ))^(k+1) / (k+1)) = (203888799137:ℝ)/(77171865583680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (203888799137:ℝ)/(77171865583680:ℝ) ≤ (2642009462840:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((379:ℝ)/(378:ℝ))
      = Real.log (1 + (1:ℝ)/(378:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(378:ℝ))^(k+1) / (k+1) := hL
    _ = (203888799137:ℝ)/(77171865583680:ℝ) := hV
    _ ≤ (2642009462840:ℝ)/1000000000000000 := hle

example : Real.log ((383:ℝ)/(382:ℝ)) ≤ (2614380574072:ℝ)/1000000000000000 := by
  have hq : (383:ℝ)/(382:ℝ) = 1 + (1:ℝ)/(382:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(382:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(382:ℝ))^(k+1) / (k+1)) = (637979725141:ℝ)/(244027105872960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (637979725141:ℝ)/(244027105872960:ℝ) ≤ (2614380574072:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((383:ℝ)/(382:ℝ))
      = Real.log (1 + (1:ℝ)/(382:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(382:ℝ))^(k+1) / (k+1) := hL
    _ = (637979725141:ℝ)/(244027105872960:ℝ) := hV
    _ ≤ (2614380574072:ℝ)/1000000000000000 := hle

example : Real.log ((389:ℝ)/(388:ℝ)) ≤ (2574003995174:ℝ)/1000000000000000 := by
  have hq : (389:ℝ)/(388:ℝ) = 1 + (1:ℝ)/(388:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(388:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(388:ℝ))^(k+1) / (k+1)) = (84878776817:ℝ)/(32975386586880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (84878776817:ℝ)/(32975386586880:ℝ) ≤ (2574003995174:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((389:ℝ)/(388:ℝ))
      = Real.log (1 + (1:ℝ)/(388:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(388:ℝ))^(k+1) / (k+1) := hL
    _ = (84878776817:ℝ)/(32975386586880:ℝ) := hV
    _ ≤ (2574003995174:ℝ)/1000000000000000 := hle

example : Real.log ((397:ℝ)/(396:ℝ)) ≤ (2522069432711:ℝ)/1000000000000000 := by
  have hq : (397:ℝ)/(396:ℝ) = 1 + (1:ℝ)/(396:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(396:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(396:ℝ))^(k+1) / (k+1)) = (61400651153:ℝ)/(24345345277440:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (61400651153:ℝ)/(24345345277440:ℝ) ≤ (2522069432711:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((397:ℝ)/(396:ℝ))
      = Real.log (1 + (1:ℝ)/(396:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(396:ℝ))^(k+1) / (k+1) := hL
    _ = (61400651153:ℝ)/(24345345277440:ℝ) := hV
    _ ≤ (2522069432711:ℝ)/1000000000000000 := hle

example : Real.log ((409:ℝ)/(408:ℝ)) ≤ (2447981638642:ℝ)/1000000000000000 := by
  have hq : (409:ℝ)/(408:ℝ) = 1 + (1:ℝ)/(408:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(408:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(408:ℝ))^(k+1) / (k+1)) = (138381800131:ℝ)/(56528937123840:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (138381800131:ℝ)/(56528937123840:ℝ) ≤ (2447981638642:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((409:ℝ)/(408:ℝ))
      = Real.log (1 + (1:ℝ)/(408:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(408:ℝ))^(k+1) / (k+1) := hL
    _ = (138381800131:ℝ)/(56528937123840:ℝ) := hV
    _ ≤ (2447981638642:ℝ)/1000000000000000 := hle

example : Real.log ((419:ℝ)/(418:ℝ)) ≤ (2389487397383:ℝ)/1000000000000000 := by
  have hq : (419:ℝ)/(418:ℝ) = 1 + (1:ℝ)/(418:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(418:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(418:ℝ))^(k+1) / (k+1)) = (914760509911:ℝ)/(382827091247040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (914760509911:ℝ)/(382827091247040:ℝ) ≤ (2389487397383:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((419:ℝ)/(418:ℝ))
      = Real.log (1 + (1:ℝ)/(418:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(418:ℝ))^(k+1) / (k+1) := hL
    _ = (914760509911:ℝ)/(382827091247040:ℝ) := hV
    _ ≤ (2389487397383:ℝ)/1000000000000000 := hle

example : Real.log ((433:ℝ)/(432:ℝ)) ≤ (2312139758381:ℝ)/1000000000000000 := by
  have hq : (433:ℝ)/(432:ℝ) = 1 + (1:ℝ)/(432:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(432:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(432:ℝ))^(k+1) / (k+1)) = (173941343461:ℝ)/(75229597532160:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (173941343461:ℝ)/(75229597532160:ℝ) ≤ (2312139758381:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((433:ℝ)/(432:ℝ))
      = Real.log (1 + (1:ℝ)/(432:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(432:ℝ))^(k+1) / (k+1) := hL
    _ = (173941343461:ℝ)/(75229597532160:ℝ) := hV
    _ ≤ (2312139758381:ℝ)/1000000000000000 := hle

example : Real.log ((439:ℝ)/(438:ℝ)) ≤ (2280502698727:ℝ)/1000000000000000 := by
  have hq : (439:ℝ)/(438:ℝ) = 1 + (1:ℝ)/(438:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(438:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(438:ℝ))^(k+1) / (k+1)) = (367621703387:ℝ)/(161202047071680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (367621703387:ℝ)/(161202047071680:ℝ) ≤ (2280502698727:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((439:ℝ)/(438:ℝ))
      = Real.log (1 + (1:ℝ)/(438:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(438:ℝ))^(k+1) / (k+1) := hL
    _ = (367621703387:ℝ)/(161202047071680:ℝ) := hV
    _ ≤ (2280502698727:ℝ)/1000000000000000 := hle

example : Real.log ((443:ℝ)/(442:ℝ)) ≤ (2259887967439:ℝ)/1000000000000000 := by
  have hq : (443:ℝ)/(442:ℝ) = 1 + (1:ℝ)/(442:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(442:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(442:ℝ))^(k+1) / (k+1)) = (1143719461891:ℝ)/(506095646496960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1143719461891:ℝ)/(506095646496960:ℝ) ≤ (2259887967439:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((443:ℝ)/(442:ℝ))
      = Real.log (1 + (1:ℝ)/(442:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(442:ℝ))^(k+1) / (k+1) := hL
    _ = (1143719461891:ℝ)/(506095646496960:ℝ) := hV
    _ ≤ (2259887967439:ℝ)/1000000000000000 := hle

example : Real.log ((449:ℝ)/(448:ℝ)) ≤ (2229655327271:ℝ)/1000000000000000 := by
  have hq : (449:ℝ)/(448:ℝ) = 1 + (1:ℝ)/(448:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(448:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(448:ℝ))^(k+1) / (k+1)) = (603558070643:ℝ)/(270695682539520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (603558070643:ℝ)/(270695682539520:ℝ) ≤ (2229655327271:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((449:ℝ)/(448:ℝ))
      = Real.log (1 + (1:ℝ)/(448:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(448:ℝ))^(k+1) / (k+1) := hL
    _ = (603558070643:ℝ)/(270695682539520:ℝ) := hV
    _ ≤ (2229655327271:ℝ)/1000000000000000 := hle

example : Real.log ((457:ℝ)/(456:ℝ)) ≤ (2190581379820:ℝ)/1000000000000000 := by
  have hq : (457:ℝ)/(456:ℝ) = 1 + (1:ℝ)/(456:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(456:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(456:ℝ))^(k+1) / (k+1)) = (215950199431:ℝ)/(98581226618880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (215950199431:ℝ)/(98581226618880:ℝ) ≤ (2190581379820:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((457:ℝ)/(456:ℝ))
      = Real.log (1 + (1:ℝ)/(456:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(456:ℝ))^(k+1) / (k+1) := hL
    _ = (215950199431:ℝ)/(98581226618880:ℝ) := hV
    _ ≤ (2190581379820:ℝ)/1000000000000000 := hle

example : Real.log ((463:ℝ)/(462:ℝ)) ≤ (2162163004497:ℝ)/1000000000000000 := by
  have hq : (463:ℝ)/(462:ℝ) = 1 + (1:ℝ)/(462:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(462:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(462:ℝ))^(k+1) / (k+1)) = (455091066047:ℝ)/(210479536048320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (455091066047:ℝ)/(210479536048320:ℝ) ≤ (2162163004497:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((463:ℝ)/(462:ℝ))
      = Real.log (1 + (1:ℝ)/(462:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(462:ℝ))^(k+1) / (k+1) := hL
    _ = (455091066047:ℝ)/(210479536048320:ℝ) := hV
    _ ≤ (2162163004497:ℝ)/1000000000000000 := hle

example : Real.log ((467:ℝ)/(466:ℝ)) ≤ (2143623543253:ℝ)/1000000000000000 := by
  have hq : (467:ℝ)/(466:ℝ) = 1 + (1:ℝ)/(466:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(466:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(466:ℝ))^(k+1) / (k+1)) = (1413186097711:ℝ)/(659251062137280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1413186097711:ℝ)/(659251062137280:ℝ) ≤ (2143623543253:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((467:ℝ)/(466:ℝ))
      = Real.log (1 + (1:ℝ)/(466:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(466:ℝ))^(k+1) / (k+1) := hL
    _ = (1413186097711:ℝ)/(659251062137280:ℝ) := hV
    _ ≤ (2143623543253:ℝ)/1000000000000000 := hle

example : Real.log ((479:ℝ)/(478:ℝ)) ≤ (2089864919461:ℝ)/1000000000000000 := by
  have hq : (479:ℝ)/(478:ℝ) = 1 + (1:ℝ)/(478:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(478:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(478:ℝ))^(k+1) / (k+1)) = (1564512198661:ℝ)/(748618814591040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1564512198661:ℝ)/(748618814591040:ℝ) ≤ (2089864919461:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((479:ℝ)/(478:ℝ))
      = Real.log (1 + (1:ℝ)/(478:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(478:ℝ))^(k+1) / (k+1) := hL
    _ = (1564512198661:ℝ)/(748618814591040:ℝ) := hV
    _ ≤ (2089864919461:ℝ)/1000000000000000 := hle

example : Real.log ((487:ℝ)/(486:ℝ)) ≤ (2055499182098:ℝ)/1000000000000000 := by
  have hq : (487:ℝ)/(486:ℝ) = 1 + (1:ℝ)/(486:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(486:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(486:ℝ))^(k+1) / (k+1)) = (557312333987:ℝ)/(271132355021760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (557312333987:ℝ)/(271132355021760:ℝ) ≤ (2055499182098:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((487:ℝ)/(486:ℝ))
      = Real.log (1 + (1:ℝ)/(486:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(486:ℝ))^(k+1) / (k+1) := hL
    _ = (557312333987:ℝ)/(271132355021760:ℝ) := hV
    _ ≤ (2055499182098:ℝ)/1000000000000000 := hle

example : Real.log ((499:ℝ)/(498:ℝ)) ≤ (2006018726867:ℝ)/1000000000000000 := by
  have hq : (499:ℝ)/(498:ℝ) = 1 + (1:ℝ)/(498:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(498:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(498:ℝ))^(k+1) / (k+1)) = (614443135637:ℝ)/(306299800399680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (614443135637:ℝ)/(306299800399680:ℝ) ≤ (2006018726867:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((499:ℝ)/(498:ℝ))
      = Real.log (1 + (1:ℝ)/(498:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(498:ℝ))^(k+1) / (k+1) := hL
    _ = (614443135637:ℝ)/(306299800399680:ℝ) := hV
    _ ≤ (2006018726867:ℝ)/1000000000000000 := hle

example : Real.log ((503:ℝ)/(502:ℝ)) ≤ (1990050408012:ℝ)/1000000000000000 := by
  have hq : (503:ℝ)/(502:ℝ) = 1 + (1:ℝ)/(502:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(502:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(502:ℝ))^(k+1) / (k+1)) = (1903285406641:ℝ)/(956400601200960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1903285406641:ℝ)/(956400601200960:ℝ) ≤ (1990050408012:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((503:ℝ)/(502:ℝ))
      = Real.log (1 + (1:ℝ)/(502:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(502:ℝ))^(k+1) / (k+1) := hL
    _ = (1903285406641:ℝ)/(956400601200960:ℝ) := hV
    _ ≤ (1990050408012:ℝ)/1000000000000000 := hle

example : Real.log ((509:ℝ)/(508:ℝ)) ≤ (1966568972042:ℝ)/1000000000000000 := by
  have hq : (509:ℝ)/(508:ℝ) = 1 + (1:ℝ)/(508:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(508:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(508:ℝ))^(k+1) / (k+1)) = (498986743009:ℝ)/(253734677045760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (498986743009:ℝ)/(253734677045760:ℝ) ≤ (1966568972042:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((509:ℝ)/(508:ℝ))
      = Real.log (1 + (1:ℝ)/(508:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(508:ℝ))^(k+1) / (k+1) := hL
    _ = (498986743009:ℝ)/(253734677045760:ℝ) := hV
    _ ≤ (1966568972042:ℝ)/1000000000000000 := hle

example : Real.log ((523:ℝ)/(522:ℝ)) ≤ (1913876182286:ℝ)/1000000000000000 := by
  have hq : (523:ℝ)/(522:ℝ) = 1 + (1:ℝ)/(522:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(522:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(522:ℝ))^(k+1) / (k+1)) = (741765026297:ℝ)/(387572107936320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (741765026297:ℝ)/(387572107936320:ℝ) ≤ (1913876182286:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((523:ℝ)/(522:ℝ))
      = Real.log (1 + (1:ℝ)/(522:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(522:ℝ))^(k+1) / (k+1) := hL
    _ = (741765026297:ℝ)/(387572107936320:ℝ) := hV
    _ ≤ (1913876182286:ℝ)/1000000000000000 := hle

example : Real.log ((547:ℝ)/(546:ℝ)) ≤ (1829826677078:ℝ)/1000000000000000 := by
  have hq : (547:ℝ)/(546:ℝ) = 1 + (1:ℝ)/(546:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(546:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(546:ℝ))^(k+1) / (k+1)) = (887918630237:ℝ)/(485247396029760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (887918630237:ℝ)/(485247396029760:ℝ) ≤ (1829826677078:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((547:ℝ)/(546:ℝ))
      = Real.log (1 + (1:ℝ)/(546:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(546:ℝ))^(k+1) / (k+1) := hL
    _ = (887918630237:ℝ)/(485247396029760:ℝ) := hV
    _ ≤ (1829826677078:ℝ)/1000000000000000 := hle

example : Real.log ((557:ℝ)/(556:ℝ)) ≤ (1796945676703:ℝ)/1000000000000000 := by
  have hq : (557:ℝ)/(556:ℝ) = 1 + (1:ℝ)/(556:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(556:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(556:ℝ))^(k+1) / (k+1)) = (716094221959:ℝ)/(398506327288320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (716094221959:ℝ)/(398506327288320:ℝ) ≤ (1796945676703:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((557:ℝ)/(556:ℝ))
      = Real.log (1 + (1:ℝ)/(556:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(556:ℝ))^(k+1) / (k+1) := hL
    _ = (716094221959:ℝ)/(398506327288320:ℝ) := hV
    _ ≤ (1796945676703:ℝ)/1000000000000000 := hle

example : Real.log ((563:ℝ)/(562:ℝ)) ≤ (1777778246001:ℝ)/1000000000000000 := by
  have hq : (563:ℝ)/(562:ℝ) = 1 + (1:ℝ)/(562:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(562:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(562:ℝ))^(k+1) / (k+1)) = (2990063559391:ℝ)/(1681910309184960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2990063559391:ℝ)/(1681910309184960:ℝ) ≤ (1777778246001:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((563:ℝ)/(562:ℝ))
      = Real.log (1 + (1:ℝ)/(562:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(562:ℝ))^(k+1) / (k+1) := hL
    _ = (2990063559391:ℝ)/(1681910309184960:ℝ) := hV
    _ ≤ (1777778246001:ℝ)/1000000000000000 := hle

example : Real.log ((569:ℝ)/(568:ℝ)) ≤ (1759015405181:ℝ)/1000000000000000 := by
  have hq : (569:ℝ)/(568:ℝ) = 1 + (1:ℝ)/(568:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(568:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(568:ℝ))^(k+1) / (k+1)) = (1559920913393:ℝ)/(886814810603520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1559920913393:ℝ)/(886814810603520:ℝ) ≤ (1759015405181:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((569:ℝ)/(568:ℝ))
      = Real.log (1 + (1:ℝ)/(568:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(568:ℝ))^(k+1) / (k+1) := hL
    _ = (1559920913393:ℝ)/(886814810603520:ℝ) := hV
    _ ≤ (1759015405181:ℝ)/1000000000000000 := hle

example : Real.log ((577:ℝ)/(576:ℝ)) ≤ (1734605812210:ℝ)/1000000000000000 := by
  have hq : (577:ℝ)/(576:ℝ) = 1 + (1:ℝ)/(576:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(576:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(576:ℝ))^(k+1) / (k+1)) = (549899365681:ℝ)/(317016904826880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (549899365681:ℝ)/(317016904826880:ℝ) ≤ (1734605812210:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((577:ℝ)/(576:ℝ))
      = Real.log (1 + (1:ℝ)/(576:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(576:ℝ))^(k+1) / (k+1) := hL
    _ = (549899365681:ℝ)/(317016904826880:ℝ) := hV
    _ ≤ (1734605812210:ℝ)/1000000000000000 := hle

example : Real.log ((587:ℝ)/(586:ℝ)) ≤ (1705030251085:ℝ)/1000000000000000 := by
  have hq : (587:ℝ)/(586:ℝ) = 1 + (1:ℝ)/(586:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(586:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(586:ℝ))^(k+1) / (k+1)) = (3534609363211:ℝ)/(2073047889305280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3534609363211:ℝ)/(2073047889305280:ℝ) ≤ (1705030251085:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((587:ℝ)/(586:ℝ))
      = Real.log (1 + (1:ℝ)/(586:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(586:ℝ))^(k+1) / (k+1) := hL
    _ = (3534609363211:ℝ)/(2073047889305280:ℝ) := hV
    _ ≤ (1705030251085:ℝ)/1000000000000000 := hle

example : Real.log ((593:ℝ)/(592:ℝ)) ≤ (1687764113721:ℝ)/1000000000000000 := by
  have hq : (593:ℝ)/(592:ℝ) = 1 + (1:ℝ)/(592:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(592:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(592:ℝ))^(k+1) / (k+1)) = (1840820919383:ℝ)/(1090686135828480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1840820919383:ℝ)/(1090686135828480:ℝ) ≤ (1687764113721:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((593:ℝ)/(592:ℝ))
      = Real.log (1 + (1:ℝ)/(592:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(592:ℝ))^(k+1) / (k+1) := hL
    _ = (1840820919383:ℝ)/(1090686135828480:ℝ) := hV
    _ ≤ (1687764113721:ℝ)/1000000000000000 := hle

example : Real.log ((599:ℝ)/(598:ℝ)) ≤ (1670844164819:ℝ)/1000000000000000 := by
  have hq : (599:ℝ)/(598:ℝ) = 1 + (1:ℝ)/(598:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(598:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(598:ℝ))^(k+1) / (k+1)) = (3833214488161:ℝ)/(2294178337439040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3833214488161:ℝ)/(2294178337439040:ℝ) ≤ (1670844164819:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((599:ℝ)/(598:ℝ))
      = Real.log (1 + (1:ℝ)/(598:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(598:ℝ))^(k+1) / (k+1) := hL
    _ = (3833214488161:ℝ)/(2294178337439040:ℝ) := hV
    _ ≤ (1670844164819:ℝ)/1000000000000000 := hle

example : Real.log ((607:ℝ)/(606:ℝ)) ≤ (1648804990185:ℝ)/1000000000000000 := by
  have hq : (607:ℝ)/(606:ℝ) = 1 + (1:ℝ)/(606:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(606:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(606:ℝ))^(k+1) / (k+1)) = (1347511294487:ℝ)/(817265414957760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1347511294487:ℝ)/(817265414957760:ℝ) ≤ (1648804990185:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((607:ℝ)/(606:ℝ))
      = Real.log (1 + (1:ℝ)/(606:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(606:ℝ))^(k+1) / (k+1) := hL
    _ = (1347511294487:ℝ)/(817265414957760:ℝ) := hV
    _ ≤ (1648804990185:ℝ)/1000000000000000 := hle

example : Real.log ((613:ℝ)/(612:ℝ)) ≤ (1632653423887:ℝ)/1000000000000000 := by
  have hq : (613:ℝ)/(612:ℝ) = 1 + (1:ℝ)/(612:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(612:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(612:ℝ))^(k+1) / (k+1)) = (175210902709:ℝ)/(107316654071040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (175210902709:ℝ)/(107316654071040:ℝ) ≤ (1632653423887:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((613:ℝ)/(612:ℝ))
      = Real.log (1 + (1:ℝ)/(612:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(612:ℝ))^(k+1) / (k+1) := hL
    _ = (175210902709:ℝ)/(107316654071040:ℝ) := hV
    _ ≤ (1632653423887:ℝ)/1000000000000000 := hle

example : Real.log ((617:ℝ)/(616:ℝ)) ≤ (1622060371870:ℝ)/1000000000000000 := by
  have hq : (617:ℝ)/(616:ℝ) = 1 + (1:ℝ)/(616:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(616:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(616:ℝ))^(k+1) / (k+1)) = (2158051647293:ℝ)/(1330438548848640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2158051647293:ℝ)/(1330438548848640:ℝ) ≤ (1622060371870:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((617:ℝ)/(616:ℝ))
      = Real.log (1 + (1:ℝ)/(616:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(616:ℝ))^(k+1) / (k+1) := hL
    _ = (2158051647293:ℝ)/(1330438548848640:ℝ) := hV
    _ ≤ (1622060371870:ℝ)/1000000000000000 := hle

example : Real.log ((619:ℝ)/(618:ℝ)) ≤ (1616815226907:ℝ)/1000000000000000 := by
  have hq : (619:ℝ)/(618:ℝ) = 1 + (1:ℝ)/(618:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(618:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(618:ℝ))^(k+1) / (k+1)) = (1457480544137:ℝ)/(901451520175680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1457480544137:ℝ)/(901451520175680:ℝ) ≤ (1616815226907:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((619:ℝ)/(618:ℝ))
      = Real.log (1 + (1:ℝ)/(618:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(618:ℝ))^(k+1) / (k+1) := hL
    _ = (1457480544137:ℝ)/(901451520175680:ℝ) := hV
    _ ≤ (1616815226907:ℝ)/1000000000000000 := hle

example : Real.log ((643:ℝ)/(642:ℝ)) ≤ (1556420547660:ℝ)/1000000000000000 := by
  have hq : (643:ℝ)/(642:ℝ) = 1 + (1:ℝ)/(642:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(642:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(642:ℝ))^(k+1) / (k+1)) = (1697469954797:ℝ)/(1090624225792320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1697469954797:ℝ)/(1090624225792320:ℝ) ≤ (1556420547660:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((643:ℝ)/(642:ℝ))
      = Real.log (1 + (1:ℝ)/(642:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(642:ℝ))^(k+1) / (k+1) := hL
    _ = (1697469954797:ℝ)/(1090624225792320:ℝ) := hV
    _ ≤ (1556420547660:ℝ)/1000000000000000 := hle

example : Real.log ((647:ℝ)/(646:ℝ)) ≤ (1546790718300:ℝ)/1000000000000000 := by
  have hq : (647:ℝ)/(646:ℝ) = 1 + (1:ℝ)/(646:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(646:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(646:ℝ))^(k+1) / (k+1)) = (5220539691961:ℝ)/(3375078237929280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5220539691961:ℝ)/(3375078237929280:ℝ) ≤ (1546790718300:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((647:ℝ)/(646:ℝ))
      = Real.log (1 + (1:ℝ)/(646:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(646:ℝ))^(k+1) / (k+1) := hL
    _ = (5220539691961:ℝ)/(3375078237929280:ℝ) := hV
    _ ≤ (1546790718300:ℝ)/1000000000000000 := hle

example : Real.log ((653:ℝ)/(652:ℝ)) ≤ (1532567349780:ℝ)/1000000000000000 := by
  have hq : (653:ℝ)/(652:ℝ) = 1 + (1:ℝ)/(652:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(652:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(652:ℝ))^(k+1) / (k+1)) = (1354312263379:ℝ)/(883688578890240:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1354312263379:ℝ)/(883688578890240:ℝ) ≤ (1532567349780:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((653:ℝ)/(652:ℝ))
      = Real.log (1 + (1:ℝ)/(652:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(652:ℝ))^(k+1) / (k+1) := hL
    _ = (1354312263379:ℝ)/(883688578890240:ℝ) := hV
    _ ≤ (1532567349780:ℝ)/1000000000000000 := hle

example : Real.log ((659:ℝ)/(658:ℝ)) ≤ (1518603177192:ℝ)/1000000000000000 := by
  have hq : (659:ℝ)/(658:ℝ) = 1 + (1:ℝ)/(658:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(658:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(658:ℝ))^(k+1) / (k+1)) = (5619465728911:ℝ)/(3700417471343040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5619465728911:ℝ)/(3700417471343040:ℝ) ≤ (1518603177192:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((659:ℝ)/(658:ℝ))
      = Real.log (1 + (1:ℝ)/(658:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(658:ℝ))^(k+1) / (k+1) := hL
    _ = (5619465728911:ℝ)/(3700417471343040:ℝ) := hV
    _ ≤ (1518603177192:ℝ)/1000000000000000 := hle

example : Real.log ((673:ℝ)/(672:ℝ)) ≤ (1486989121580:ℝ)/1000000000000000 := by
  have hq : (673:ℝ)/(672:ℝ) = 1 + (1:ℝ)/(672:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(672:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(672:ℝ))^(k+1) / (k+1)) = (1018882635961:ℝ)/(685198446428160:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1018882635961:ℝ)/(685198446428160:ℝ) ≤ (1486989121580:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((673:ℝ)/(672:ℝ))
      = Real.log (1 + (1:ℝ)/(672:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(672:ℝ))^(k+1) / (k+1) := hL
    _ = (1018882635961:ℝ)/(685198446428160:ℝ) := hV
    _ ≤ (1486989121580:ℝ)/1000000000000000 := hle

example : Real.log ((677:ℝ)/(676:ℝ)) ≤ (1478196869312:ℝ)/1000000000000000 := by
  have hq : (677:ℝ)/(676:ℝ) = 1 + (1:ℝ)/(676:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(676:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(676:ℝ))^(k+1) / (k+1)) = (782522845667:ℝ)/(529376608700160:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (782522845667:ℝ)/(529376608700160:ℝ) ≤ (1478196869312:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((677:ℝ)/(676:ℝ))
      = Real.log (1 + (1:ℝ)/(676:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(676:ℝ))^(k+1) / (k+1) := hL
    _ = (782522845667:ℝ)/(529376608700160:ℝ) := hV
    _ ≤ (1478196869312:ℝ)/1000000000000000 := hle

example : Real.log ((683:ℝ)/(682:ℝ)) ≤ (1465201727329:ℝ)/1000000000000000 := by
  have hq : (683:ℝ)/(682:ℝ) = 1 + (1:ℝ)/(682:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(682:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(682:ℝ))^(k+1) / (k+1)) = (6485456488891:ℝ)/(4426323261792960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6485456488891:ℝ)/(4426323261792960:ℝ) ≤ (1465201727329:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((683:ℝ)/(682:ℝ))
      = Real.log (1 + (1:ℝ)/(682:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(682:ℝ))^(k+1) / (k+1) := hL
    _ = (6485456488891:ℝ)/(4426323261792960:ℝ) := hV
    _ ≤ (1465201727329:ℝ)/1000000000000000 := hle

example : Real.log ((709:ℝ)/(708:ℝ)) ≤ (1411432838409:ℝ)/1000000000000000 := by
  have hq : (709:ℝ)/(708:ℝ) = 1 + (1:ℝ)/(708:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(708:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(708:ℝ))^(k+1) / (k+1)) = (313860396439:ℝ)/(222370053960960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (313860396439:ℝ)/(222370053960960:ℝ) ≤ (1411432838409:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((709:ℝ)/(708:ℝ))
      = Real.log (1 + (1:ℝ)/(708:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(708:ℝ))^(k+1) / (k+1) := hL
    _ = (313860396439:ℝ)/(222370053960960:ℝ) := hV
    _ ≤ (1411432838409:ℝ)/1000000000000000 := hle

example : Real.log ((719:ℝ)/(718:ℝ)) ≤ (1391788672824:ℝ)/1000000000000000 := by
  have hq : (719:ℝ)/(718:ℝ) = 1 + (1:ℝ)/(718:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(718:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(718:ℝ))^(k+1) / (k+1)) = (7967402793661:ℝ)/(5724577983167040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7967402793661:ℝ)/(5724577983167040:ℝ) ≤ (1391788672824:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((719:ℝ)/(718:ℝ))
      = Real.log (1 + (1:ℝ)/(718:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(718:ℝ))^(k+1) / (k+1) := hL
    _ = (7967402793661:ℝ)/(5724577983167040:ℝ) := hV
    _ ≤ (1391788672824:ℝ)/1000000000000000 := hle

example : Real.log ((727:ℝ)/(726:ℝ)) ≤ (1376462708725:ℝ)/1000000000000000 := by
  have hq : (727:ℝ)/(726:ℝ) = 1 + (1:ℝ)/(726:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(726:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(726:ℝ))^(k+1) / (k+1)) = (2776179566987:ℝ)/(2016894136973760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2776179566987:ℝ)/(2016894136973760:ℝ) ≤ (1376462708725:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((727:ℝ)/(726:ℝ))
      = Real.log (1 + (1:ℝ)/(726:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(726:ℝ))^(k+1) / (k+1) := hL
    _ = (2776179566987:ℝ)/(2016894136973760:ℝ) := hV
    _ ≤ (1376462708725:ℝ)/1000000000000000 := hle

example : Real.log ((733:ℝ)/(732:ℝ)) ≤ (1365187925341:ℝ)/1000000000000000 := by
  have hq : (733:ℝ)/(732:ℝ) = 1 + (1:ℝ)/(732:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(732:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(732:ℝ))^(k+1) / (k+1)) = (717278564543:ℝ)/(525406466926080:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (717278564543:ℝ)/(525406466926080:ℝ) ≤ (1365187925341:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((733:ℝ)/(732:ℝ))
      = Real.log (1 + (1:ℝ)/(732:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(732:ℝ))^(k+1) / (k+1) := hL
    _ = (717278564543:ℝ)/(525406466926080:ℝ) := hV
    _ ≤ (1365187925341:ℝ)/1000000000000000 := hle

example : Real.log ((739:ℝ)/(738:ℝ)) ≤ (1354096347731:ℝ)/1000000000000000 := by
  have hq : (739:ℝ)/(738:ℝ) = 1 + (1:ℝ)/(738:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(738:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(738:ℝ))^(k+1) / (k+1)) = (2964362944637:ℝ)/(2189181700111680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2964362944637:ℝ)/(2189181700111680:ℝ) ≤ (1354096347731:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((739:ℝ)/(738:ℝ))
      = Real.log (1 + (1:ℝ)/(738:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(738:ℝ))^(k+1) / (k+1) := hL
    _ = (2964362944637:ℝ)/(2189181700111680:ℝ) := hV
    _ ≤ (1354096347731:ℝ)/1000000000000000 := hle

example : Real.log ((743:ℝ)/(742:ℝ)) ≤ (1346801550380:ℝ)/1000000000000000 := by
  have hq : (743:ℝ)/(742:ℝ) = 1 + (1:ℝ)/(742:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(742:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(742:ℝ))^(k+1) / (k+1)) = (9087499265641:ℝ)/(6747467184816960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (9087499265641:ℝ)/(6747467184816960:ℝ) ≤ (1346801550380:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((743:ℝ)/(742:ℝ))
      = Real.log (1 + (1:ℝ)/(742:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(742:ℝ))^(k+1) / (k+1) := hL
    _ = (9087499265641:ℝ)/(6747467184816960:ℝ) := hV
    _ ≤ (1346801550380:ℝ)/1000000000000000 := hle

example : Real.log ((757:ℝ)/(756:ℝ)) ≤ (1321877257917:ℝ)/1000000000000000 := by
  have hq : (757:ℝ)/(756:ℝ) = 1 + (1:ℝ)/(756:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(756:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(756:ℝ))^(k+1) / (k+1)) = (51005867033:ℝ)/(38585932791840:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (51005867033:ℝ)/(38585932791840:ℝ) ≤ (1321877257917:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((757:ℝ)/(756:ℝ))
      = Real.log (1 + (1:ℝ)/(756:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(756:ℝ))^(k+1) / (k+1) := hL
    _ = (51005867033:ℝ)/(38585932791840:ℝ) := hV
    _ ≤ (1321877257917:ℝ)/1000000000000000 := hle

example : Real.log ((769:ℝ)/(768:ℝ)) ≤ (1301236357973:ℝ)/1000000000000000 := by
  have hq : (769:ℝ)/(768:ℝ) = 1 + (1:ℝ)/(768:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(768:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(768:ℝ))^(k+1) / (k+1)) = (1738330274881:ℝ)/(1335906627747840:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1738330274881:ℝ)/(1335906627747840:ℝ) ≤ (1301236357973:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((769:ℝ)/(768:ℝ))
      = Real.log (1 + (1:ℝ)/(768:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(768:ℝ))^(k+1) / (k+1) := hL
    _ = (1738330274881:ℝ)/(1335906627747840:ℝ) := hV
    _ ≤ (1301236357973:ℝ)/1000000000000000 := hle

example : Real.log ((773:ℝ)/(772:ℝ)) ≤ (1294498562647:ℝ)/1000000000000000 := by
  have hq : (773:ℝ)/(772:ℝ) = 1 + (1:ℝ)/(772:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(772:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(772:ℝ))^(k+1) / (k+1)) = (1331126538377:ℝ)/(1028295107301120:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1331126538377:ℝ)/(1028295107301120:ℝ) ≤ (1294498562647:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((773:ℝ)/(772:ℝ))
      = Real.log (1 + (1:ℝ)/(772:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(772:ℝ))^(k+1) / (k+1) := hL
    _ = (1331126538377:ℝ)/(1028295107301120:ℝ) := hV
    _ ≤ (1294498562647:ℝ)/1000000000000000 := hle

example : Real.log ((787:ℝ)/(786:ℝ)) ≤ (1271455988198:ℝ)/1000000000000000 := by
  have hq : (787:ℝ)/(786:ℝ) = 1 + (1:ℝ)/(786:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(786:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(786:ℝ))^(k+1) / (k+1)) = (3814293095237:ℝ)/(2999941115261760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3814293095237:ℝ)/(2999941115261760:ℝ) ≤ (1271455988198:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((787:ℝ)/(786:ℝ))
      = Real.log (1 + (1:ℝ)/(786:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(786:ℝ))^(k+1) / (k+1) := hL
    _ = (3814293095237:ℝ)/(2999941115261760:ℝ) := hV
    _ ≤ (1271455988198:ℝ)/1000000000000000 := hle

example : Real.log ((797:ℝ)/(796:ℝ)) ≤ (1255492945834:ℝ)/1000000000000000 := by
  have hq : (797:ℝ)/(796:ℝ) = 1 + (1:ℝ)/(796:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(796:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(796:ℝ))^(k+1) / (k+1)) = (3009129504709:ℝ)/(2396771335672320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3009129504709:ℝ)/(2396771335672320:ℝ) ≤ (1255492945834:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((797:ℝ)/(796:ℝ))
      = Real.log (1 + (1:ℝ)/(796:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(796:ℝ))^(k+1) / (k+1) := hL
    _ = (3009129504709:ℝ)/(2396771335672320:ℝ) := hV
    _ ≤ (1255492945834:ℝ)/1000000000000000 := hle

example : Real.log ((809:ℝ)/(808:ℝ)) ≤ (1236858537398:ℝ)/1000000000000000 := by
  have hq : (809:ℝ)/(808:ℝ) = 1 + (1:ℝ)/(808:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(808:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(808:ℝ))^(k+1) / (k+1)) = (6389517942893:ℝ)/(5165924598251520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6389517942893:ℝ)/(5165924598251520:ℝ) ≤ (1236858537398:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((809:ℝ)/(808:ℝ))
      = Real.log (1 + (1:ℝ)/(808:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(808:ℝ))^(k+1) / (k+1) := hL
    _ = (6389517942893:ℝ)/(5165924598251520:ℝ) := hV
    _ ≤ (1236858537398:ℝ)/1000000000000000 := hle

example : Real.log ((823:ℝ)/(822:ℝ)) ≤ (1215805620891:ℝ)/1000000000000000 := by
  have hq : (823:ℝ)/(822:ℝ) = 1 + (1:ℝ)/(822:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(822:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(822:ℝ))^(k+1) / (k+1)) = (4562713867547:ℝ)/(3752831693776320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4562713867547:ℝ)/(3752831693776320:ℝ) ≤ (1215805620891:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((823:ℝ)/(822:ℝ))
      = Real.log (1 + (1:ℝ)/(822:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(822:ℝ))^(k+1) / (k+1) := hL
    _ = (4562713867547:ℝ)/(3752831693776320:ℝ) := hV
    _ ≤ (1215805620891:ℝ)/1000000000000000 := hle

example : Real.log ((827:ℝ)/(826:ℝ)) ≤ (1209921502715:ℝ)/1000000000000000 := by
  have hq : (827:ℝ)/(826:ℝ) = 1 + (1:ℝ)/(826:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(826:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(826:ℝ))^(k+1) / (k+1)) = (13956569622211:ℝ)/(11535103385561280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (13956569622211:ℝ)/(11535103385561280:ℝ) ≤ (1209921502715:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((827:ℝ)/(826:ℝ))
      = Real.log (1 + (1:ℝ)/(826:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(826:ℝ))^(k+1) / (k+1) := hL
    _ = (13956569622211:ℝ)/(11535103385561280:ℝ) := hV
    _ ≤ (1209921502715:ℝ)/1000000000000000 := hle

example : Real.log ((829:ℝ)/(828:ℝ)) ≤ (1207000750037:ℝ)/1000000000000000 := by
  have hq : (829:ℝ)/(828:ℝ) = 1 + (1:ℝ)/(828:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(828:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(828:ℝ))^(k+1) / (k+1)) = (1174354544003:ℝ)/(972952621585920:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1174354544003:ℝ)/(972952621585920:ℝ) ≤ (1207000750037:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((829:ℝ)/(828:ℝ))
      = Real.log (1 + (1:ℝ)/(828:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(828:ℝ))^(k+1) / (k+1) := hL
    _ = (1174354544003:ℝ)/(972952621585920:ℝ) := hV
    _ ≤ (1207000750037:ℝ)/1000000000000000 := hle

example : Real.log ((839:ℝ)/(838:ℝ)) ≤ (1192605985125:ℝ)/1000000000000000 := by
  have hq : (839:ℝ)/(838:ℝ) = 1 + (1:ℝ)/(838:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(838:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(838:ℝ))^(k+1) / (k+1)) = (14785578875161:ℝ)/(12397706417375040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (14785578875161:ℝ)/(12397706417375040:ℝ) ≤ (1192605985125:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((839:ℝ)/(838:ℝ))
      = Real.log (1 + (1:ℝ)/(838:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(838:ℝ))^(k+1) / (k+1) := hL
    _ = (14785578875161:ℝ)/(12397706417375040:ℝ) := hV
    _ ≤ (1192605985125:ℝ)/1000000000000000 := hle

example : Real.log ((853:ℝ)/(852:ℝ)) ≤ (1173020662365:ℝ)/1000000000000000 := by
  have hq : (853:ℝ)/(852:ℝ) = 1 + (1:ℝ)/(852:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(852:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(852:ℝ))^(k+1) / (k+1)) = (329142264917:ℝ)/(280593748667520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (329142264917:ℝ)/(280593748667520:ℝ) ≤ (1173020662365:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((853:ℝ)/(852:ℝ))
      = Real.log (1 + (1:ℝ)/(852:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(852:ℝ))^(k+1) / (k+1) := hL
    _ = (329142264917:ℝ)/(280593748667520:ℝ) := hV
    _ ≤ (1173020662365:ℝ)/1000000000000000 := hle

example : Real.log ((857:ℝ)/(856:ℝ)) ≤ (1167542456039:ℝ)/1000000000000000 := by
  have hq : (857:ℝ)/(856:ℝ) = 1 + (1:ℝ)/(856:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(856:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(856:ℝ))^(k+1) / (k+1)) = (8048830180793:ℝ)/(6893822266736640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (8048830180793:ℝ)/(6893822266736640:ℝ) ≤ (1167542456039:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((857:ℝ)/(856:ℝ))
      = Real.log (1 + (1:ℝ)/(856:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(856:ℝ))^(k+1) / (k+1) := hL
    _ = (8048830180793:ℝ)/(6893822266736640:ℝ) := hV
    _ ≤ (1167542456039:ℝ)/1000000000000000 := hle

example : Real.log ((859:ℝ)/(858:ℝ)) ≤ (1164822496295:ℝ)/1000000000000000 := by
  have hq : (859:ℝ)/(858:ℝ) = 1 + (1:ℝ)/(858:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(858:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(858:ℝ))^(k+1) / (k+1)) = (5416218657137:ℝ)/(4649823191407680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5416218657137:ℝ)/(4649823191407680:ℝ) ≤ (1164822496295:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((859:ℝ)/(858:ℝ))
      = Real.log (1 + (1:ℝ)/(858:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(858:ℝ))^(k+1) / (k+1) := hL
    _ = (5416218657137:ℝ)/(4649823191407680:ℝ) := hV
    _ ≤ (1164822496295:ℝ)/1000000000000000 := hle

example : Real.log ((863:ℝ)/(862:ℝ)) ≤ (1159420419736:ℝ)/1000000000000000 := by
  have hq : (863:ℝ)/(862:ℝ) = 1 + (1:ℝ)/(862:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(862:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(862:ℝ))^(k+1) / (k+1)) = (16553831443141:ℝ)/(14277678020304960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (16553831443141:ℝ)/(14277678020304960:ℝ) ≤ (1159420419736:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((863:ℝ)/(862:ℝ))
      = Real.log (1 + (1:ℝ)/(862:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(862:ℝ))^(k+1) / (k+1) := hL
    _ = (16553831443141:ℝ)/(14277678020304960:ℝ) := hV
    _ ≤ (1159420419736:ℝ)/1000000000000000 := hle

example : Real.log ((877:ℝ)/(876:ℝ)) ≤ (1140901435793:ℝ)/1000000000000000 := by
  have hq : (877:ℝ)/(876:ℝ) = 1 + (1:ℝ)/(876:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(876:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(876:ℝ))^(k+1) / (k+1)) = (1471325175653:ℝ)/(1289616376573440:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1471325175653:ℝ)/(1289616376573440:ℝ) ≤ (1140901435793:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((877:ℝ)/(876:ℝ))
      = Real.log (1 + (1:ℝ)/(876:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(876:ℝ))^(k+1) / (k+1) := hL
    _ = (1471325175653:ℝ)/(1289616376573440:ℝ) := hV
    _ ≤ (1140901435793:ℝ)/1000000000000000 := hle

example : Real.log ((883:ℝ)/(882:ℝ)) ≤ (1133144597170:ℝ)/1000000000000000 := by
  have hq : (883:ℝ)/(882:ℝ) = 1 + (1:ℝ)/(882:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(882:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(882:ℝ))^(k+1) / (k+1)) = (6048229443797:ℝ)/(5337561913024320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6048229443797:ℝ)/(5337561913024320:ℝ) ≤ (1133144597170:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((883:ℝ)/(882:ℝ))
      = Real.log (1 + (1:ℝ)/(882:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(882:ℝ))^(k+1) / (k+1) := hL
    _ = (6048229443797:ℝ)/(5337561913024320:ℝ) := hV
    _ ≤ (1133144597170:ℝ)/1000000000000000 := hle

example : Real.log ((887:ℝ)/(886:ℝ)) ≤ (1128031704500:ℝ)/1000000000000000 := by
  have hq : (887:ℝ)/(886:ℝ) = 1 + (1:ℝ)/(886:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(886:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(886:ℝ))^(k+1) / (k+1)) = (18476136846961:ℝ)/(16379093578025280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (18476136846961:ℝ)/(16379093578025280:ℝ) ≤ (1128031704500:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((887:ℝ)/(886:ℝ))
      = Real.log (1 + (1:ℝ)/(886:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(886:ℝ))^(k+1) / (k+1) := hL
    _ = (18476136846961:ℝ)/(16379093578025280:ℝ) := hV
    _ ≤ (1128031704500:ℝ)/1000000000000000 := hle

example : Real.log ((907:ℝ)/(906:ℝ)) ≤ (1103144072159:ℝ)/1000000000000000 := by
  have hq : (907:ℝ)/(906:ℝ) = 1 + (1:ℝ)/(906:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(906:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(906:ℝ))^(k+1) / (k+1)) = (6734001735737:ℝ)/(6104371954397760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6734001735737:ℝ)/(6104371954397760:ℝ) ≤ (1103144072159:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((907:ℝ)/(906:ℝ))
      = Real.log (1 + (1:ℝ)/(906:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(906:ℝ))^(k+1) / (k+1) := hL
    _ = (6734001735737:ℝ)/(6104371954397760:ℝ) := hV
    _ ≤ (1103144072159:ℝ)/1000000000000000 := hle

example : Real.log ((919:ℝ)/(918:ℝ)) ≤ (1088731735198:ℝ)/1000000000000000 := by
  have hq : (919:ℝ)/(918:ℝ) = 1 + (1:ℝ)/(918:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(918:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(918:ℝ))^(k+1) / (k+1)) = (7097972105387:ℝ)/(6519486734815680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7097972105387:ℝ)/(6519486734815680:ℝ) ≤ (1088731735198:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((919:ℝ)/(918:ℝ))
      = Real.log (1 + (1:ℝ)/(918:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(918:ℝ))^(k+1) / (k+1) := hL
    _ = (7097972105387:ℝ)/(6519486734815680:ℝ) := hV
    _ ≤ (1088731735198:ℝ)/1000000000000000 := hle

example : Real.log ((929:ℝ)/(928:ℝ)) ≤ (1077006027639:ℝ)/1000000000000000 := by
  have hq : (929:ℝ)/(928:ℝ) = 1 + (1:ℝ)/(928:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(928:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(928:ℝ))^(k+1) / (k+1)) = (11118578689643:ℝ)/(10323599315435520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (11118578689643:ℝ)/(10323599315435520:ℝ) ≤ (1077006027639:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((929:ℝ)/(928:ℝ))
      = Real.log (1 + (1:ℝ)/(928:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(928:ℝ))^(k+1) / (k+1) := hL
    _ = (11118578689643:ℝ)/(10323599315435520:ℝ) := hV
    _ ≤ (1077006027639:ℝ)/1000000000000000 := hle

example : Real.log ((937:ℝ)/(936:ℝ)) ≤ (1067805760832:ℝ)/1000000000000000 := by
  have hq : (937:ℝ)/(936:ℝ) = 1 + (1:ℝ)/(936:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(936:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(936:ℝ))^(k+1) / (k+1)) = (3835672400431:ℝ)/(3592106861690880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3835672400431:ℝ)/(3592106861690880:ℝ) ≤ (1067805760832:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((937:ℝ)/(936:ℝ))
      = Real.log (1 + (1:ℝ)/(936:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(936:ℝ))^(k+1) / (k+1) := hL
    _ = (3835672400431:ℝ)/(3592106861690880:ℝ) := hV
    _ ≤ (1067805760832:ℝ)/1000000000000000 := hle

example : Real.log ((947:ℝ)/(946:ℝ)) ≤ (1056524134201:ℝ)/1000000000000000 := by
  have hq : (947:ℝ)/(946:ℝ) = 1 + (1:ℝ)/(946:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(946:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(946:ℝ))^(k+1) / (k+1)) = (24013549495711:ℝ)/(22728822483449280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (24013549495711:ℝ)/(22728822483449280:ℝ) ≤ (1056524134201:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((947:ℝ)/(946:ℝ))
      = Real.log (1 + (1:ℝ)/(946:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(946:ℝ))^(k+1) / (k+1) := hL
    _ = (24013549495711:ℝ)/(22728822483449280:ℝ) := hV
    _ ≤ (1056524134201:ℝ)/1000000000000000 := hle

example : Real.log ((953:ℝ)/(952:ℝ)) ≤ (1049868862838:ℝ)/1000000000000000 := by
  have hq : (953:ℝ)/(952:ℝ) = 1 + (1:ℝ)/(952:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(952:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(952:ℝ))^(k+1) / (k+1)) = (12314337623633:ℝ)/(11729405509140480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (12314337623633:ℝ)/(11729405509140480:ℝ) ≤ (1049868862838:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((953:ℝ)/(952:ℝ))
      = Real.log (1 + (1:ℝ)/(952:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(952:ℝ))^(k+1) / (k+1) := hL
    _ = (12314337623633:ℝ)/(11729405509140480:ℝ) := hV
    _ ≤ (1049868862838:ℝ)/1000000000000000 := hle

example : Real.log ((967:ℝ)/(966:ℝ)) ≤ (1034661240778:ℝ)/1000000000000000 := by
  have hq : (967:ℝ)/(966:ℝ) = 1 + (1:ℝ)/(966:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(966:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(966:ℝ))^(k+1) / (k+1)) = (8703297167987:ℝ)/(8411735962445760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (8703297167987:ℝ)/(8411735962445760:ℝ) ≤ (1034661240778:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((967:ℝ)/(966:ℝ))
      = Real.log (1 + (1:ℝ)/(966:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(966:ℝ))^(k+1) / (k+1) := hL
    _ = (8703297167987:ℝ)/(8411735962445760:ℝ) := hV
    _ ≤ (1034661240778:ℝ)/1000000000000000 := hle

example : Real.log ((977:ℝ)/(976:ℝ)) ≤ (1024065629692:ℝ)/1000000000000000 := by
  have hq : (977:ℝ)/(976:ℝ) = 1 + (1:ℝ)/(976:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(976:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(976:ℝ))^(k+1) / (k+1)) = (13604047439543:ℝ)/(13284351163760640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (13604047439543:ℝ)/(13284351163760640:ℝ) ≤ (1024065629692:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((977:ℝ)/(976:ℝ))
      = Real.log (1 + (1:ℝ)/(976:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(976:ℝ))^(k+1) / (k+1) := hL
    _ = (13604047439543:ℝ)/(13284351163760640:ℝ) := hV
    _ ≤ (1024065629692:ℝ)/1000000000000000 := hle

example : Real.log ((983:ℝ)/(982:ℝ)) ≤ (1017811792702:ℝ)/1000000000000000 := by
  have hq : (983:ℝ)/(982:ℝ) = 1 + (1:ℝ)/(982:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(982:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(982:ℝ))^(k+1) / (k+1)) = (27883428452641:ℝ)/(27395466089712960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (27883428452641:ℝ)/(27395466089712960:ℝ) ≤ (1017811792702:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((983:ℝ)/(982:ℝ))
      = Real.log (1 + (1:ℝ)/(982:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(982:ℝ))^(k+1) / (k+1) := hL
    _ = (27883428452641:ℝ)/(27395466089712960:ℝ) := hV
    _ ≤ (1017811792702:ℝ)/1000000000000000 := hle

example : Real.log ((997:ℝ)/(996:ℝ)) ≤ (1003512377242:ℝ)/1000000000000000 := by
  have hq : (997:ℝ)/(996:ℝ) = 1 + (1:ℝ)/(996:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(996:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(996:ℝ))^(k+1) / (k+1)) = (1229502563389:ℝ)/(1225199201598720:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1229502563389:ℝ)/(1225199201598720:ℝ) ≤ (1003512377242:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((997:ℝ)/(996:ℝ))
      = Real.log (1 + (1:ℝ)/(996:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(996:ℝ))^(k+1) / (k+1) := hL
    _ = (1229502563389:ℝ)/(1225199201598720:ℝ) := hV
    _ ≤ (1003512377242:ℝ)/1000000000000000 := hle

example : Real.log ((1009:ℝ)/(1008:ℝ)) ≤ (991571722297:ℝ)/1000000000000000 := by
  have hq : (1009:ℝ)/(1008:ℝ) = 1 + (1:ℝ)/(1008:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1008:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1008:ℝ))^(k+1) / (k+1)) = (5159371471381:ℝ)/(5203225702563840:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5159371471381:ℝ)/(5203225702563840:ℝ) ≤ (991571722297:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1009:ℝ)/(1008:ℝ))
      = Real.log (1 + (1:ℝ)/(1008:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1008:ℝ))^(k+1) / (k+1) := hL
    _ = (5159371471381:ℝ)/(5203225702563840:ℝ) := hV
    _ ≤ (991571722297:ℝ)/1000000000000000 := hle

example : Real.log ((1013:ℝ)/(1012:ℝ)) ≤ (987654401274:ℝ)/1000000000000000 := by
  have hq : (1013:ℝ)/(1012:ℝ) = 1 + (1:ℝ)/(1012:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1012:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1012:ℝ))^(k+1) / (k+1)) = (491415495469:ℝ)/(497558148716640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (491415495469:ℝ)/(497558148716640:ℝ) ≤ (987654401274:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1013:ℝ)/(1012:ℝ))
      = Real.log (1 + (1:ℝ)/(1012:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1012:ℝ))^(k+1) / (k+1) := hL
    _ = (491415495469:ℝ)/(497558148716640:ℝ) := hV
    _ ≤ (987654401274:ℝ)/1000000000000000 := hle

example : Real.log ((1019:ℝ)/(1018:ℝ)) ≤ (981836112258:ℝ)/1000000000000000 := by
  have hq : (1019:ℝ)/(1018:ℝ) = 1 + (1:ℝ)/(1018:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1018:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1018:ℝ))^(k+1) / (k+1)) = (32203208677411:ℝ)/(32798965403087040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (32203208677411:ℝ)/(32798965403087040:ℝ) ≤ (981836112258:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1019:ℝ)/(1018:ℝ))
      = Real.log (1 + (1:ℝ)/(1018:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1018:ℝ))^(k+1) / (k+1) := hL
    _ = (32203208677411:ℝ)/(32798965403087040:ℝ) := hV
    _ ≤ (981836112258:ℝ)/1000000000000000 := hle

example : Real.log ((1033:ℝ)/(1032:ℝ)) ≤ (968523078132:ℝ)/1000000000000000 := by
  have hq : (1033:ℝ)/(1032:ℝ) = 1 + (1:ℝ)/(1032:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1032:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1032:ℝ))^(k+1) / (k+1)) = (5668634614711:ℝ)/(5852864782172160:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5668634614711:ℝ)/(5852864782172160:ℝ) ≤ (968523078132:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1033:ℝ)/(1032:ℝ))
      = Real.log (1 + (1:ℝ)/(1032:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1032:ℝ))^(k+1) / (k+1) := hL
    _ = (5668634614711:ℝ)/(5852864782172160:ℝ) := hV
    _ ≤ (968523078132:ℝ)/1000000000000000 := hle

example : Real.log ((1039:ℝ)/(1038:ℝ)) ≤ (962927373395:ℝ)/1000000000000000 := by
  have hq : (1039:ℝ)/(1038:ℝ) = 1 + (1:ℝ)/(1038:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1038:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1038:ℝ))^(k+1) / (k+1)) = (11603267385887:ℝ)/(12049992249151680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (11603267385887:ℝ)/(12049992249151680:ℝ) ≤ (962927373395:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1039:ℝ)/(1038:ℝ))
      = Real.log (1 + (1:ℝ)/(1038:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1038:ℝ))^(k+1) / (k+1) := hL
    _ = (11603267385887:ℝ)/(12049992249151680:ℝ) := hV
    _ ≤ (962927373395:ℝ)/1000000000000000 := hle

example : Real.log ((1049:ℝ)/(1048:ℝ)) ≤ (953743515311:ℝ)/1000000000000000 := by
  have hq : (1049:ℝ)/(1048:ℝ) = 1 + (1:ℝ)/(1048:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1048:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1048:ℝ))^(k+1) / (k+1)) = (18085447964393:ℝ)/(18962590753259520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (18085447964393:ℝ)/(18962590753259520:ℝ) ≤ (953743515311:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1049:ℝ)/(1048:ℝ))
      = Real.log (1 + (1:ℝ)/(1048:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1048:ℝ))^(k+1) / (k+1) := hL
    _ = (18085447964393:ℝ)/(18962590753259520:ℝ) := hV
    _ ≤ (953743515311:ℝ)/1000000000000000 := hle

example : Real.log ((1063:ℝ)/(1062:ℝ)) ≤ (941176540065:ℝ)/1000000000000000 := by
  have hq : (1063:ℝ)/(1062:ℝ) = 1 + (1:ℝ)/(1062:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1062:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1062:ℝ))^(k+1) / (k+1)) = (12714335788547:ℝ)/(13508980778128320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (12714335788547:ℝ)/(13508980778128320:ℝ) ≤ (941176540065:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1063:ℝ)/(1062:ℝ))
      = Real.log (1 + (1:ℝ)/(1062:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1062:ℝ))^(k+1) / (k+1) := hL
    _ = (12714335788547:ℝ)/(13508980778128320:ℝ) := hV
    _ ≤ (941176540065:ℝ)/1000000000000000 := hle

example : Real.log ((1069:ℝ)/(1068:ℝ)) ≤ (935891504907:ℝ)/1000000000000000 := by
  have hq : (1069:ℝ)/(1068:ℝ) = 1 + (1:ℝ)/(1068:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1068:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1068:ℝ))^(k+1) / (k+1)) = (3251035990253:ℝ)/(3473731702033920:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3251035990253:ℝ)/(3473731702033920:ℝ) ≤ (935891504907:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1069:ℝ)/(1068:ℝ))
      = Real.log (1 + (1:ℝ)/(1068:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1068:ℝ))^(k+1) / (k+1) := hL
    _ = (3251035990253:ℝ)/(3473731702033920:ℝ) := hV
    _ ≤ (935891504907:ℝ)/1000000000000000 := hle

example : Real.log ((1087:ℝ)/(1086:ℝ)) ≤ (920386627330:ℝ)/1000000000000000 := by
  have hq : (1087:ℝ)/(1086:ℝ) = 1 + (1:ℝ)/(1086:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1086:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1086:ℝ))^(k+1) / (k+1)) = (13903349056487:ℝ)/(15105987683501760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (13903349056487:ℝ)/(15105987683501760:ℝ) ≤ (920386627330:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1087:ℝ)/(1086:ℝ))
      = Real.log (1 + (1:ℝ)/(1086:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1086:ℝ))^(k+1) / (k+1) := hL
    _ = (13903349056487:ℝ)/(15105987683501760:ℝ) := hV
    _ ≤ (920386627330:ℝ)/1000000000000000 := hle

example : Real.log ((1093:ℝ)/(1092:ℝ)) ≤ (915331871690:ℝ)/1000000000000000 := by
  have hq : (1093:ℝ)/(1092:ℝ) = 1 + (1:ℝ)/(1092:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1092:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1092:ℝ))^(k+1) / (k+1)) = (1776649628959:ℝ)/(1940989584119040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1776649628959:ℝ)/(1940989584119040:ℝ) ≤ (915331871690:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1093:ℝ)/(1092:ℝ))
      = Real.log (1 + (1:ℝ)/(1092:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1092:ℝ))^(k+1) / (k+1) := hL
    _ = (1776649628959:ℝ)/(1940989584119040:ℝ) := hV
    _ ≤ (915331871690:ℝ)/1000000000000000 := hle

example : Real.log ((1097:ℝ)/(1096:ℝ)) ≤ (911992767271:ℝ)/1000000000000000 := by
  have hq : (1097:ℝ)/(1096:ℝ) = 1 + (1:ℝ)/(1096:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1096:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1096:ℝ))^(k+1) / (k+1)) = (21633930186293:ℝ)/(23721602805104640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (21633930186293:ℝ)/(23721602805104640:ℝ) ≤ (911992767271:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1097:ℝ)/(1096:ℝ))
      = Real.log (1 + (1:ℝ)/(1096:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1096:ℝ))^(k+1) / (k+1) := hL
    _ = (21633930186293:ℝ)/(23721602805104640:ℝ) := hV
    _ ≤ (911992767271:ℝ)/1000000000000000 := hle

example : Real.log ((1103:ℝ)/(1102:ℝ)) ≤ (907029540644:ℝ)/1000000000000000 := by
  have hq : (1103:ℝ)/(1102:ℝ) = 1 + (1:ℝ)/(1102:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1102:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1102:ℝ))^(k+1) / (k+1)) = (44223250294141:ℝ)/(48756130106640960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (44223250294141:ℝ)/(48756130106640960:ℝ) ≤ (907029540644:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1103:ℝ)/(1102:ℝ))
      = Real.log (1 + (1:ℝ)/(1102:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1102:ℝ))^(k+1) / (k+1) := hL
    _ = (44223250294141:ℝ)/(48756130106640960:ℝ) := hV
    _ ≤ (907029540644:ℝ)/1000000000000000 := hle

example : Real.log ((1109:ℝ)/(1108:ℝ)) ≤ (902120043139:ℝ)/1000000000000000 := by
  have hq : (1109:ℝ)/(1108:ℝ) = 1 + (1:ℝ)/(1108:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1108:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1108:ℝ))^(k+1) / (k+1)) = (2824648462471:ℝ)/(3131122608301440:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2824648462471:ℝ)/(3131122608301440:ℝ) ≤ (902120043139:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1109:ℝ)/(1108:ℝ))
      = Real.log (1 + (1:ℝ)/(1108:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1108:ℝ))^(k+1) / (k+1) := hL
    _ = (2824648462471:ℝ)/(3131122608301440:ℝ) := hV
    _ ≤ (902120043139:ℝ)/1000000000000000 := hle

example : Real.log ((1117:ℝ)/(1116:ℝ)) ≤ (895656127946:ℝ)/1000000000000000 := by
  have hq : (1117:ℝ)/(1116:ℝ) = 1 + (1:ℝ)/(1116:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1116:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1116:ℝ))^(k+1) / (k+1)) = (3876165245903:ℝ)/(4327738207741440:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3876165245903:ℝ)/(4327738207741440:ℝ) ≤ (895656127946:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1117:ℝ)/(1116:ℝ))
      = Real.log (1 + (1:ℝ)/(1116:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1116:ℝ))^(k+1) / (k+1) := hL
    _ = (3876165245903:ℝ)/(4327738207741440:ℝ) := hV
    _ ≤ (895656127946:ℝ)/1000000000000000 := hle

example : Real.log ((1123:ℝ)/(1122:ℝ)) ≤ (890868655803:ℝ)/1000000000000000 := by
  have hq : (1123:ℝ)/(1122:ℝ) = 1 + (1:ℝ)/(1122:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1122:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1122:ℝ))^(k+1) / (k+1)) = (15840831108797:ℝ)/(17781331743616320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (15840831108797:ℝ)/(17781331743616320:ℝ) ≤ (890868655803:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1123:ℝ)/(1122:ℝ))
      = Real.log (1 + (1:ℝ)/(1122:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1122:ℝ))^(k+1) / (k+1) := hL
    _ = (15840831108797:ℝ)/(17781331743616320:ℝ) := hV
    _ ≤ (890868655803:ℝ)/1000000000000000 := hle

example : Real.log ((1129:ℝ)/(1128:ℝ)) ≤ (886132091659:ℝ)/1000000000000000 := by
  have hq : (1129:ℝ)/(1128:ℝ) = 1 + (1:ℝ)/(1128:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1128:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1128:ℝ))^(k+1) / (k+1)) = (8091219213631:ℝ)/(9130940285091840:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (8091219213631:ℝ)/(9130940285091840:ℝ) ≤ (886132091659:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1129:ℝ)/(1128:ℝ))
      = Real.log (1 + (1:ℝ)/(1128:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1128:ℝ))^(k+1) / (k+1) := hL
    _ = (8091219213631:ℝ)/(9130940285091840:ℝ) := hV
    _ ≤ (886132091659:ℝ)/1000000000000000 := hle

example : Real.log ((1153:ℝ)/(1152:ℝ)) ≤ (867679013224:ℝ)/1000000000000000 := by
  have hq : (1153:ℝ)/(1152:ℝ) = 1 + (1:ℝ)/(1152:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1152:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1152:ℝ))^(k+1) / (k+1)) = (8802205284961:ℝ)/(10144540954460160:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (8802205284961:ℝ)/(10144540954460160:ℝ) ≤ (867679013224:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1153:ℝ)/(1152:ℝ))
      = Real.log (1 + (1:ℝ)/(1152:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1152:ℝ))^(k+1) / (k+1) := hL
    _ = (8802205284961:ℝ)/(10144540954460160:ℝ) := hV
    _ ≤ (867679013224:ℝ)/1000000000000000 := hle

example : Real.log ((1163:ℝ)/(1162:ℝ)) ≤ (860215106809:ℝ)/1000000000000000 := by
  have hq : (1163:ℝ)/(1162:ℝ) = 1 + (1:ℝ)/(1162:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1162:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1162:ℝ))^(k+1) / (k+1)) = (54671244526891:ℝ)/(63555317843424960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (54671244526891:ℝ)/(63555317843424960:ℝ) ≤ (860215106809:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1163:ℝ)/(1162:ℝ))
      = Real.log (1 + (1:ℝ)/(1162:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1162:ℝ))^(k+1) / (k+1) := hL
    _ = (54671244526891:ℝ)/(63555317843424960:ℝ) := hV
    _ ≤ (860215106809:ℝ)/1000000000000000 := hle

example : Real.log ((1187:ℝ)/(1186:ℝ)) ≤ (842815051999:ℝ)/1000000000000000 := by
  have hq : (1187:ℝ)/(1186:ℝ) = 1 + (1:ℝ)/(1186:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1186:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1186:ℝ))^(k+1) / (k+1)) = (59330359930711:ℝ)/(70395467890745280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (59330359930711:ℝ)/(70395467890745280:ℝ) ≤ (842815051999:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1187:ℝ)/(1186:ℝ))
      = Real.log (1 + (1:ℝ)/(1186:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1186:ℝ))^(k+1) / (k+1) := hL
    _ = (59330359930711:ℝ)/(70395467890745280:ℝ) := hV
    _ ≤ (842815051999:ℝ)/1000000000000000 := hle

example : Real.log ((1193:ℝ)/(1192:ℝ)) ≤ (838574472623:ℝ)/1000000000000000 := by
  have hq : (1193:ℝ)/(1192:ℝ) = 1 + (1:ℝ)/(1192:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1192:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1192:ℝ))^(k+1) / (k+1)) = (30270122173133:ℝ)/(36097118576148480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (30270122173133:ℝ)/(36097118576148480:ℝ) ≤ (838574472623:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1193:ℝ)/(1192:ℝ))
      = Real.log (1 + (1:ℝ)/(1192:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1192:ℝ))^(k+1) / (k+1) := hL
    _ = (30270122173133:ℝ)/(36097118576148480:ℝ) := hV
    _ ≤ (838574472623:ℝ)/1000000000000000 := hle

example : Real.log ((1213:ℝ)/(1212:ℝ)) ≤ (824742314792:ℝ)/1000000000000000 := by
  have hq : (1213:ℝ)/(1212:ℝ) = 1 + (1:ℝ)/(1212:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1212:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1212:ℝ))^(k+1) / (k+1)) = (5392266961043:ℝ)/(6538123319662080:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5392266961043:ℝ)/(6538123319662080:ℝ) ≤ (824742314792:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1213:ℝ)/(1212:ℝ))
      = Real.log (1 + (1:ℝ)/(1212:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1212:ℝ))^(k+1) / (k+1) := hL
    _ = (5392266961043:ℝ)/(6538123319662080:ℝ) := hV
    _ ≤ (824742314792:ℝ)/1000000000000000 := hle

example : Real.log ((1217:ℝ)/(1216:ℝ)) ≤ (822030461416:ℝ)/1000000000000000 := by
  have hq : (1217:ℝ)/(1216:ℝ) = 1 + (1:ℝ)/(1216:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1216:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1216:ℝ))^(k+1) / (k+1)) = (32782875541043:ℝ)/(39880365849968640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (32782875541043:ℝ)/(39880365849968640:ℝ) ≤ (822030461416:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1217:ℝ)/(1216:ℝ))
      = Real.log (1 + (1:ℝ)/(1216:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1216:ℝ))^(k+1) / (k+1) := hL
    _ = (32782875541043:ℝ)/(39880365849968640:ℝ) := hV
    _ ≤ (822030461416:ℝ)/1000000000000000 := hle

example : Real.log ((1223:ℝ)/(1222:ℝ)) ≤ (817995955633:ℝ)/1000000000000000 := by
  have hq : (1223:ℝ)/(1222:ℝ) = 1 + (1:ℝ)/(1222:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1222:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1222:ℝ))^(k+1) / (k+1)) = (66869556167641:ℝ)/(81748027856688960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (66869556167641:ℝ)/(81748027856688960:ℝ) ≤ (817995955633:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1223:ℝ)/(1222:ℝ))
      = Real.log (1 + (1:ℝ)/(1222:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1222:ℝ))^(k+1) / (k+1) := hL
    _ = (66869556167641:ℝ)/(81748027856688960:ℝ) := hV
    _ ≤ (817995955633:ℝ)/1000000000000000 := hle

example : Real.log ((1229:ℝ)/(1228:ℝ)) ≤ (814000858949:ℝ)/1000000000000000 := by
  have hq : (1229:ℝ)/(1228:ℝ) = 1 + (1:ℝ)/(1228:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1228:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1228:ℝ))^(k+1) / (k+1)) = (17048177583259:ℝ)/(20943685004597760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (17048177583259:ℝ)/(20943685004597760:ℝ) ≤ (814000858949:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1229:ℝ)/(1228:ℝ))
      = Real.log (1 + (1:ℝ)/(1228:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1228:ℝ))^(k+1) / (k+1) := hL
    _ = (17048177583259:ℝ)/(20943685004597760:ℝ) := hV
    _ ≤ (814000858949:ℝ)/1000000000000000 := hle

example : Real.log ((1237:ℝ)/(1236:ℝ)) ≤ (808734374853:ℝ)/1000000000000000 := by
  have hq : (1237:ℝ)/(1236:ℝ) = 1 + (1:ℝ)/(1236:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1236:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1236:ℝ))^(k+1) / (k+1)) = (1458069663257:ℝ)/(1802903040351360:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1458069663257:ℝ)/(1802903040351360:ℝ) ≤ (808734374853:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1237:ℝ)/(1236:ℝ))
      = Real.log (1 + (1:ℝ)/(1236:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1236:ℝ))^(k+1) / (k+1) := hL
    _ = (1458069663257:ℝ)/(1802903040351360:ℝ) := hV
    _ ≤ (808734374853:ℝ)/1000000000000000 := hle

example : Real.log ((1249:ℝ)/(1248:ℝ)) ≤ (800961196206:ℝ)/1000000000000000 := by
  have hq : (1249:ℝ)/(1248:ℝ) = 1 + (1:ℝ)/(1248:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1248:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1248:ℝ))^(k+1) / (k+1)) = (12124236731881:ℝ)/(15137108750499840:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (12124236731881:ℝ)/(15137108750499840:ℝ) ≤ (800961196206:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1249:ℝ)/(1248:ℝ))
      = Real.log (1 + (1:ℝ)/(1248:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1248:ℝ))^(k+1) / (k+1) := hL
    _ = (12124236731881:ℝ)/(15137108750499840:ℝ) := hV
    _ ≤ (800961196206:ℝ)/1000000000000000 := hle

example : Real.log ((1259:ℝ)/(1258:ℝ)) ≤ (794596783963:ℝ)/1000000000000000 := by
  have hq : (1259:ℝ)/(1258:ℝ) = 1 + (1:ℝ)/(1258:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1258:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1258:ℝ))^(k+1) / (k+1)) = (75105417256411:ℝ)/(94520162643983040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (75105417256411:ℝ)/(94520162643983040:ℝ) ≤ (794596783963:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1259:ℝ)/(1258:ℝ))
      = Real.log (1 + (1:ℝ)/(1258:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1258:ℝ))^(k+1) / (k+1) := hL
    _ = (75105417256411:ℝ)/(94520162643983040:ℝ) := hV
    _ ≤ (794596783963:ℝ)/1000000000000000 := hle

example : Real.log ((1277:ℝ)/(1276:ℝ)) ≤ (783392127806:ℝ)/1000000000000000 := by
  have hq : (1277:ℝ)/(1276:ℝ) = 1 + (1:ℝ)/(1276:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1276:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1276:ℝ))^(k+1) / (k+1)) = (19874391398209:ℝ)/(25369659322360320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (19874391398209:ℝ)/(25369659322360320:ℝ) ≤ (783392127806:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1277:ℝ)/(1276:ℝ))
      = Real.log (1 + (1:ℝ)/(1276:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1276:ℝ))^(k+1) / (k+1) := hL
    _ = (19874391398209:ℝ)/(25369659322360320:ℝ) := hV
    _ ≤ (783392127806:ℝ)/1000000000000000 := hle

example : Real.log ((1279:ℝ)/(1278:ℝ)) ≤ (782166641364:ℝ)/1000000000000000 := by
  have hq : (1279:ℝ)/(1278:ℝ) = 1 + (1:ℝ)/(1278:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1278:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1278:ℝ))^(k+1) / (k+1)) = (26665735002887:ℝ)/(34092140463103680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (26665735002887:ℝ)/(34092140463103680:ℝ) ≤ (782166641364:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1279:ℝ)/(1278:ℝ))
      = Real.log (1 + (1:ℝ)/(1278:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1278:ℝ))^(k+1) / (k+1) := hL
    _ = (26665735002887:ℝ)/(34092140463103680:ℝ) := hV
    _ ≤ (782166641364:ℝ)/1000000000000000 := hle

example : Real.log ((1283:ℝ)/(1282:ℝ)) ≤ (779727135023:ℝ)/1000000000000000 := by
  have hq : (1283:ℝ)/(1282:ℝ) = 1 + (1:ℝ)/(1282:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1282:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1282:ℝ))^(k+1) / (k+1)) = (81003545616391:ℝ)/(103887041989632960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (81003545616391:ℝ)/(103887041989632960:ℝ) ≤ (779727135023:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1283:ℝ)/(1282:ℝ))
      = Real.log (1 + (1:ℝ)/(1282:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1282:ℝ))^(k+1) / (k+1) := hL
    _ = (81003545616391:ℝ)/(103887041989632960:ℝ) := hV
    _ ≤ (779727135023:ℝ)/1000000000000000 := hle

example : Real.log ((1289:ℝ)/(1288:ℝ)) ≤ (776096274890:ℝ)/1000000000000000 := by
  have hq : (1289:ℝ)/(1288:ℝ) = 1 + (1:ℝ)/(1288:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1288:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1288:ℝ))^(k+1) / (k+1)) = (41265410817893:ℝ)/(53170479170027520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (41265410817893:ℝ)/(53170479170027520:ℝ) ≤ (776096274890:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1289:ℝ)/(1288:ℝ))
      = Real.log (1 + (1:ℝ)/(1288:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1288:ℝ))^(k+1) / (k+1) := hL
    _ = (41265410817893:ℝ)/(53170479170027520:ℝ) := hV
    _ ≤ (776096274890:ℝ)/1000000000000000 := hle

example : Real.log ((1297:ℝ)/(1296:ℝ)) ≤ (771307404225:ℝ)/1000000000000000 := by
  have hq : (1297:ℝ)/(1296:ℝ) = 1 + (1:ℝ)/(1296:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1296:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1296:ℝ))^(k+1) / (k+1)) = (14100110379181:ℝ)/(18280792200314880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (14100110379181:ℝ)/(18280792200314880:ℝ) ≤ (771307404225:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1297:ℝ)/(1296:ℝ))
      = Real.log (1 + (1:ℝ)/(1296:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1296:ℝ))^(k+1) / (k+1) := hL
    _ = (14100110379181:ℝ)/(18280792200314880:ℝ) := hV
    _ ≤ (771307404225:ℝ)/1000000000000000 := hle

example : Real.log ((1303:ℝ)/(1302:ℝ)) ≤ (767754356332:ℝ)/1000000000000000 := by
  have hq : (1303:ℝ)/(1302:ℝ) = 1 + (1:ℝ)/(1302:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1302:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1302:ℝ))^(k+1) / (k+1)) = (28726135885547:ℝ)/(37415790153040320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (28726135885547:ℝ)/(37415790153040320:ℝ) ≤ (767754356332:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1303:ℝ)/(1302:ℝ))
      = Real.log (1 + (1:ℝ)/(1302:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1302:ℝ))^(k+1) / (k+1) := hL
    _ = (28726135885547:ℝ)/(37415790153040320:ℝ) := hV
    _ ≤ (767754356332:ℝ)/1000000000000000 := hle

example : Real.log ((1307:ℝ)/(1306:ℝ)) ≤ (765403787847:ℝ)/1000000000000000 := by
  have hq : (1307:ℝ)/(1306:ℝ) = 1 + (1:ℝ)/(1306:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1306:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1306:ℝ))^(k+1) / (k+1)) = (87242428572211:ℝ)/(113982227364953280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (87242428572211:ℝ)/(113982227364953280:ℝ) ≤ (765403787847:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1307:ℝ)/(1306:ℝ))
      = Real.log (1 + (1:ℝ)/(1306:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1306:ℝ))^(k+1) / (k+1) := hL
    _ = (87242428572211:ℝ)/(113982227364953280:ℝ) := hV
    _ ≤ (765403787847:ℝ)/1000000000000000 := hle

example : Real.log ((1319:ℝ)/(1318:ℝ)) ≤ (758437654864:ℝ)/1000000000000000 := by
  have hq : (1319:ℝ)/(1318:ℝ) = 1 + (1:ℝ)/(1318:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1318:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1318:ℝ))^(k+1) / (k+1)) = (90493668161161:ℝ)/(119315895751007040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (90493668161161:ℝ)/(119315895751007040:ℝ) ≤ (758437654864:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1319:ℝ)/(1318:ℝ))
      = Real.log (1 + (1:ℝ)/(1318:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1318:ℝ))^(k+1) / (k+1) := hL
    _ = (90493668161161:ℝ)/(119315895751007040:ℝ) := hV
    _ ≤ (758437654864:ℝ)/1000000000000000 := hle

example : Real.log ((1327:ℝ)/(1326:ℝ)) ≤ (753863586401:ℝ)/1000000000000000 := by
  have hq : (1327:ℝ)/(1326:ℝ) = 1 + (1:ℝ)/(1326:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1326:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1326:ℝ))^(k+1) / (k+1)) = (30903693409487:ℝ)/(40993747366253760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (30903693409487:ℝ)/(40993747366253760:ℝ) ≤ (753863586401:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1327:ℝ)/(1326:ℝ))
      = Real.log (1 + (1:ℝ)/(1326:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1326:ℝ))^(k+1) / (k+1) := hL
    _ = (30903693409487:ℝ)/(40993747366253760:ℝ) := hV
    _ ≤ (753863586401:ℝ)/1000000000000000 := hle

example : Real.log ((1367:ℝ)/(1366:ℝ)) ≤ (731796593216:ℝ)/1000000000000000 := by
  have hq : (1367:ℝ)/(1366:ℝ) = 1 + (1:ℝ)/(1366:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1366:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1366:ℝ))^(k+1) / (k+1)) = (104415539028961:ℝ)/(142683827715497280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (104415539028961:ℝ)/(142683827715497280:ℝ) ≤ (731796593216:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1367:ℝ)/(1366:ℝ))
      = Real.log (1 + (1:ℝ)/(1366:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1366:ℝ))^(k+1) / (k+1) := hL
    _ = (104415539028961:ℝ)/(142683827715497280:ℝ) := hV
    _ ≤ (731796593216:ℝ)/1000000000000000 := hle

example : Real.log ((1373:ℝ)/(1372:ℝ)) ≤ (728597482142:ℝ)/1000000000000000 := by
  have hq : (1373:ℝ)/(1372:ℝ) = 1 + (1:ℝ)/(1372:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1372:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1372:ℝ))^(k+1) / (k+1)) = (26565591263629:ℝ)/(36461272396362240:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (26565591263629:ℝ)/(36461272396362240:ℝ) ≤ (728597482142:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1373:ℝ)/(1372:ℝ))
      = Real.log (1 + (1:ℝ)/(1372:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1372:ℝ))^(k+1) / (k+1) := hL
    _ = (26565591263629:ℝ)/(36461272396362240:ℝ) := hV
    _ ≤ (728597482142:ℝ)/1000000000000000 := hle

example : Real.log ((1399:ℝ)/(1398:ℝ)) ≤ (715051871727:ℝ)/1000000000000000 := by
  have hq : (1399:ℝ)/(1398:ℝ) = 1 + (1:ℝ)/(1398:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1398:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1398:ℝ))^(k+1) / (k+1)) = (38183295179387:ℝ)/(53399336033119680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (38183295179387:ℝ)/(53399336033119680:ℝ) ≤ (715051871727:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1399:ℝ)/(1398:ℝ))
      = Real.log (1 + (1:ℝ)/(1398:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1398:ℝ))^(k+1) / (k+1) := hL
    _ = (38183295179387:ℝ)/(53399336033119680:ℝ) := hV
    _ ≤ (715051871727:ℝ)/1000000000000000 := hle

example : Real.log ((1409:ℝ)/(1408:ℝ)) ≤ (709975180694:ℝ)/1000000000000000 := by
  have hq : (1409:ℝ)/(1408:ℝ) = 1 + (1:ℝ)/(1408:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1408:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1408:ℝ))^(k+1) / (k+1)) = (58931527756643:ℝ)/(83005053358571520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (58931527756643:ℝ)/(83005053358571520:ℝ) ≤ (709975180694:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1409:ℝ)/(1408:ℝ))
      = Real.log (1 + (1:ℝ)/(1408:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1408:ℝ))^(k+1) / (k+1) := hL
    _ = (58931527756643:ℝ)/(83005053358571520:ℝ) := hV
    _ ≤ (709975180694:ℝ)/1000000000000000 := hle

example : Real.log ((1423:ℝ)/(1422:ℝ)) ≤ (702987726668:ℝ)/1000000000000000 := by
  have hq : (1423:ℝ)/(1422:ℝ) = 1 + (1:ℝ)/(1422:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1422:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1422:ℝ))^(k+1) / (k+1)) = (40873866750047:ℝ)/(58143073057456320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (40873866750047:ℝ)/(58143073057456320:ℝ) ≤ (702987726668:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1423:ℝ)/(1422:ℝ))
      = Real.log (1 + (1:ℝ)/(1422:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1422:ℝ))^(k+1) / (k+1) := hL
    _ = (40873866750047:ℝ)/(58143073057456320:ℝ) := hV
    _ ≤ (702987726668:ℝ)/1000000000000000 := hle

example : Real.log ((1427:ℝ)/(1426:ℝ)) ≤ (701016502597:ℝ)/1000000000000000 := by
  have hq : (1427:ℝ)/(1426:ℝ) = 1 + (1:ℝ)/(1426:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1426:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1426:ℝ))^(k+1) / (k+1)) = (124007263549711:ℝ)/(176896354209401280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (124007263549711:ℝ)/(176896354209401280:ℝ) ≤ (701016502597:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1427:ℝ)/(1426:ℝ))
      = Real.log (1 + (1:ℝ)/(1426:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1426:ℝ))^(k+1) / (k+1) := hL
    _ = (124007263549711:ℝ)/(176896354209401280:ℝ) := hV
    _ ≤ (701016502597:ℝ)/1000000000000000 := hle

example : Real.log ((1429:ℝ)/(1428:ℝ)) ≤ (700035030339:ℝ)/1000000000000000 := by
  have hq : (1429:ℝ)/(1428:ℝ) = 1 + (1:ℝ)/(1428:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1428:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1428:ℝ))^(k+1) / (k+1)) = (2598010054907:ℝ)/(3711257211876480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2598010054907:ℝ)/(3711257211876480:ℝ) ≤ (700035030339:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1429:ℝ)/(1428:ℝ))
      = Real.log (1 + (1:ℝ)/(1428:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1428:ℝ))^(k+1) / (k+1) := hL
    _ = (2598010054907:ℝ)/(3711257211876480:ℝ) := hV
    _ ≤ (700035030339:ℝ)/1000000000000000 := hle

example : Real.log ((1433:ℝ)/(1432:ℝ)) ≤ (698080307582:ℝ)/1000000000000000 := by
  have hq : (1433:ℝ)/(1432:ℝ) = 1 + (1:ℝ)/(1432:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1432:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1432:ℝ))^(k+1) / (k+1)) = (63053868386633:ℝ)/(90324662795796480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (63053868386633:ℝ)/(90324662795796480:ℝ) ≤ (698080307582:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1433:ℝ)/(1432:ℝ))
      = Real.log (1 + (1:ℝ)/(1432:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1432:ℝ))^(k+1) / (k+1) := hL
    _ = (63053868386633:ℝ)/(90324662795796480:ℝ) := hV
    _ ≤ (698080307582:ℝ)/1000000000000000 := hle

example : Real.log ((1439:ℝ)/(1438:ℝ)) ≤ (695168606377:ℝ)/1000000000000000 := by
  have hq : (1439:ℝ)/(1438:ℝ) = 1 + (1:ℝ)/(1438:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1438:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1438:ℝ))^(k+1) / (k+1)) = (128234781522661:ℝ)/(184465725791615040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (128234781522661:ℝ)/(184465725791615040:ℝ) ≤ (695168606377:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1439:ℝ)/(1438:ℝ))
      = Real.log (1 + (1:ℝ)/(1438:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1438:ℝ))^(k+1) / (k+1) := hL
    _ = (128234781522661:ℝ)/(184465725791615040:ℝ) := hV
    _ ≤ (695168606377:ℝ)/1000000000000000 := hle

example : Real.log ((1447:ℝ)/(1446:ℝ)) ≤ (691323912775:ℝ)/1000000000000000 := by
  have hq : (1447:ℝ)/(1446:ℝ) = 1 + (1:ℝ)/(1446:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1446:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1446:ℝ))^(k+1) / (k+1)) = (43704186833987:ℝ)/(63218103737549760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (43704186833987:ℝ)/(63218103737549760:ℝ) ≤ (691323912775:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1447:ℝ)/(1446:ℝ))
      = Real.log (1 + (1:ℝ)/(1446:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1446:ℝ))^(k+1) / (k+1) := hL
    _ = (43704186833987:ℝ)/(63218103737549760:ℝ) := hV
    _ ≤ (691323912775:ℝ)/1000000000000000 := hle

example : Real.log ((1453:ℝ)/(1452:ℝ)) ≤ (688468185543:ℝ)/1000000000000000 := by
  have hq : (1453:ℝ)/(1452:ℝ) = 1 + (1:ℝ)/(1452:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1452:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1452:ℝ))^(k+1) / (k+1)) = (11108539575293:ℝ)/(16135153095790080:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (11108539575293:ℝ)/(16135153095790080:ℝ) ≤ (688468185543:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1453:ℝ)/(1452:ℝ))
      = Real.log (1 + (1:ℝ)/(1452:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1452:ℝ))^(k+1) / (k+1) := hL
    _ = (11108539575293:ℝ)/(16135153095790080:ℝ) := hV
    _ ≤ (688468185543:ℝ)/1000000000000000 := hle

example : Real.log ((1459:ℝ)/(1458:ℝ)) ≤ (685635954184:ℝ)/1000000000000000 := by
  have hq : (1459:ℝ)/(1458:ℝ) = 1 + (1:ℝ)/(1458:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1458:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1458:ℝ))^(k+1) / (k+1)) = (45173236099637:ℝ)/(65885162270287680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (45173236099637:ℝ)/(65885162270287680:ℝ) ≤ (685635954184:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1459:ℝ)/(1458:ℝ))
      = Real.log (1 + (1:ℝ)/(1458:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1458:ℝ))^(k+1) / (k+1) := hL
    _ = (45173236099637:ℝ)/(65885162270287680:ℝ) := hV
    _ ≤ (685635954184:ℝ)/1000000000000000 := hle

example : Real.log ((1483:ℝ)/(1482:ℝ)) ≤ (674536281901:ℝ)/1000000000000000 := by
  have hq : (1483:ℝ)/(1482:ℝ) = 1 + (1:ℝ)/(1482:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1482:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1482:ℝ))^(k+1) / (k+1)) = (48222123686297:ℝ)/(71489295654304320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (48222123686297:ℝ)/(71489295654304320:ℝ) ≤ (674536281901:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1483:ℝ)/(1482:ℝ))
      = Real.log (1 + (1:ℝ)/(1482:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1482:ℝ))^(k+1) / (k+1) := hL
    _ = (48222123686297:ℝ)/(71489295654304320:ℝ) := hV
    _ ≤ (674536281901:ℝ)/1000000000000000 := hle

example : Real.log ((1487:ℝ)/(1486:ℝ)) ≤ (672721182452:ℝ)/1000000000000000 := by
  have hq : (1487:ℝ)/(1486:ℝ) = 1 + (1:ℝ)/(1486:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1486:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1486:ℝ))^(k+1) / (k+1)) = (146234688614461:ℝ)/(217377856427465280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (146234688614461:ℝ)/(217377856427465280:ℝ) ≤ (672721182452:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1487:ℝ)/(1486:ℝ))
      = Real.log (1 + (1:ℝ)/(1486:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1486:ℝ))^(k+1) / (k+1) := hL
    _ = (146234688614461:ℝ)/(217377856427465280:ℝ) := hV
    _ ≤ (672721182452:ℝ)/1000000000000000 := hle

example : Real.log ((1489:ℝ)/(1488:ℝ)) ≤ (671817290973:ℝ)/1000000000000000 := by
  have hq : (1489:ℝ)/(1488:ℝ) = 1 + (1:ℝ)/(1488:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1488:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1488:ℝ))^(k+1) / (k+1)) = (24503935336381:ℝ)/(36474106376355840:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (24503935336381:ℝ)/(36474106376355840:ℝ) ≤ (671817290973:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1489:ℝ)/(1488:ℝ))
      = Real.log (1 + (1:ℝ)/(1488:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1488:ℝ))^(k+1) / (k+1) := hL
    _ = (24503935336381:ℝ)/(36474106376355840:ℝ) := hV
    _ ≤ (671817290973:ℝ)/1000000000000000 := hle

example : Real.log ((1493:ℝ)/(1492:ℝ)) ≤ (670016775486:ℝ)/1000000000000000 := by
  have hq : (1493:ℝ)/(1492:ℝ) = 1 + (1:ℝ)/(1492:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1492:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1492:ℝ))^(k+1) / (k+1)) = (9288189431251:ℝ)/(13862622207538560:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (9288189431251:ℝ)/(13862622207538560:ℝ) ≤ (670016775486:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1493:ℝ)/(1492:ℝ))
      = Real.log (1 + (1:ℝ)/(1492:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1492:ℝ))^(k+1) / (k+1) := hL
    _ = (9288189431251:ℝ)/(13862622207538560:ℝ) := hV
    _ ≤ (670016775486:ℝ)/1000000000000000 := hle

example : Real.log ((1499:ℝ)/(1498:ℝ)) ≤ (667334025434:ℝ)/1000000000000000 := by
  have hq : (1499:ℝ)/(1498:ℝ) = 1 + (1:ℝ)/(1498:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1498:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1498:ℝ))^(k+1) / (k+1)) = (151016218219411:ℝ)/(226297794603599040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (151016218219411:ℝ)/(226297794603599040:ℝ) ≤ (667334025434:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1499:ℝ)/(1498:ℝ))
      = Real.log (1 + (1:ℝ)/(1498:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1498:ℝ))^(k+1) / (k+1) := hL
    _ = (151016218219411:ℝ)/(226297794603599040:ℝ) := hV
    _ ≤ (667334025434:ℝ)/1000000000000000 := hle

example : Real.log ((1523:ℝ)/(1522:ℝ)) ≤ (656814473532:ℝ)/1000000000000000 := by
  have hq : (1523:ℝ)/(1522:ℝ) = 1 + (1:ℝ)/(1522:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1522:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1522:ℝ))^(k+1) / (k+1)) = (160930081491391:ℝ)/(245016040262208960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (160930081491391:ℝ)/(245016040262208960:ℝ) ≤ (656814473532:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1523:ℝ)/(1522:ℝ))
      = Real.log (1 + (1:ℝ)/(1522:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1522:ℝ))^(k+1) / (k+1) := hL
    _ = (160930081491391:ℝ)/(245016040262208960:ℝ) := hV
    _ ≤ (656814473532:ℝ)/1000000000000000 := hle

example : Real.log ((1543:ℝ)/(1542:ℝ)) ≤ (648298239888:ℝ)/1000000000000000 := by
  have hq : (1543:ℝ)/(1542:ℝ) = 1 + (1:ℝ)/(1542:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1542:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1542:ℝ))^(k+1) / (k+1)) = (56519291758547:ℝ)/(87181004484112320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (56519291758547:ℝ)/(87181004484112320:ℝ) ≤ (648298239888:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1543:ℝ)/(1542:ℝ))
      = Real.log (1 + (1:ℝ)/(1542:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1542:ℝ))^(k+1) / (k+1) := hL
    _ = (56519291758547:ℝ)/(87181004484112320:ℝ) := hV
    _ ≤ (648298239888:ℝ)/1000000000000000 := hle

example : Real.log ((1549:ℝ)/(1548:ℝ)) ≤ (645786267198:ℝ)/1000000000000000 := by
  have hq : (1549:ℝ)/(1548:ℝ) = 1 + (1:ℝ)/(1548:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1548:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1548:ℝ))^(k+1) / (k+1)) = (14351047298753:ℝ)/(22222595969809920:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (14351047298753:ℝ)/(22222595969809920:ℝ) ≤ (645786267198:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1549:ℝ)/(1548:ℝ))
      = Real.log (1 + (1:ℝ)/(1548:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1548:ℝ))^(k+1) / (k+1) := hL
    _ = (14351047298753:ℝ)/(22222595969809920:ℝ) := hV
    _ ≤ (645786267198:ℝ)/1000000000000000 := hle

example : Real.log ((1553:ℝ)/(1552:ℝ)) ≤ (644122405525:ℝ)/1000000000000000 := by
  have hq : (1553:ℝ)/(1552:ℝ) = 1 + (1:ℝ)/(1552:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1552:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1552:ℝ))^(k+1) / (k+1)) = (86999799117383:ℝ)/(135067183459860480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (86999799117383:ℝ)/(135067183459860480:ℝ) ≤ (644122405525:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1553:ℝ)/(1552:ℝ))
      = Real.log (1 + (1:ℝ)/(1552:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1552:ℝ))^(k+1) / (k+1) := hL
    _ = (86999799117383:ℝ)/(135067183459860480:ℝ) := hV
    _ ≤ (644122405525:ℝ)/1000000000000000 := hle

example : Real.log ((1559:ℝ)/(1558:ℝ)) ≤ (641642627084:ℝ)/1000000000000000 := by
  have hq : (1559:ℝ)/(1558:ℝ) = 1 + (1:ℝ)/(1558:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1558:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1558:ℝ))^(k+1) / (k+1)) = (176706176420161:ℝ)/(275396566502303040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (176706176420161:ℝ)/(275396566502303040:ℝ) ≤ (641642627084:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1559:ℝ)/(1558:ℝ))
      = Real.log (1 + (1:ℝ)/(1558:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1558:ℝ))^(k+1) / (k+1) := hL
    _ = (176706176420161:ℝ)/(275396566502303040:ℝ) := hV
    _ ≤ (641642627084:ℝ)/1000000000000000 := hle

example : Real.log ((1567:ℝ)/(1566:ℝ)) ≤ (638365805274:ℝ)/1000000000000000 := by
  have hq : (1567:ℝ)/(1566:ℝ) = 1 + (1:ℝ)/(1566:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1566:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1566:ℝ))^(k+1) / (k+1)) = (60121305730487:ℝ)/(94180022228525760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (60121305730487:ℝ)/(94180022228525760:ℝ) ≤ (638365805274:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1567:ℝ)/(1566:ℝ))
      = Real.log (1 + (1:ℝ)/(1566:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1566:ℝ))^(k+1) / (k+1) := hL
    _ = (60121305730487:ℝ)/(94180022228525760:ℝ) := hV
    _ ≤ (638365805274:ℝ)/1000000000000000 := hle

example : Real.log ((1579:ℝ)/(1578:ℝ)) ≤ (633512849824:ℝ)/1000000000000000 := by
  have hq : (1579:ℝ)/(1578:ℝ) = 1 + (1:ℝ)/(1578:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1578:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1578:ℝ))^(k+1) / (k+1)) = (61985544804137:ℝ)/(97844179200943680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (61985544804137:ℝ)/(97844179200943680:ℝ) ≤ (633512849824:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1579:ℝ)/(1578:ℝ))
      = Real.log (1 + (1:ℝ)/(1578:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1578:ℝ))^(k+1) / (k+1) := hL
    _ = (61985544804137:ℝ)/(97844179200943680:ℝ) := hV
    _ ≤ (633512849824:ℝ)/1000000000000000 := hle

example : Real.log ((1583:ℝ)/(1582:ℝ)) ≤ (631911553414:ℝ)/1000000000000000 := by
  have hq : (1583:ℝ)/(1582:ℝ) = 1 + (1:ℝ)/(1582:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1582:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1582:ℝ))^(k+1) / (k+1)) = (187849457980141:ℝ)/(297271757361552960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (187849457980141:ℝ)/(297271757361552960:ℝ) ≤ (631911553414:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1583:ℝ)/(1582:ℝ))
      = Real.log (1 + (1:ℝ)/(1582:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1582:ℝ))^(k+1) / (k+1) := hL
    _ = (187849457980141:ℝ)/(297271757361552960:ℝ) := hV
    _ ≤ (631911553414:ℝ)/1000000000000000 := hle

example : Real.log ((1597:ℝ)/(1596:ℝ)) ≤ (626370205260:ℝ)/1000000000000000 := by
  have hq : (1597:ℝ)/(1596:ℝ) = 1 + (1:ℝ)/(1596:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1596:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1596:ℝ))^(k+1) / (k+1)) = (16215693802403:ℝ)/(25888354309117440:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (16215693802403:ℝ)/(25888354309117440:ℝ) ≤ (626370205260:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1597:ℝ)/(1596:ℝ))
      = Real.log (1 + (1:ℝ)/(1596:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1596:ℝ))^(k+1) / (k+1) := hL
    _ = (16215693802403:ℝ)/(25888354309117440:ℝ) := hV
    _ ≤ (626370205260:ℝ)/1000000000000000 := hle

example : Real.log ((1607:ℝ)/(1606:ℝ)) ≤ (622471230807:ℝ)/1000000000000000 := by
  have hq : (1607:ℝ)/(1606:ℝ) = 1 + (1:ℝ)/(1606:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1606:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1606:ℝ))^(k+1) / (k+1)) = (199511642295961:ℝ)/(320515442999273280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (199511642295961:ℝ)/(320515442999273280:ℝ) ≤ (622471230807:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1607:ℝ)/(1606:ℝ))
      = Real.log (1 + (1:ℝ)/(1606:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1606:ℝ))^(k+1) / (k+1) := hL
    _ = (199511642295961:ℝ)/(320515442999273280:ℝ) := hV
    _ ≤ (622471230807:ℝ)/1000000000000000 := hle

example : Real.log ((1609:ℝ)/(1608:ℝ)) ≤ (621697253473:ℝ)/1000000000000000 := by
  have hq : (1609:ℝ)/(1608:ℝ) = 1 + (1:ℝ)/(1608:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1608:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1608:ℝ))^(k+1) / (k+1)) = (33417901542631:ℝ)/(53752692900003840:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (33417901542631:ℝ)/(53752692900003840:ℝ) ≤ (621697253473:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1609:ℝ)/(1608:ℝ))
      = Real.log (1 + (1:ℝ)/(1608:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1608:ℝ))^(k+1) / (k+1) := hL
    _ = (33417901542631:ℝ)/(53752692900003840:ℝ) := hV
    _ ≤ (621697253473:ℝ)/1000000000000000 := hle

example : Real.log ((1613:ℝ)/(1612:ℝ)) ≤ (620155058637:ℝ)/1000000000000000 := by
  have hq : (1613:ℝ)/(1612:ℝ) = 1 + (1:ℝ)/(1612:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1612:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1612:ℝ))^(k+1) / (k+1)) = (50627530194379:ℝ)/(81636889822026240:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (50627530194379:ℝ)/(81636889822026240:ℝ) ≤ (620155058637:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1613:ℝ)/(1612:ℝ))
      = Real.log (1 + (1:ℝ)/(1612:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1612:ℝ))^(k+1) / (k+1) := hL
    _ = (50627530194379:ℝ)/(81636889822026240:ℝ) := hV
    _ ≤ (620155058637:ℝ)/1000000000000000 := hle

example : Real.log ((1619:ℝ)/(1618:ℝ)) ≤ (617856059200:ℝ)/1000000000000000 := by
  have hq : (1619:ℝ)/(1618:ℝ) = 1 + (1:ℝ)/(1618:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1618:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1618:ℝ))^(k+1) / (k+1)) = (205542271244911:ℝ)/(332670155426927040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (205542271244911:ℝ)/(332670155426927040:ℝ) ≤ (617856059200:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1619:ℝ)/(1618:ℝ))
      = Real.log (1 + (1:ℝ)/(1618:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1618:ℝ))^(k+1) / (k+1) := hL
    _ = (205542271244911:ℝ)/(332670155426927040:ℝ) := hV
    _ ≤ (617856059200:ℝ)/1000000000000000 := hle

example : Real.log ((1627:ℝ)/(1626:ℝ)) ≤ (614817111283:ℝ)/1000000000000000 := by
  have hq : (1627:ℝ)/(1626:ℝ) = 1 + (1:ℝ)/(1626:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1626:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1626:ℝ))^(k+1) / (k+1)) = (69879317130737:ℝ)/(113658705732893760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (69879317130737:ℝ)/(113658705732893760:ℝ) ≤ (614817111283:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1627:ℝ)/(1626:ℝ))
      = Real.log (1 + (1:ℝ)/(1626:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1626:ℝ))^(k+1) / (k+1) := hL
    _ = (69879317130737:ℝ)/(113658705732893760:ℝ) := hV
    _ ≤ (614817111283:ℝ)/1000000000000000 := hle

example : Real.log ((1637:ℝ)/(1636:ℝ)) ≤ (611060208444:ℝ)/1000000000000000 := by
  have hq : (1637:ℝ)/(1636:ℝ) = 1 + (1:ℝ)/(1636:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1636:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1636:ℝ))^(k+1) / (k+1)) = (26855408835167:ℝ)/(43948875191228160:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (26855408835167:ℝ)/(43948875191228160:ℝ) ≤ (611060208444:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1637:ℝ)/(1636:ℝ))
      = Real.log (1 + (1:ℝ)/(1636:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1636:ℝ))^(k+1) / (k+1) := hL
    _ = (26855408835167:ℝ)/(43948875191228160:ℝ) := hV
    _ ≤ (611060208444:ℝ)/1000000000000000 := hle

example : Real.log ((1657:ℝ)/(1656:ℝ)) ≤ (603682481359:ℝ)/1000000000000000 := by
  have hq : (1657:ℝ)/(1656:ℝ) = 1 + (1:ℝ)/(1656:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1656:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1656:ℝ))^(k+1) / (k+1)) = (37590684981931:ℝ)/(62268967781498880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (37590684981931:ℝ)/(62268967781498880:ℝ) ≤ (603682481359:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1657:ℝ)/(1656:ℝ))
      = Real.log (1 + (1:ℝ)/(1656:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1656:ℝ))^(k+1) / (k+1) := hL
    _ = (37590684981931:ℝ)/(62268967781498880:ℝ) := hV
    _ ≤ (603682481359:ℝ)/1000000000000000 := hle

example : Real.log ((1663:ℝ)/(1662:ℝ)) ≤ (601503777536:ℝ)/1000000000000000 := by
  have hq : (1663:ℝ)/(1662:ℝ) = 1 + (1:ℝ)/(1662:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1662:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1662:ℝ))^(k+1) / (k+1)) = (76276974111047:ℝ)/(126810465636208320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (76276974111047:ℝ)/(126810465636208320:ℝ) ≤ (601503777536:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1663:ℝ)/(1662:ℝ))
      = Real.log (1 + (1:ℝ)/(1662:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1662:ℝ))^(k+1) / (k+1) := hL
    _ = (76276974111047:ℝ)/(126810465636208320:ℝ) := hV
    _ ≤ (601503777536:ℝ)/1000000000000000 := hle

example : Real.log ((1667:ℝ)/(1666:ℝ)) ≤ (600060024008:ℝ)/1000000000000000 := by
  have hq : (1667:ℝ)/(1666:ℝ) = 1 + (1:ℝ)/(1666:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1666:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1666:ℝ))^(k+1) / (k+1)) = (231041999872711:ℝ)/(385031481234617280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (231041999872711:ℝ)/(385031481234617280:ℝ) ≤ (600060024008:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1667:ℝ)/(1666:ℝ))
      = Real.log (1 + (1:ℝ)/(1666:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1666:ℝ))^(k+1) / (k+1) := hL
    _ = (231041999872711:ℝ)/(385031481234617280:ℝ) := hV
    _ ≤ (600060024008:ℝ)/1000000000000000 := hle

example : Real.log ((1669:ℝ)/(1668:ℝ)) ≤ (599340743145:ℝ)/1000000000000000 := by
  have hq : (1669:ℝ)/(1668:ℝ) = 1 + (1:ℝ)/(1668:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1668:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1668:ℝ))^(k+1) / (k+1)) = (9673063672939:ℝ)/(16139506255176960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (9673063672939:ℝ)/(16139506255176960:ℝ) ≤ (599340743145:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1669:ℝ)/(1668:ℝ))
      = Real.log (1 + (1:ℝ)/(1668:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1668:ℝ))^(k+1) / (k+1) := hL
    _ = (9673063672939:ℝ)/(16139506255176960:ℝ) := hV
    _ ≤ (599340743145:ℝ)/1000000000000000 := hle

example : Real.log ((1693:ℝ)/(1692:ℝ)) ≤ (590841966968:ℝ)/1000000000000000 := by
  have hq : (1693:ℝ)/(1692:ℝ) = 1 + (1:ℝ)/(1692:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1692:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1692:ℝ))^(k+1) / (k+1)) = (20483923133543:ℝ)/(34669038894958080:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (20483923133543:ℝ)/(34669038894958080:ℝ) ≤ (590841966968:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1693:ℝ)/(1692:ℝ))
      = Real.log (1 + (1:ℝ)/(1692:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1692:ℝ))^(k+1) / (k+1) := hL
    _ = (20483923133543:ℝ)/(34669038894958080:ℝ) := hV
    _ ≤ (590841966968:ℝ)/1000000000000000 := hle

example : Real.log ((1697:ℝ)/(1696:ℝ)) ≤ (589448882379:ℝ)/1000000000000000 := by
  have hq : (1697:ℝ)/(1696:ℝ) = 1 + (1:ℝ)/(1696:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1696:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1696:ℝ))^(k+1) / (k+1)) = (124069961440043:ℝ)/(210484683488624640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (124069961440043:ℝ)/(210484683488624640:ℝ) ≤ (589448882379:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1697:ℝ)/(1696:ℝ))
      = Real.log (1 + (1:ℝ)/(1696:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1696:ℝ))^(k+1) / (k+1) := hL
    _ = (124069961440043:ℝ)/(210484683488624640:ℝ) := hV
    _ ≤ (589448882379:ℝ)/1000000000000000 := hle

example : Real.log ((1699:ℝ)/(1698:ℝ)) ≤ (588754800641:ℝ)/1000000000000000 := by
  have hq : (1699:ℝ)/(1698:ℝ) = 1 + (1:ℝ)/(1698:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1698:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1698:ℝ))^(k+1) / (k+1)) = (83104184260637:ℝ)/(141152452889359680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (83104184260637:ℝ)/(141152452889359680:ℝ) ≤ (588754800641:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1699:ℝ)/(1698:ℝ))
      = Real.log (1 + (1:ℝ)/(1698:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1698:ℝ))^(k+1) / (k+1) := hL
    _ = (83104184260637:ℝ)/(141152452889359680:ℝ) := hV
    _ ≤ (588754800641:ℝ)/1000000000000000 := hle

example : Real.log ((1709:ℝ)/(1708:ℝ)) ≤ (585308767077:ℝ)/1000000000000000 := by
  have hq : (1709:ℝ)/(1708:ℝ) = 1 + (1:ℝ)/(1708:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1708:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1708:ℝ))^(k+1) / (k+1)) = (63809541556759:ℝ)/(109018598637365760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (63809541556759:ℝ)/(109018598637365760:ℝ) ≤ (585308767077:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1709:ℝ)/(1708:ℝ))
      = Real.log (1 + (1:ℝ)/(1708:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1708:ℝ))^(k+1) / (k+1) := hL
    _ = (63809541556759:ℝ)/(109018598637365760:ℝ) := hV
    _ ≤ (585308767077:ℝ)/1000000000000000 := hle

example : Real.log ((1723:ℝ)/(1722:ℝ)) ≤ (580551540255:ℝ)/1000000000000000 := by
  have hq : (1723:ℝ)/(1722:ℝ) = 1 + (1:ℝ)/(1722:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1722:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1722:ℝ))^(k+1) / (k+1)) = (87903570791297:ℝ)/(151413896435296320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (87903570791297:ℝ)/(151413896435296320:ℝ) ≤ (580551540255:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1723:ℝ)/(1722:ℝ))
      = Real.log (1 + (1:ℝ)/(1722:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1722:ℝ))^(k+1) / (k+1) := hL
    _ = (87903570791297:ℝ)/(151413896435296320:ℝ) := hV
    _ ≤ (580551540255:ℝ)/1000000000000000 := hle

example : Real.log ((1733:ℝ)/(1732:ℝ)) ≤ (577200593227:ℝ)/1000000000000000 := by
  have hq : (1733:ℝ)/(1732:ℝ) = 1 + (1:ℝ)/(1732:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1732:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1732:ℝ))^(k+1) / (k+1)) = (33736301935877:ℝ)/(58448141481189120:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (33736301935877:ℝ)/(58448141481189120:ℝ) ≤ (577200593227:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1733:ℝ)/(1732:ℝ))
      = Real.log (1 + (1:ℝ)/(1732:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1732:ℝ))^(k+1) / (k+1) := hL
    _ = (33736301935877:ℝ)/(58448141481189120:ℝ) := hV
    _ ≤ (577200593227:ℝ)/1000000000000000 := hle

example : Real.log ((1747:ℝ)/(1746:ℝ)) ≤ (572573734511:ℝ)/1000000000000000 := by
  have hq : (1747:ℝ)/(1746:ℝ) = 1 + (1:ℝ)/(1746:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1746:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1746:ℝ))^(k+1) / (k+1)) = (92907894635237:ℝ)/(162263633547389760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (92907894635237:ℝ)/(162263633547389760:ℝ) ≤ (572573734511:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1747:ℝ)/(1746:ℝ))
      = Real.log (1 + (1:ℝ)/(1746:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1746:ℝ))^(k+1) / (k+1) := hL
    _ = (92907894635237:ℝ)/(162263633547389760:ℝ) := hV
    _ ≤ (572573734511:ℝ)/1000000000000000 := hle

example : Real.log ((1753:ℝ)/(1752:ℝ)) ≤ (570613424899:ℝ)/1000000000000000 := by
  have hq : (1753:ℝ)/(1752:ℝ) = 1 + (1:ℝ)/(1752:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1752:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1752:ℝ))^(k+1) / (k+1)) = (47095834716211:ℝ)/(82535448100700160:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (47095834716211:ℝ)/(82535448100700160:ℝ) ≤ (570613424899:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1753:ℝ)/(1752:ℝ))
      = Real.log (1 + (1:ℝ)/(1752:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1752:ℝ))^(k+1) / (k+1) := hL
    _ = (47095834716211:ℝ)/(82535448100700160:ℝ) := hV
    _ ≤ (570613424899:ℝ)/1000000000000000 := hle

example : Real.log ((1759:ℝ)/(1758:ℝ)) ≤ (568666492437:ℝ)/1000000000000000 := by
  have hq : (1759:ℝ)/(1758:ℝ) = 1 + (1:ℝ)/(1758:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1758:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1758:ℝ))^(k+1) / (k+1)) = (95488702620887:ℝ)/(167916879033727680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (95488702620887:ℝ)/(167916879033727680:ℝ) ≤ (568666492437:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1759:ℝ)/(1758:ℝ))
      = Real.log (1 + (1:ℝ)/(1758:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1758:ℝ))^(k+1) / (k+1) := hL
    _ = (95488702620887:ℝ)/(167916879033727680:ℝ) := hV
    _ ≤ (568666492437:ℝ)/1000000000000000 := hle

example : Real.log ((1777:ℝ)/(1776:ℝ)) ≤ (562904602537:ℝ)/1000000000000000 := by
  have hq : (1777:ℝ)/(1776:ℝ) = 1 + (1:ℝ)/(1776:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1776:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1776:ℝ))^(k+1) / (k+1)) = (49730131908181:ℝ)/(88345577002106880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (49730131908181:ℝ)/(88345577002106880:ℝ) ≤ (562904602537:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1777:ℝ)/(1776:ℝ))
      = Real.log (1 + (1:ℝ)/(1776:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1776:ℝ))^(k+1) / (k+1) := hL
    _ = (49730131908181:ℝ)/(88345577002106880:ℝ) := hV
    _ ≤ (562904602537:ℝ)/1000000000000000 := hle

example : Real.log ((1783:ℝ)/(1782:ℝ)) ≤ (561009832387:ℝ)/1000000000000000 := by
  have hq : (1783:ℝ)/(1782:ℝ) = 1 + (1:ℝ)/(1782:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1782:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1782:ℝ))^(k+1) / (k+1)) = (100811243407547:ℝ)/(179696036660944320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (100811243407547:ℝ)/(179696036660944320:ℝ) ≤ (561009832387:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1783:ℝ)/(1782:ℝ))
      = Real.log (1 + (1:ℝ)/(1782:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1782:ℝ))^(k+1) / (k+1) := hL
    _ = (100811243407547:ℝ)/(179696036660944320:ℝ) := hV
    _ ≤ (561009832387:ℝ)/1000000000000000 := hle

example : Real.log ((1787:ℝ)/(1786:ℝ)) ≤ (559753722985:ℝ)/1000000000000000 := by
  have hq : (1787:ℝ)/(1786:ℝ) = 1 + (1:ℝ)/(1786:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1786:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1786:ℝ))^(k+1) / (k+1)) = (305158532898211:ℝ)/(545165704788185280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (305158532898211:ℝ)/(545165704788185280:ℝ) ≤ (559753722985:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1787:ℝ)/(1786:ℝ))
      = Real.log (1 + (1:ℝ)/(1786:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1786:ℝ))^(k+1) / (k+1) := hL
    _ = (305158532898211:ℝ)/(545165704788185280:ℝ) := hV
    _ ≤ (559753722985:ℝ)/1000000000000000 := hle

example : Real.log ((1789:ℝ)/(1788:ℝ)) ≤ (559127775261:ℝ)/1000000000000000 := by
  have hq : (1789:ℝ)/(1788:ℝ) = 1 + (1:ℝ)/(1788:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1788:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1788:ℝ))^(k+1) / (k+1)) = (25543984841003:ℝ)/(45685415697937920:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (25543984841003:ℝ)/(45685415697937920:ℝ) ≤ (559127775261:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1789:ℝ)/(1788:ℝ))
      = Real.log (1 + (1:ℝ)/(1788:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1788:ℝ))^(k+1) / (k+1) := hL
    _ = (25543984841003:ℝ)/(45685415697937920:ℝ) := hV
    _ ≤ (559127775261:ℝ)/1000000000000000 := hle

example : Real.log ((1823:ℝ)/(1822:ℝ)) ≤ (548696858761:ℝ)/1000000000000000 := by
  have hq : (1823:ℝ)/(1822:ℝ) = 1 + (1:ℝ)/(1822:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1822:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1822:ℝ))^(k+1) / (k+1)) = (330518362015141:ℝ)/(602369699659728960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (330518362015141:ℝ)/(602369699659728960:ℝ) ≤ (548696858761:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1823:ℝ)/(1822:ℝ))
      = Real.log (1 + (1:ℝ)/(1822:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1822:ℝ))^(k+1) / (k+1) := hL
    _ = (330518362015141:ℝ)/(602369699659728960:ℝ) := hV
    _ ≤ (548696858761:ℝ)/1000000000000000 := hle

example : Real.log ((1847:ℝ)/(1846:ℝ)) ≤ (541565136444:ℝ)/1000000000000000 := by
  have hq : (1847:ℝ)/(1846:ℝ) = 1 + (1:ℝ)/(1846:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1846:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1846:ℝ))^(k+1) / (k+1)) = (348281524506961:ℝ)/(643101819284009280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (348281524506961:ℝ)/(643101819284009280:ℝ) ≤ (541565136444:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1847:ℝ)/(1846:ℝ))
      = Real.log (1 + (1:ℝ)/(1846:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1846:ℝ))^(k+1) / (k+1) := hL
    _ = (348281524506961:ℝ)/(643101819284009280:ℝ) := hV
    _ ≤ (541565136444:ℝ)/1000000000000000 := hle

example : Real.log ((1867:ℝ)/(1866:ℝ)) ≤ (535762134435:ℝ)/1000000000000000 := by
  have hq : (1867:ℝ)/(1866:ℝ) = 1 + (1:ℝ)/(1866:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1866:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1866:ℝ))^(k+1) / (k+1)) = (121207700811737:ℝ)/(226234168153565760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (121207700811737:ℝ)/(226234168153565760:ℝ) ≤ (535762134435:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1867:ℝ)/(1866:ℝ))
      = Real.log (1 + (1:ℝ)/(1866:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1866:ℝ))^(k+1) / (k+1) := hL
    _ = (121207700811737:ℝ)/(226234168153565760:ℝ) := hV
    _ ≤ (535762134435:ℝ)/1000000000000000 := hle

example : Real.log ((1873:ℝ)/(1872:ℝ)) ≤ (534045406553:ℝ)/1000000000000000 := by
  have hq : (1873:ℝ)/(1872:ℝ) = 1 + (1:ℝ)/(1872:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1872:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1872:ℝ))^(k+1) / (k+1)) = (61387141418461:ℝ)/(114947419574108160:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (61387141418461:ℝ)/(114947419574108160:ℝ) ≤ (534045406553:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1873:ℝ)/(1872:ℝ))
      = Real.log (1 + (1:ℝ)/(1872:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1872:ℝ))^(k+1) / (k+1) := hL
    _ = (61387141418461:ℝ)/(114947419574108160:ℝ) := hV
    _ ≤ (534045406553:ℝ)/1000000000000000 := hle

example : Real.log ((1877:ℝ)/(1876:ℝ)) ≤ (532907020340:ℝ)/1000000000000000 := by
  have hq : (1877:ℝ)/(1876:ℝ) = 1 + (1:ℝ)/(1876:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1876:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1876:ℝ))^(k+1) / (k+1)) = (23217576426271:ℝ)/(43567781132830080:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (23217576426271:ℝ)/(43567781132830080:ℝ) ≤ (532907020340:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1877:ℝ)/(1876:ℝ))
      = Real.log (1 + (1:ℝ)/(1876:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1876:ℝ))^(k+1) / (k+1) := hL
    _ = (23217576426271:ℝ)/(43567781132830080:ℝ) := hV
    _ ≤ (532907020340:ℝ)/1000000000000000 := hle

example : Real.log ((1879:ℝ)/(1878:ℝ)) ≤ (532339645259:ℝ)/1000000000000000 := by
  have hq : (1879:ℝ)/(1878:ℝ) = 1 + (1:ℝ)/(1878:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1878:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1878:ℝ))^(k+1) / (k+1)) = (124356001805387:ℝ)/(233602743874783680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (124356001805387:ℝ)/(233602743874783680:ℝ) ≤ (532339645259:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1879:ℝ)/(1878:ℝ))
      = Real.log (1 + (1:ℝ)/(1878:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1878:ℝ))^(k+1) / (k+1) := hL
    _ = (124356001805387:ℝ)/(233602743874783680:ℝ) := hV
    _ ≤ (532339645259:ℝ)/1000000000000000 := hle

example : Real.log ((1889:ℝ)/(1888:ℝ)) ≤ (529520796065:ℝ)/1000000000000000 := by
  have hq : (1889:ℝ)/(1888:ℝ) = 1 + (1:ℝ)/(1888:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1888:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1888:ℝ))^(k+1) / (k+1)) = (190539152791643:ℝ)/(359833181639147520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (190539152791643:ℝ)/(359833181639147520:ℝ) ≤ (529520796065:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1889:ℝ)/(1888:ℝ))
      = Real.log (1 + (1:ℝ)/(1888:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1888:ℝ))^(k+1) / (k+1) := hL
    _ = (190539152791643:ℝ)/(359833181639147520:ℝ) := hV
    _ ≤ (529520796065:ℝ)/1000000000000000 := hle

example : Real.log ((1907:ℝ)/(1906:ℝ)) ≤ (524521386273:ℝ)/1000000000000000 := by
  have hq : (1907:ℝ)/(1906:ℝ) = 1 + (1:ℝ)/(1906:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1906:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1906:ℝ))^(k+1) / (k+1)) = (395821095619711:ℝ)/(754632901497593280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (395821095619711:ℝ)/(754632901497593280:ℝ) ≤ (524521386273:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1907:ℝ)/(1906:ℝ))
      = Real.log (1 + (1:ℝ)/(1906:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1906:ℝ))^(k+1) / (k+1) := hL
    _ = (395821095619711:ℝ)/(754632901497593280:ℝ) := hV
    _ ≤ (524521386273:ℝ)/1000000000000000 := hle

example : Real.log ((1913:ℝ)/(1912:ℝ)) ≤ (522875828908:ℝ)/1000000000000000 := by
  have hq : (1913:ℝ)/(1912:ℝ) = 1 + (1:ℝ)/(1912:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1912:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1912:ℝ))^(k+1) / (k+1)) = (200414557805633:ℝ)/(383292833070612480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (200414557805633:ℝ)/(383292833070612480:ℝ) ≤ (522875828908:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1913:ℝ)/(1912:ℝ))
      = Real.log (1 + (1:ℝ)/(1912:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1912:ℝ))^(k+1) / (k+1) := hL
    _ = (200414557805633:ℝ)/(383292833070612480:ℝ) := hV
    _ ≤ (522875828908:ℝ)/1000000000000000 := hle

example : Real.log ((1933:ℝ)/(1932:ℝ)) ≤ (517464435869:ℝ)/1000000000000000 := by
  have hq : (1933:ℝ)/(1932:ℝ) = 1 + (1:ℝ)/(1932:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1932:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1932:ℝ))^(k+1) / (k+1)) = (34822193635793:ℝ)/(67293887699566080:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (34822193635793:ℝ)/(67293887699566080:ℝ) ≤ (517464435869:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1933:ℝ)/(1932:ℝ))
      = Real.log (1 + (1:ℝ)/(1932:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1932:ℝ))^(k+1) / (k+1) := hL
    _ = (34822193635793:ℝ)/(67293887699566080:ℝ) := hV
    _ ≤ (517464435869:ℝ)/1000000000000000 := hle

example : Real.log ((1949:ℝ)/(1948:ℝ)) ≤ (513215305082:ℝ)/1000000000000000 := by
  have hq : (1949:ℝ)/(1948:ℝ) = 1 + (1:ℝ)/(1948:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1948:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1948:ℝ))^(k+1) / (k+1)) = (107970627527509:ℝ)/(210380763119669760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (107970627527509:ℝ)/(210380763119669760:ℝ) ≤ (513215305082:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1949:ℝ)/(1948:ℝ))
      = Real.log (1 + (1:ℝ)/(1948:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1948:ℝ))^(k+1) / (k+1) := hL
    _ = (107970627527509:ℝ)/(210380763119669760:ℝ) := hV
    _ ≤ (513215305082:ℝ)/1000000000000000 := hle

example : Real.log ((1973:ℝ)/(1972:ℝ)) ≤ (506970860036:ℝ)/1000000000000000 := by
  have hq : (1973:ℝ)/(1972:ℝ) = 1 + (1:ℝ)/(1972:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1972:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1972:ℝ))^(k+1) / (k+1)) = (14173882456313:ℝ)/(27957982546265280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (14173882456313:ℝ)/(27957982546265280:ℝ) ≤ (506970860036:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1973:ℝ)/(1972:ℝ))
      = Real.log (1 + (1:ℝ)/(1972:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1972:ℝ))^(k+1) / (k+1) := hL
    _ = (14173882456313:ℝ)/(27957982546265280:ℝ) := hV
    _ ≤ (506970860036:ℝ)/1000000000000000 := hle

example : Real.log ((1979:ℝ)/(1978:ℝ)) ≤ (505433419910:ℝ)/1000000000000000 := by
  have hq : (1979:ℝ)/(1978:ℝ) = 1 + (1:ℝ)/(1978:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1978:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1978:ℝ))^(k+1) / (k+1)) = (459109887217411:ℝ)/(908348892522191040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (459109887217411:ℝ)/(908348892522191040:ℝ) ≤ (505433419910:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1979:ℝ)/(1978:ℝ))
      = Real.log (1 + (1:ℝ)/(1978:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1978:ℝ))^(k+1) / (k+1) := hL
    _ = (459109887217411:ℝ)/(908348892522191040:ℝ) := hV
    _ ≤ (505433419910:ℝ)/1000000000000000 := hle

example : Real.log ((1987:ℝ)/(1986:ℝ)) ≤ (503397946700:ℝ)/1000000000000000 := by
  have hq : (1987:ℝ)/(1986:ℝ) = 1 + (1:ℝ)/(1986:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1986:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1986:ℝ))^(k+1) / (k+1)) = (155527668140237:ℝ)/(308955706236221760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (155527668140237:ℝ)/(308955706236221760:ℝ) ≤ (503397946700:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1987:ℝ)/(1986:ℝ))
      = Real.log (1 + (1:ℝ)/(1986:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1986:ℝ))^(k+1) / (k+1) := hL
    _ = (155527668140237:ℝ)/(308955706236221760:ℝ) := hV
    _ ≤ (503397946700:ℝ)/1000000000000000 := hle

example : Real.log ((1993:ℝ)/(1992:ℝ)) ≤ (501882068253:ℝ)/1000000000000000 := by
  have hq : (1993:ℝ)/(1992:ℝ) = 1 + (1:ℝ)/(1992:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1992:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1992:ℝ))^(k+1) / (k+1)) = (78707905192711:ℝ)/(156825497804636160:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (78707905192711:ℝ)/(156825497804636160:ℝ) ≤ (501882068253:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1993:ℝ)/(1992:ℝ))
      = Real.log (1 + (1:ℝ)/(1992:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1992:ℝ))^(k+1) / (k+1) := hL
    _ = (78707905192711:ℝ)/(156825497804636160:ℝ) := hV
    _ ≤ (501882068253:ℝ)/1000000000000000 := hle

example : Real.log ((1997:ℝ)/(1996:ℝ)) ≤ (500876544407:ℝ)/1000000000000000 := by
  have hq : (1997:ℝ)/(1996:ℝ) = 1 + (1:ℝ)/(1996:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1996:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1996:ℝ))^(k+1) / (k+1)) = (119013065758459:ℝ)/(237609580819192320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (119013065758459:ℝ)/(237609580819192320:ℝ) ≤ (500876544407:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1997:ℝ)/(1996:ℝ))
      = Real.log (1 + (1:ℝ)/(1996:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1996:ℝ))^(k+1) / (k+1) := hL
    _ = (119013065758459:ℝ)/(237609580819192320:ℝ) := hV
    _ ≤ (500876544407:ℝ)/1000000000000000 := hle

example : Real.log ((1999:ℝ)/(1998:ℝ)) ≤ (500375291903:ℝ)/1000000000000000 := by
  have hq : (1999:ℝ)/(1998:ℝ) = 1 + (1:ℝ)/(1998:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1998:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1998:ℝ))^(k+1) / (k+1)) = (159321092541887:ℝ)/(318403196801599680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (159321092541887:ℝ)/(318403196801599680:ℝ) ≤ (500375291903:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1999:ℝ)/(1998:ℝ))
      = Real.log (1 + (1:ℝ)/(1998:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(1998:ℝ))^(k+1) / (k+1) := hL
    _ = (159321092541887:ℝ)/(318403196801599680:ℝ) := hV
    _ ≤ (500375291903:ℝ)/1000000000000000 := hle

example : Real.log ((2003:ℝ)/(2002:ℝ)) ≤ (499375790654:ℝ)/1000000000000000 := by
  have hq : (2003:ℝ)/(2002:ℝ) = 1 + (1:ℝ)/(2002:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2002:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2002:ℝ))^(k+1) / (k+1)) = (481802561625391:ℝ)/(964809609604800960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (481802561625391:ℝ)/(964809609604800960:ℝ) ≤ (499375790654:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2003:ℝ)/(2002:ℝ))
      = Real.log (1 + (1:ℝ)/(2002:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2002:ℝ))^(k+1) / (k+1) := hL
    _ = (481802561625391:ℝ)/(964809609604800960:ℝ) := hV
    _ ≤ (499375790654:ℝ)/1000000000000000 := hle

example : Real.log ((2017:ℝ)/(2016:ℝ)) ≤ (495908762954:ℝ)/1000000000000000 := by
  have hq : (2017:ℝ)/(2016:ℝ) = 1 + (1:ℝ)/(2016:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2016:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2016:ℝ))^(k+1) / (k+1)) = (82570407088681:ℝ)/(166503222482042880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (82570407088681:ℝ)/(166503222482042880:ℝ) ≤ (495908762954:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2017:ℝ)/(2016:ℝ))
      = Real.log (1 + (1:ℝ)/(2016:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2016:ℝ))^(k+1) / (k+1) := hL
    _ = (82570407088681:ℝ)/(166503222482042880:ℝ) := hV
    _ ≤ (495908762954:ℝ)/1000000000000000 := hle

example : Real.log ((2027:ℝ)/(2026:ℝ)) ≤ (493461643373:ℝ)/1000000000000000 := by
  have hq : (2027:ℝ)/(2026:ℝ) = 1 + (1:ℝ)/(2026:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2026:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2026:ℝ))^(k+1) / (k+1)) = (505326251877211:ℝ)/(1024043628649241280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (505326251877211:ℝ)/(1024043628649241280:ℝ) ≤ (493461643373:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2027:ℝ)/(2026:ℝ))
      = Real.log (1 + (1:ℝ)/(2026:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2026:ℝ))^(k+1) / (k+1) := hL
    _ = (505326251877211:ℝ)/(1024043628649241280:ℝ) := hV
    _ ≤ (493461643373:ℝ)/1000000000000000 := hle

example : Real.log ((2029:ℝ)/(2028:ℝ)) ≤ (492975114742:ℝ)/1000000000000000 := by
  have hq : (2029:ℝ)/(2028:ℝ) = 1 + (1:ℝ)/(2028:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2028:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2028:ℝ))^(k+1) / (k+1)) = (42277058095253:ℝ)/(85759010609425920:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (42277058095253:ℝ)/(85759010609425920:ℝ) ≤ (492975114742:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2029:ℝ)/(2028:ℝ))
      = Real.log (1 + (1:ℝ)/(2028:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2028:ℝ))^(k+1) / (k+1) := hL
    _ = (42277058095253:ℝ)/(85759010609425920:ℝ) := hV
    _ ≤ (492975114742:ℝ)/1000000000000000 := hle

example : Real.log ((2039:ℝ)/(2038:ℝ)) ≤ (490556791787:ℝ)/1000000000000000 := by
  have hq : (2039:ℝ)/(2038:ℝ) = 1 + (1:ℝ)/(2038:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2038:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2038:ℝ))^(k+1) / (k+1)) = (517405982570161:ℝ)/(1054732074317855040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (517405982570161:ℝ)/(1054732074317855040:ℝ) ≤ (490556791787:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2039:ℝ)/(2038:ℝ))
      = Real.log (1 + (1:ℝ)/(2038:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2038:ℝ))^(k+1) / (k+1) := hL
    _ = (517405982570161:ℝ)/(1054732074317855040:ℝ) := hV
    _ ≤ (490556791787:ℝ)/1000000000000000 := hle

example : Real.log ((2053:ℝ)/(2052:ℝ)) ≤ (487210728275:ℝ)/1000000000000000 := by
  have hq : (2053:ℝ)/(2052:ℝ) = 1 + (1:ℝ)/(2052:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2052:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2052:ℝ))^(k+1) / (k+1)) = (22157136745459:ℝ)/(45477522270455040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (22157136745459:ℝ)/(45477522270455040:ℝ) ≤ (487210728275:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2053:ℝ)/(2052:ℝ))
      = Real.log (1 + (1:ℝ)/(2052:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2052:ℝ))^(k+1) / (k+1) := hL
    _ = (22157136745459:ℝ)/(45477522270455040:ℝ) := hV
    _ ≤ (487210728275:ℝ)/1000000000000000 := hle

example : Real.log ((2063:ℝ)/(2062:ℝ)) ≤ (484848494348:ℝ)/1000000000000000 := by
  have hq : (2063:ℝ)/(2062:ℝ) = 1 + (1:ℝ)/(2062:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2062:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2062:ℝ))^(k+1) / (k+1)) = (542213854978141:ℝ)/(1118316053984784960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (542213854978141:ℝ)/(1118316053984784960:ℝ) ≤ (484848494348:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2063:ℝ)/(2062:ℝ))
      = Real.log (1 + (1:ℝ)/(2062:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2062:ℝ))^(k+1) / (k+1) := hL
    _ = (542213854978141:ℝ)/(1118316053984784960:ℝ) := hV
    _ ≤ (484848494348:ℝ)/1000000000000000 := hle

example : Real.log ((2069:ℝ)/(2068:ℝ)) ≤ (483442117225:ℝ)/1000000000000000 := by
  have hq : (2069:ℝ)/(2068:ℝ) = 1 + (1:ℝ)/(2068:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2068:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2068:ℝ))^(k+1) / (k+1)) = (34284547937221:ℝ)/(70917586026925440:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (34284547937221:ℝ)/(70917586026925440:ℝ) ≤ (483442117225:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2069:ℝ)/(2068:ℝ))
      = Real.log (1 + (1:ℝ)/(2068:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2068:ℝ))^(k+1) / (k+1) := hL
    _ = (34284547937221:ℝ)/(70917586026925440:ℝ) := hV
    _ ≤ (483442117225:ℝ)/1000000000000000 := hle

example : Real.log ((2083:ℝ)/(2082:ℝ)) ≤ (480192086059:ℝ)/1000000000000000 := by
  have hq : (2083:ℝ)/(2082:ℝ) = 1 + (1:ℝ)/(2082:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2082:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2082:ℝ))^(k+1) / (k+1)) = (187853211528797:ℝ)/(391204305491584320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (187853211528797:ℝ)/(391204305491584320:ℝ) ≤ (480192086059:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2083:ℝ)/(2082:ℝ))
      = Real.log (1 + (1:ℝ)/(2082:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2082:ℝ))^(k+1) / (k+1) := hL
    _ = (187853211528797:ℝ)/(391204305491584320:ℝ) := hV
    _ ≤ (480192086059:ℝ)/1000000000000000 := hle

example : Real.log ((2087:ℝ)/(2086:ℝ)) ≤ (479271516484:ℝ)/1000000000000000 := by
  have hq : (2087:ℝ)/(2086:ℝ) = 1 + (1:ℝ)/(2086:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2086:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2086:ℝ))^(k+1) / (k+1)) = (567903302781961:ℝ)/(1184930218572905280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (567903302781961:ℝ)/(1184930218572905280:ℝ) ≤ (479271516484:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2087:ℝ)/(2086:ℝ))
      = Real.log (1 + (1:ℝ)/(2086:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2086:ℝ))^(k+1) / (k+1) := hL
    _ = (567903302781961:ℝ)/(1184930218572905280:ℝ) := hV
    _ ≤ (479271516484:ℝ)/1000000000000000 := hle

example : Real.log ((2089:ℝ)/(2088:ℝ)) ≤ (478812554038:ℝ)/1000000000000000 := by
  have hq : (2089:ℝ)/(2088:ℝ) = 1 + (1:ℝ)/(2088:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2088:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2088:ℝ))^(k+1) / (k+1)) = (95014088127631:ℝ)/(198436919263395840:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (95014088127631:ℝ)/(198436919263395840:ℝ) ≤ (478812554038:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2089:ℝ)/(2088:ℝ))
      = Real.log (1 + (1:ℝ)/(2088:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2088:ℝ))^(k+1) / (k+1) := hL
    _ = (95014088127631:ℝ)/(198436919263395840:ℝ) := hV
    _ ≤ (478812554038:ℝ)/1000000000000000 := hle

example : Real.log ((2099:ℝ)/(2098:ℝ)) ≤ (476530864392:ℝ)/1000000000000000 := by
  have hq : (2099:ℝ)/(2098:ℝ) = 1 + (1:ℝ)/(2098:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2098:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2098:ℝ))^(k+1) / (k+1)) = (581085058706911:ℝ)/(1219406972621039040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (581085058706911:ℝ)/(1219406972621039040:ℝ) ≤ (476530864392:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2099:ℝ)/(2098:ℝ))
      = Real.log (1 + (1:ℝ)/(2098:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2098:ℝ))^(k+1) / (k+1) := hL
    _ = (581085058706911:ℝ)/(1219406972621039040:ℝ) := hV
    _ ≤ (476530864392:ℝ)/1000000000000000 := hle

example : Real.log ((2113:ℝ)/(2112:ℝ)) ≤ (473372789906:ℝ)/1000000000000000 := by
  have hq : (2113:ℝ)/(2112:ℝ) = 1 + (1:ℝ)/(2112:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2112:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2112:ℝ))^(k+1) / (k+1)) = (99458719638961:ℝ)/(210106541313884160:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (99458719638961:ℝ)/(210106541313884160:ℝ) ≤ (473372789906:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2113:ℝ)/(2112:ℝ))
      = Real.log (1 + (1:ℝ)/(2112:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2112:ℝ))^(k+1) / (k+1) := hL
    _ = (99458719638961:ℝ)/(210106541313884160:ℝ) := hV
    _ ≤ (473372789906:ℝ)/1000000000000000 := hle

example : Real.log ((2129:ℝ)/(2128:ℝ)) ≤ (469814431946:ℝ)/1000000000000000 := by
  have hq : (2129:ℝ)/(2128:ℝ) = 1 + (1:ℝ)/(2128:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2128:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2128:ℝ))^(k+1) / (k+1)) = (307521674397143:ℝ)/(654559871914475520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (307521674397143:ℝ)/(654559871914475520:ℝ) ≤ (469814431946:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2129:ℝ)/(2128:ℝ))
      = Real.log (1 + (1:ℝ)/(2128:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2128:ℝ))^(k+1) / (k+1) := hL
    _ = (307521674397143:ℝ)/(654559871914475520:ℝ) := hV
    _ ≤ (469814431946:ℝ)/1000000000000000 := hle

example : Real.log ((2137:ℝ)/(2136:ℝ)) ≤ (468055239064:ℝ)/1000000000000000 := by
  have hq : (2137:ℝ)/(2136:ℝ) = 1 + (1:ℝ)/(2136:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2136:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2136:ℝ))^(k+1) / (k+1)) = (104057492622931:ℝ)/(222318828930170880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (104057492622931:ℝ)/(222318828930170880:ℝ) ≤ (468055239064:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2137:ℝ)/(2136:ℝ))
      = Real.log (1 + (1:ℝ)/(2136:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2136:ℝ))^(k+1) / (k+1) := hL
    _ = (104057492622931:ℝ)/(222318828930170880:ℝ) := hV
    _ ≤ (468055239064:ℝ)/1000000000000000 := hle

example : Real.log ((2143:ℝ)/(2142:ℝ)) ≤ (466744465884:ℝ)/1000000000000000 := by
  have hq : (2143:ℝ)/(2142:ℝ) = 1 + (1:ℝ)/(2142:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2142:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2142:ℝ))^(k+1) / (k+1)) = (210463364961047:ℝ)/(450917751242992320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (210463364961047:ℝ)/(450917751242992320:ℝ) ≤ (466744465884:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2143:ℝ)/(2142:ℝ))
      = Real.log (1 + (1:ℝ)/(2142:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2142:ℝ))^(k+1) / (k+1) := hL
    _ = (210463364961047:ℝ)/(450917751242992320:ℝ) := hV
    _ ≤ (466744465884:ℝ)/1000000000000000 := hle

example : Real.log ((2153:ℝ)/(2152:ℝ)) ≤ (464576082689:ℝ)/1000000000000000 := by
  have hq : (2153:ℝ)/(2152:ℝ) = 1 + (1:ℝ)/(2152:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2152:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2152:ℝ))^(k+1) / (k+1)) = (321632141011133:ℝ)/(692313171074580480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (321632141011133:ℝ)/(692313171074580480:ℝ) ≤ (464576082689:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2153:ℝ)/(2152:ℝ))
      = Real.log (1 + (1:ℝ)/(2152:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2152:ℝ))^(k+1) / (k+1) := hL
    _ = (321632141011133:ℝ)/(692313171074580480:ℝ) := hV
    _ ≤ (464576082689:ℝ)/1000000000000000 := hle

example : Real.log ((2179:ℝ)/(2178:ℝ)) ≤ (459031451716:ℝ)/1000000000000000 := by
  have hq : (2179:ℝ)/(2178:ℝ) = 1 + (1:ℝ)/(2178:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2178:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2178:ℝ))^(k+1) / (k+1)) = (224973736006637:ℝ)/(490105275284623680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (224973736006637:ℝ)/(490105275284623680:ℝ) ≤ (459031451716:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2179:ℝ)/(2178:ℝ))
      = Real.log (1 + (1:ℝ)/(2178:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2178:ℝ))^(k+1) / (k+1) := hL
    _ = (224973736006637:ℝ)/(490105275284623680:ℝ) := hV
    _ ≤ (459031451716:ℝ)/1000000000000000 := hle

example : Real.log ((2203:ℝ)/(2202:ℝ)) ≤ (454029519719:ℝ)/1000000000000000 := by
  have hq : (2203:ℝ)/(2202:ℝ) = 1 + (1:ℝ)/(2202:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2202:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2202:ℝ))^(k+1) / (k+1)) = (235055633129297:ℝ)/(517710023073760320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (235055633129297:ℝ)/(517710023073760320:ℝ) ≤ (454029519719:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2203:ℝ)/(2202:ℝ))
      = Real.log (1 + (1:ℝ)/(2202:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2202:ℝ))^(k+1) / (k+1) := hL
    _ = (235055633129297:ℝ)/(517710023073760320:ℝ) := hV
    _ ≤ (454029519719:ℝ)/1000000000000000 := hle

example : Real.log ((2207:ℝ)/(2206:ℝ)) ≤ (453206443290:ℝ)/1000000000000000 := by
  have hq : (2207:ℝ)/(2206:ℝ) = 1 + (1:ℝ)/(2206:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2206:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2206:ℝ))^(k+1) / (k+1)) = (710304998543461:ℝ)/(1567287952459913280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (710304998543461:ℝ)/(1567287952459913280:ℝ) ≤ (453206443290:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2207:ℝ)/(2206:ℝ))
      = Real.log (1 + (1:ℝ)/(2206:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2206:ℝ))^(k+1) / (k+1) := hL
    _ = (710304998543461:ℝ)/(1567287952459913280:ℝ) := hV
    _ ≤ (453206443290:ℝ)/1000000000000000 := hle

example : Real.log ((2213:ℝ)/(2212:ℝ)) ≤ (451977408826:ℝ)/1000000000000000 := by
  have hq : (2213:ℝ)/(2212:ℝ) = 1 + (1:ℝ)/(2212:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2212:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2212:ℝ))^(k+1) / (k+1)) = (89758091330627:ℝ)/(198589773688293120:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (89758091330627:ℝ)/(198589773688293120:ℝ) ≤ (451977408826:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2213:ℝ)/(2212:ℝ))
      = Real.log (1 + (1:ℝ)/(2212:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2212:ℝ))^(k+1) / (k+1) := hL
    _ = (89758091330627:ℝ)/(198589773688293120:ℝ) := hV
    _ ≤ (451977408826:ℝ)/1000000000000000 := hle

example : Real.log ((2237:ℝ)/(2236:ℝ)) ≤ (447127215141:ℝ)/1000000000000000 := by
  have hq : (2237:ℝ)/(2236:ℝ) = 1 + (1:ℝ)/(2236:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2236:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2236:ℝ))^(k+1) / (k+1)) = (187435290737209:ℝ)/(419199020749816320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (187435290737209:ℝ)/(419199020749816320:ℝ) ≤ (447127215141:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2237:ℝ)/(2236:ℝ))
      = Real.log (1 + (1:ℝ)/(2236:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2236:ℝ))^(k+1) / (k+1) := hL
    _ = (187435290737209:ℝ)/(419199020749816320:ℝ) := hV
    _ ≤ (447127215141:ℝ)/1000000000000000 := hle

example : Real.log ((2239:ℝ)/(2238:ℝ)) ≤ (446727726886:ℝ)/1000000000000000 := by
  have hq : (2239:ℝ)/(2238:ℝ) = 1 + (1:ℝ)/(2238:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2238:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2238:ℝ))^(k+1) / (k+1)) = (250809117150887:ℝ)/(561436199405311680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (250809117150887:ℝ)/(561436199405311680:ℝ) ≤ (446727726886:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2239:ℝ)/(2238:ℝ))
      = Real.log (1 + (1:ℝ)/(2238:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2238:ℝ))^(k+1) / (k+1) := hL
    _ = (250809117150887:ℝ)/(561436199405311680:ℝ) := hV
    _ ≤ (446727726886:ℝ)/1000000000000000 := hle

example : Real.log ((2243:ℝ)/(2242:ℝ)) ≤ (445930888105:ℝ)/1000000000000000 := by
  have hq : (2243:ℝ)/(2242:ℝ) = 1 + (1:ℝ)/(2242:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2242:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2242:ℝ))^(k+1) / (k+1)) = (757821376284391:ℝ)/(1699414408156416960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (757821376284391:ℝ)/(1699414408156416960:ℝ) ≤ (445930888105:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2243:ℝ)/(2242:ℝ))
      = Real.log (1 + (1:ℝ)/(2242:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2242:ℝ))^(k+1) / (k+1) := hL
    _ = (757821376284391:ℝ)/(1699414408156416960:ℝ) := hV
    _ ≤ (445930888105:ℝ)/1000000000000000 := hle

example : Real.log ((2267:ℝ)/(2266:ℝ)) ≤ (441208919579:ℝ)/1000000000000000 := by
  have hq : (2267:ℝ)/(2266:ℝ) = 1 + (1:ℝ)/(2266:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2266:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2266:ℝ))^(k+1) / (k+1)) = (790797096360211:ℝ)/(1792341589824857280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (790797096360211:ℝ)/(1792341589824857280:ℝ) ≤ (441208919579:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2267:ℝ)/(2266:ℝ))
      = Real.log (1 + (1:ℝ)/(2266:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2266:ℝ))^(k+1) / (k+1) := hL
    _ = (790797096360211:ℝ)/(1792341589824857280:ℝ) := hV
    _ ≤ (441208919579:ℝ)/1000000000000000 := hle

example : Real.log ((2269:ℝ)/(2268:ℝ)) ≤ (440819932201:ℝ)/1000000000000000 := by
  have hq : (2269:ℝ)/(2268:ℝ) = 1 + (1:ℝ)/(2268:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2268:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2268:ℝ))^(k+1) / (k+1)) = (66132734901503:ℝ)/(150022106694673920:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (66132734901503:ℝ)/(150022106694673920:ℝ) ≤ (440819932201:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2269:ℝ)/(2268:ℝ))
      = Real.log (1 + (1:ℝ)/(2268:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2268:ℝ))^(k+1) / (k+1) := hL
    _ = (66132734901503:ℝ)/(150022106694673920:ℝ) := hV
    _ ≤ (440819932201:ℝ)/1000000000000000 := hle

example : Real.log ((2273:ℝ)/(2272:ℝ)) ≤ (440044011503:ℝ)/1000000000000000 := by
  have hq : (2273:ℝ)/(2272:ℝ) = 1 + (1:ℝ)/(2272:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2272:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2272:ℝ))^(k+1) / (k+1)) = (399603247837883:ℝ)/(908098366058004480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (399603247837883:ℝ)/(908098366058004480:ℝ) ≤ (440044011503:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2273:ℝ)/(2272:ℝ))
      = Real.log (1 + (1:ℝ)/(2272:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2272:ℝ))^(k+1) / (k+1) := hL
    _ = (399603247837883:ℝ)/(908098366058004480:ℝ) := hV
    _ ≤ (440044011503:ℝ)/1000000000000000 := hle

example : Real.log ((2287:ℝ)/(2286:ℝ)) ≤ (437349668027:ℝ)/1000000000000000 := by
  have hq : (2287:ℝ)/(2286:ℝ) = 1 + (1:ℝ)/(2286:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2286:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2286:ℝ))^(k+1) / (k+1)) = (273029724901487:ℝ)/(624282456036461760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (273029724901487:ℝ)/(624282456036461760:ℝ) ≤ (437349668027:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2287:ℝ)/(2286:ℝ))
      = Real.log (1 + (1:ℝ)/(2286:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2286:ℝ))^(k+1) / (k+1) := hL
    _ = (273029724901487:ℝ)/(624282456036461760:ℝ) := hV
    _ ≤ (437349668027:ℝ)/1000000000000000 := hle

example : Real.log ((2293:ℝ)/(2292:ℝ)) ≤ (436205023276:ℝ)/1000000000000000 := by
  have hq : (2293:ℝ)/(2292:ℝ) = 1 + (1:ℝ)/(2292:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2292:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2292:ℝ))^(k+1) / (k+1)) = (4311056900573:ℝ)/(9883097787854880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4311056900573:ℝ)/(9883097787854880:ℝ) ≤ (436205023276:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2293:ℝ)/(2292:ℝ))
      = Real.log (1 + (1:ℝ)/(2292:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2292:ℝ))^(k+1) / (k+1) := hL
    _ = (4311056900573:ℝ)/(9883097787854880:ℝ) := hV
    _ ≤ (436205023276:ℝ)/1000000000000000 := hle

example : Real.log ((2297:ℝ)/(2296:ℝ)) ≤ (435445249643:ℝ)/1000000000000000 := by
  have hq : (2297:ℝ)/(2296:ℝ) = 1 + (1:ℝ)/(2296:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2296:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2296:ℝ))^(k+1) / (k+1)) = (416758277893793:ℝ)/(957085370060144640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (416758277893793:ℝ)/(957085370060144640:ℝ) ≤ (435445249643:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2297:ℝ)/(2296:ℝ))
      = Real.log (1 + (1:ℝ)/(2296:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2296:ℝ))^(k+1) / (k+1) := hL
    _ = (416758277893793:ℝ)/(957085370060144640:ℝ) := hV
    _ ≤ (435445249643:ℝ)/1000000000000000 := hle

example : Real.log ((2309:ℝ)/(2308:ℝ)) ≤ (433181726507:ℝ)/1000000000000000 := by
  have hq : (2309:ℝ)/(2308:ℝ) = 1 + (1:ℝ)/(2308:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2308:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2308:ℝ))^(k+1) / (k+1)) = (106385004931817:ℝ)/(245589780044762880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (106385004931817:ℝ)/(245589780044762880:ℝ) ≤ (433181726507:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2309:ℝ)/(2308:ℝ))
      = Real.log (1 + (1:ℝ)/(2308:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2308:ℝ))^(k+1) / (k+1) := hL
    _ = (106385004931817:ℝ)/(245589780044762880:ℝ) := hV
    _ ≤ (433181726507:ℝ)/1000000000000000 := hle

example : Real.log ((2333:ℝ)/(2332:ℝ)) ≤ (428724551048:ℝ)/1000000000000000 := by
  have hq : (2333:ℝ)/(2332:ℝ) = 1 + (1:ℝ)/(2332:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2332:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2332:ℝ))^(k+1) / (k+1)) = (221759558378629:ℝ)/(517254161995338240:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (221759558378629:ℝ)/(517254161995338240:ℝ) ≤ (428724551048:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2333:ℝ)/(2332:ℝ))
      = Real.log (1 + (1:ℝ)/(2332:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2332:ℝ))^(k+1) / (k+1) := hL
    _ = (221759558378629:ℝ)/(517254161995338240:ℝ) := hV
    _ ≤ (428724551048:ℝ)/1000000000000000 := hle

example : Real.log ((2339:ℝ)/(2338:ℝ)) ≤ (427624552167:ℝ)/1000000000000000 := by
  have hq : (2339:ℝ)/(2338:ℝ) = 1 + (1:ℝ)/(2338:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2338:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2338:ℝ))^(k+1) / (k+1)) = (896203057493911:ℝ)/(2095770818012975040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (896203057493911:ℝ)/(2095770818012975040:ℝ) ≤ (427624552167:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2339:ℝ)/(2338:ℝ))
      = Real.log (1 + (1:ℝ)/(2338:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2338:ℝ))^(k+1) / (k+1) := hL
    _ = (896203057493911:ℝ)/(2095770818012975040:ℝ) := hV
    _ ≤ (427624552167:ℝ)/1000000000000000 := hle

example : Real.log ((2347:ℝ)/(2346:ℝ)) ≤ (426166637604:ℝ)/1000000000000000 := by
  have hq : (2347:ℝ)/(2346:ℝ) = 1 + (1:ℝ)/(2346:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2346:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2346:ℝ))^(k+1) / (k+1)) = (302844357837737:ℝ)/(710624274911069760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (302844357837737:ℝ)/(710624274911069760:ℝ) ≤ (426166637604:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2347:ℝ)/(2346:ℝ))
      = Real.log (1 + (1:ℝ)/(2346:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2346:ℝ))^(k+1) / (k+1) := hL
    _ = (302844357837737:ℝ)/(710624274911069760:ℝ) := hV
    _ ≤ (426166637604:ℝ)/1000000000000000 := hle

example : Real.log ((2357:ℝ)/(2356:ℝ)) ≤ (424358164655:ℝ)/1000000000000000 := by
  have hq : (2357:ℝ)/(2356:ℝ) = 1 + (1:ℝ)/(2356:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2356:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2356:ℝ))^(k+1) / (k+1)) = (28878874897823:ℝ)/(68053067675471040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (28878874897823:ℝ)/(68053067675471040:ℝ) ≤ (424358164655:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2357:ℝ)/(2356:ℝ))
      = Real.log (1 + (1:ℝ)/(2356:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2356:ℝ))^(k+1) / (k+1) := hL
    _ = (28878874897823:ℝ)/(68053067675471040:ℝ) := hV
    _ ≤ (424358164655:ℝ)/1000000000000000 := hle

example : Real.log ((2377:ℝ)/(2376:ℝ)) ≤ (420786877660:ℝ)/1000000000000000 := by
  have hq : (2377:ℝ)/(2376:ℝ) = 1 + (1:ℝ)/(2376:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2376:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2376:ℝ))^(k+1) / (k+1)) = (159317826779431:ℝ)/(378618809754746880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (159317826779431:ℝ)/(378618809754746880:ℝ) ≤ (420786877660:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2377:ℝ)/(2376:ℝ))
      = Real.log (1 + (1:ℝ)/(2376:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2376:ℝ))^(k+1) / (k+1) := hL
    _ = (159317826779431:ℝ)/(378618809754746880:ℝ) := hV
    _ ≤ (420786877660:ℝ)/1000000000000000 := hle

example : Real.log ((2383:ℝ)/(2382:ℝ)) ≤ (419727183498:ℝ)/1000000000000000 := by
  have hq : (2383:ℝ)/(2382:ℝ) = 1 + (1:ℝ)/(2382:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2382:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2382:ℝ))^(k+1) / (k+1)) = (321866578050047:ℝ)/(766847110946224320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (321866578050047:ℝ)/(766847110946224320:ℝ) ≤ (419727183498:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2383:ℝ)/(2382:ℝ))
      = Real.log (1 + (1:ℝ)/(2382:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2382:ℝ))^(k+1) / (k+1) := hL
    _ = (321866578050047:ℝ)/(766847110946224320:ℝ) := hV
    _ ≤ (419727183498:ℝ)/1000000000000000 := hle

example : Real.log ((2389:ℝ)/(2388:ℝ)) ≤ (418672813318:ℝ)/1000000000000000 := by
  have hq : (2389:ℝ)/(2388:ℝ) = 1 + (1:ℝ)/(2388:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2388:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2388:ℝ))^(k+1) / (k+1)) = (20320125709157:ℝ)/(48534619547364480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (20320125709157:ℝ)/(48534619547364480:ℝ) ≤ (418672813318:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2389:ℝ)/(2388:ℝ))
      = Real.log (1 + (1:ℝ)/(2388:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2388:ℝ))^(k+1) / (k+1) := hL
    _ = (20320125709157:ℝ)/(48534619547364480:ℝ) := hV
    _ ≤ (418672813318:ℝ)/1000000000000000 := hle

example : Real.log ((2393:ℝ)/(2392:ℝ)) ≤ (417972837852:ℝ)/1000000000000000 := by
  have hq : (2393:ℝ)/(2392:ℝ) = 1 + (1:ℝ)/(2392:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2392:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2392:ℝ))^(k+1) / (k+1)) = (490958965880633:ℝ)/(1174619308768788480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (490958965880633:ℝ)/(1174619308768788480:ℝ) ≤ (417972837852:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2393:ℝ)/(2392:ℝ))
      = Real.log (1 + (1:ℝ)/(2392:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2392:ℝ))^(k+1) / (k+1) := hL
    _ = (490958965880633:ℝ)/(1174619308768788480:ℝ) := hV
    _ ≤ (417972837852:ℝ)/1000000000000000 := hle

example : Real.log ((2399:ℝ)/(2398:ℝ)) ≤ (416927252237:ℝ)/1000000000000000 := by
  have hq : (2399:ℝ)/(2398:ℝ) = 1 + (1:ℝ)/(2398:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2398:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2398:ℝ))^(k+1) / (k+1)) = (991807600350661:ℝ)/(2378850494981759040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (991807600350661:ℝ)/(2378850494981759040:ℝ) ≤ (416927252237:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2399:ℝ)/(2398:ℝ))
      = Real.log (1 + (1:ℝ)/(2398:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2398:ℝ))^(k+1) / (k+1) := hL
    _ = (991807600350661:ℝ)/(2378850494981759040:ℝ) := hV
    _ ≤ (416927252237:ℝ)/1000000000000000 := hle

example : Real.log ((2417:ℝ)/(2416:ℝ)) ≤ (413821648779:ℝ)/1000000000000000 := by
  have hq : (2417:ℝ)/(2416:ℝ) = 1 + (1:ℝ)/(2416:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2416:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2416:ℝ))^(k+1) / (k+1)) = (510962602928543:ℝ)/(1234741112356208640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (510962602928543:ℝ)/(1234741112356208640:ℝ) ≤ (413821648779:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2417:ℝ)/(2416:ℝ))
      = Real.log (1 + (1:ℝ)/(2416:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2416:ℝ))^(k+1) / (k+1) := hL
    _ = (510962602928543:ℝ)/(1234741112356208640:ℝ) := hV
    _ ≤ (413821648779:ℝ)/1000000000000000 := hle

example : Real.log ((2423:ℝ)/(2422:ℝ)) ≤ (412796703490:ℝ)/1000000000000000 := by
  have hq : (2423:ℝ)/(2422:ℝ) = 1 + (1:ℝ)/(2422:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2422:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2422:ℝ))^(k+1) / (k+1)) = (1032115188662641:ℝ)/(2500299009030768960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1032115188662641:ℝ)/(2500299009030768960:ℝ) ≤ (412796703490:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2423:ℝ)/(2422:ℝ))
      = Real.log (1 + (1:ℝ)/(2422:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2422:ℝ))^(k+1) / (k+1) := hL
    _ = (1032115188662641:ℝ)/(2500299009030768960:ℝ) := hV
    _ ≤ (412796703490:ℝ)/1000000000000000 := hle

example : Real.log ((2437:ℝ)/(2436:ℝ)) ≤ (410424795420:ℝ)/1000000000000000 := by
  have hq : (2437:ℝ)/(2436:ℝ) = 1 + (1:ℝ)/(2436:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2436:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2436:ℝ))^(k+1) / (k+1)) = (44007836982139:ℝ)/(107225093301822720:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (44007836982139:ℝ)/(107225093301822720:ℝ) ≤ (410424795420:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2437:ℝ)/(2436:ℝ))
      = Real.log (1 + (1:ℝ)/(2436:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2436:ℝ))^(k+1) / (k+1) := hL
    _ = (44007836982139:ℝ)/(107225093301822720:ℝ) := hV
    _ ≤ (410424795420:ℝ)/1000000000000000 := hle

example : Real.log ((2447:ℝ)/(2446:ℝ)) ≤ (408747195555:ℝ)/1000000000000000 := by
  have hq : (2447:ℝ)/(2446:ℝ) = 1 + (1:ℝ)/(2446:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2446:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2446:ℝ))^(k+1) / (k+1)) = (1073639062514461:ℝ)/(2626657929871049280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1073639062514461:ℝ)/(2626657929871049280:ℝ) ≤ (408747195555:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2447:ℝ)/(2446:ℝ))
      = Real.log (1 + (1:ℝ)/(2446:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2446:ℝ))^(k+1) / (k+1) := hL
    _ = (1073639062514461:ℝ)/(2626657929871049280:ℝ) := hV
    _ ≤ (408747195555:ℝ)/1000000000000000 := hle

example : Real.log ((2459:ℝ)/(2458:ℝ)) ≤ (406752090214:ℝ)/1000000000000000 := by
  have hq : (2459:ℝ)/(2458:ℝ) = 1 + (1:ℝ)/(2458:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2458:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2458:ℝ))^(k+1) / (k+1)) = (1094864667511411:ℝ)/(2691724747965263040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1094864667511411:ℝ)/(2691724747965263040:ℝ) ≤ (406752090214:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2459:ℝ)/(2458:ℝ))
      = Real.log (1 + (1:ℝ)/(2458:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2458:ℝ))^(k+1) / (k+1) := hL
    _ = (1094864667511411:ℝ)/(2691724747965263040:ℝ) := hV
    _ ≤ (406752090214:ℝ)/1000000000000000 := hle

example : Real.log ((2467:ℝ)/(2466:ℝ)) ≤ (405432805069:ℝ)/1000000000000000 := by
  have hq : (2467:ℝ)/(2466:ℝ) = 1 + (1:ℝ)/(2466:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2466:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2466:ℝ))^(k+1) / (k+1)) = (369729622574237:ℝ)/(911938101587645760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (369729622574237:ℝ)/(911938101587645760:ℝ) ≤ (405432805069:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2467:ℝ)/(2466:ℝ))
      = Real.log (1 + (1:ℝ)/(2466:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2466:ℝ))^(k+1) / (k+1) := hL
    _ = (369729622574237:ℝ)/(911938101587645760:ℝ) := hV
    _ ≤ (405432805069:ℝ)/1000000000000000 := hle

example : Real.log ((2473:ℝ)/(2472:ℝ)) ≤ (404448943836:ℝ)/1000000000000000 := by
  have hq : (2473:ℝ)/(2472:ℝ) = 1 + (1:ℝ)/(2472:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2472:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2472:ℝ))^(k+1) / (k+1)) = (186670651009711:ℝ)/(461543178329948160:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (186670651009711:ℝ)/(461543178329948160:ℝ) ≤ (404448943836:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2473:ℝ)/(2472:ℝ))
      = Real.log (1 + (1:ℝ)/(2472:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2472:ℝ))^(k+1) / (k+1) := hL
    _ = (186670651009711:ℝ)/(461543178329948160:ℝ) := hV
    _ ≤ (404448943836:ℝ)/1000000000000000 := hle

example : Real.log ((2477:ℝ)/(2476:ℝ)) ≤ (403795684874:ℝ)/1000000000000000 := by
  have hq : (2477:ℝ)/(2476:ℝ) = 1 + (1:ℝ)/(2476:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2476:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2476:ℝ))^(k+1) / (k+1)) = (281822808611959:ℝ)/(697934176044280320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (281822808611959:ℝ)/(697934176044280320:ℝ) ≤ (403795684874:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2477:ℝ)/(2476:ℝ))
      = Real.log (1 + (1:ℝ)/(2476:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2476:ℝ))^(k+1) / (k+1) := hL
    _ = (281822808611959:ℝ)/(697934176044280320:ℝ) := hV
    _ ≤ (403795684874:ℝ)/1000000000000000 := hle

example : Real.log ((2503:ℝ)/(2502:ℝ)) ≤ (399600404919:ℝ)/1000000000000000 := by
  have hq : (2503:ℝ)/(2502:ℝ) = 1 + (1:ℝ)/(2502:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2502:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2502:ℝ))^(k+1) / (k+1)) = (391798209010547:ℝ)/(980475005002000320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (391798209010547:ℝ)/(980475005002000320:ℝ) ≤ (399600404919:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2503:ℝ)/(2502:ℝ))
      = Real.log (1 + (1:ℝ)/(2502:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2502:ℝ))^(k+1) / (k+1) := hL
    _ = (391798209010547:ℝ)/(980475005002000320:ℝ) := hV
    _ ≤ (399600404919:ℝ)/1000000000000000 := hle

example : Real.log ((2539:ℝ)/(2538:ℝ)) ≤ (393933430347:ℝ)/1000000000000000 := by
  have hq : (2539:ℝ)/(2538:ℝ) = 1 + (1:ℝ)/(2538:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2538:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2538:ℝ))^(k+1) / (k+1)) = (414840287592137:ℝ)/(1053072056434351680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (414840287592137:ℝ)/(1053072056434351680:ℝ) ≤ (393933430347:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2539:ℝ)/(2538:ℝ))
      = Real.log (1 + (1:ℝ)/(2538:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2538:ℝ))^(k+1) / (k+1) := hL
    _ = (414840287592137:ℝ)/(1053072056434351680:ℝ) := hV
    _ ≤ (393933430347:ℝ)/1000000000000000 := hle

example : Real.log ((2543:ℝ)/(2542:ℝ)) ≤ (393313672722:ℝ)/1000000000000000 := by
  have hq : (2543:ℝ)/(2542:ℝ) = 1 + (1:ℝ)/(2542:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2542:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2542:ℝ))^(k+1) / (k+1)) = (1252385497288141:ℝ)/(3184190085806736960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1252385497288141:ℝ)/(3184190085806736960:ℝ) ≤ (393313672722:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2543:ℝ)/(2542:ℝ))
      = Real.log (1 + (1:ℝ)/(2542:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2542:ℝ))^(k+1) / (k+1) := hL
    _ = (1252385497288141:ℝ)/(3184190085806736960:ℝ) := hV
    _ ≤ (393313672722:ℝ)/1000000000000000 := hle

example : Real.log ((2549:ℝ)/(2548:ℝ)) ≤ (392387684063:ℝ)/1000000000000000 := by
  have hq : (2549:ℝ)/(2548:ℝ) = 1 + (1:ℝ)/(2548:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2548:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2548:ℝ))^(k+1) / (k+1)) = (19753941654649:ℝ)/(50342919660939360:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (19753941654649:ℝ)/(50342919660939360:ℝ) ≤ (392387684063:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2549:ℝ)/(2548:ℝ))
      = Real.log (1 + (1:ℝ)/(2548:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2548:ℝ))^(k+1) / (k+1) := hL
    _ = (19753941654649:ℝ)/(50342919660939360:ℝ) := hV
    _ ≤ (392387684063:ℝ)/1000000000000000 := hle

example : Real.log ((2557:ℝ)/(2556:ℝ)) ≤ (391159793763:ℝ)/1000000000000000 := by
  have hq : (2557:ℝ)/(2556:ℝ) = 1 + (1:ℝ)/(2556:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2556:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2556:ℝ))^(k+1) / (k+1)) = (106683797059403:ℝ)/(272737123704829440:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (106683797059403:ℝ)/(272737123704829440:ℝ) ≤ (391159793763:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2557:ℝ)/(2556:ℝ))
      = Real.log (1 + (1:ℝ)/(2556:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2556:ℝ))^(k+1) / (k+1) := hL
    _ = (106683797059403:ℝ)/(272737123704829440:ℝ) := hV
    _ ≤ (391159793763:ℝ)/1000000000000000 := hle

example : Real.log ((2579:ℝ)/(2578:ℝ)) ≤ (387822382214:ℝ)/1000000000000000 := by
  have hq : (2579:ℝ)/(2578:ℝ) = 1 + (1:ℝ)/(2578:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2578:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2578:ℝ))^(k+1) / (k+1)) = (1324856038424911:ℝ)/(3416141252261231040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1324856038424911:ℝ)/(3416141252261231040:ℝ) ≤ (387822382214:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2579:ℝ)/(2578:ℝ))
      = Real.log (1 + (1:ℝ)/(2578:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2578:ℝ))^(k+1) / (k+1) := hL
    _ = (1324856038424911:ℝ)/(3416141252261231040:ℝ) := hV
    _ ≤ (387822382214:ℝ)/1000000000000000 := hle

example : Real.log ((2593:ℝ)/(2592:ℝ)) ≤ (385728066501:ℝ)/1000000000000000 := by
  have hq : (2593:ℝ)/(2592:ℝ) = 1 + (1:ℝ)/(2592:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2592:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2592:ℝ))^(k+1) / (k+1)) = (225645268143961:ℝ)/(584985350410076160:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (225645268143961:ℝ)/(584985350410076160:ℝ) ≤ (385728066501:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2593:ℝ)/(2592:ℝ))
      = Real.log (1 + (1:ℝ)/(2592:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2592:ℝ))^(k+1) / (k+1) := hL
    _ = (225645268143961:ℝ)/(584985350410076160:ℝ) := hV
    _ ≤ (385728066501:ℝ)/1000000000000000 := hle

example : Real.log ((2609:ℝ)/(2608:ℝ)) ≤ (383362090186:ℝ)/1000000000000000 := by
  have hq : (2609:ℝ)/(2608:ℝ) = 1 + (1:ℝ)/(2608:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2608:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2608:ℝ))^(k+1) / (k+1)) = (693806490984143:ℝ)/(1809794209567211520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (693806490984143:ℝ)/(1809794209567211520:ℝ) ≤ (383362090186:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2609:ℝ)/(2608:ℝ))
      = Real.log (1 + (1:ℝ)/(2608:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2608:ℝ))^(k+1) / (k+1) := hL
    _ = (693806490984143:ℝ)/(1809794209567211520:ℝ) := hV
    _ ≤ (383362090186:ℝ)/1000000000000000 := hle

example : Real.log ((2617:ℝ)/(2616:ℝ)) ≤ (382189953058:ℝ)/1000000000000000 := by
  have hq : (2617:ℝ)/(2616:ℝ) = 1 + (1:ℝ)/(2616:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2616:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2616:ℝ))^(k+1) / (k+1)) = (234119705319931:ℝ)/(612574201513082880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (234119705319931:ℝ)/(612574201513082880:ℝ) ≤ (382189953058:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2617:ℝ)/(2616:ℝ))
      = Real.log (1 + (1:ℝ)/(2616:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2616:ℝ))^(k+1) / (k+1) := hL
    _ = (234119705319931:ℝ)/(612574201513082880:ℝ) := hV
    _ ≤ (382189953058:ℝ)/1000000000000000 := hle

example : Real.log ((2633:ℝ)/(2632:ℝ)) ≤ (379867051103:ℝ)/1000000000000000 := by
  have hq : (2633:ℝ)/(2632:ℝ) = 1 + (1:ℝ)/(2632:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2632:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2632:ℝ))^(k+1) / (k+1)) = (719701336414133:ℝ)/(1894613745327636480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (719701336414133:ℝ)/(1894613745327636480:ℝ) ≤ (379867051103:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2633:ℝ)/(2632:ℝ))
      = Real.log (1 + (1:ℝ)/(2632:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2632:ℝ))^(k+1) / (k+1) := hL
    _ = (719701336414133:ℝ)/(1894613745327636480:ℝ) := hV
    _ ≤ (379867051103:ℝ)/1000000000000000 := hle

example : Real.log ((2647:ℝ)/(2646:ℝ)) ≤ (377857552202:ℝ)/1000000000000000 := by
  have hq : (2647:ℝ)/(2646:ℝ) = 1 + (1:ℝ)/(2646:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2646:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2646:ℝ))^(k+1) / (k+1)) = (490091653238987:ℝ)/(1297027544864909760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (490091653238987:ℝ)/(1297027544864909760:ℝ) ≤ (377857552202:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2647:ℝ)/(2646:ℝ))
      = Real.log (1 + (1:ℝ)/(2646:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2646:ℝ))^(k+1) / (k+1) := hL
    _ = (490091653238987:ℝ)/(1297027544864909760:ℝ) := hV
    _ ≤ (377857552202:ℝ)/1000000000000000 := hle

example : Real.log ((2657:ℝ)/(2656:ℝ)) ≤ (376435163491:ℝ)/1000000000000000 := by
  have hq : (2657:ℝ)/(2656:ℝ) = 1 + (1:ℝ)/(2656:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2656:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2656:ℝ))^(k+1) / (k+1)) = (746314358902043:ℝ)/(1982584071011696640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (746314358902043:ℝ)/(1982584071011696640:ℝ) ≤ (376435163491:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2657:ℝ)/(2656:ℝ))
      = Real.log (1 + (1:ℝ)/(2656:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2656:ℝ))^(k+1) / (k+1) := hL
    _ = (746314358902043:ℝ)/(1982584071011696640:ℝ) := hV
    _ ≤ (376435163491:ℝ)/1000000000000000 := hle

example : Real.log ((2659:ℝ)/(2658:ℝ)) ≤ (376151969831:ℝ)/1000000000000000 := by
  have hq : (2659:ℝ)/(2658:ℝ) = 1 + (1:ℝ)/(2658:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2658:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2658:ℝ))^(k+1) / (k+1)) = (499043293384637:ℝ)/(1326706579820047680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (499043293384637:ℝ)/(1326706579820047680:ℝ) ≤ (376151969831:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2659:ℝ)/(2658:ℝ))
      = Real.log (1 + (1:ℝ)/(2658:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2658:ℝ))^(k+1) / (k+1) := hL
    _ = (499043293384637:ℝ)/(1326706579820047680:ℝ) := hV
    _ ≤ (376151969831:ℝ)/1000000000000000 := hle

example : Real.log ((2663:ℝ)/(2662:ℝ)) ≤ (375586858877:ℝ)/1000000000000000 := by
  have hq : (2663:ℝ)/(2662:ℝ) = 1 + (1:ℝ)/(2662:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2662:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2662:ℝ))^(k+1) / (k+1)) = (1506162737945641:ℝ)/(4010158242639024960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1506162737945641:ℝ)/(4010158242639024960:ℝ) ≤ (375586858877:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2663:ℝ)/(2662:ℝ))
      = Real.log (1 + (1:ℝ)/(2662:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2662:ℝ))^(k+1) / (k+1) := hL
    _ = (1506162737945641:ℝ)/(4010158242639024960:ℝ) := hV
    _ ≤ (375586858877:ℝ)/1000000000000000 := hle

example : Real.log ((2677:ℝ)/(2676:ℝ)) ≤ (373622272235:ℝ)/1000000000000000 := by
  have hq : (2677:ℝ)/(2676:ℝ) = 1 + (1:ℝ)/(2676:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2676:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2676:ℝ))^(k+1) / (k+1)) = (4005468615079:ℝ)/(10720636623547920:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4005468615079:ℝ)/(10720636623547920:ℝ) ≤ (373622272235:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2677:ℝ)/(2676:ℝ))
      = Real.log (1 + (1:ℝ)/(2676:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2676:ℝ))^(k+1) / (k+1) := hL
    _ = (4005468615079:ℝ)/(10720636623547920:ℝ) := hV
    _ ≤ (373622272235:ℝ)/1000000000000000 := hle

example : Real.log ((2683:ℝ)/(2682:ℝ)) ≤ (372786584002:ℝ)/1000000000000000 := by
  have hq : (2683:ℝ)/(2682:ℝ) = 1 + (1:ℝ)/(2682:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2682:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2682:ℝ))^(k+1) / (k+1)) = (517313892971297:ℝ)/(1387694501824864320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (517313892971297:ℝ)/(1387694501824864320:ℝ) ≤ (372786584002:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2683:ℝ)/(2682:ℝ))
      = Real.log (1 + (1:ℝ)/(2682:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2682:ℝ))^(k+1) / (k+1) := hL
    _ = (517313892971297:ℝ)/(1387694501824864320:ℝ) := hV
    _ ≤ (372786584002:ℝ)/1000000000000000 := hle

example : Real.log ((2687:ℝ)/(2686:ℝ)) ≤ (372231532310:ℝ)/1000000000000000 := by
  have hq : (2687:ℝ)/(2686:ℝ) = 1 + (1:ℝ)/(2686:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2686:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2686:ℝ))^(k+1) / (k+1)) = (1561221259349461:ℝ)/(4194220864814345280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1561221259349461:ℝ)/(4194220864814345280:ℝ) ≤ (372231532310:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2687:ℝ)/(2686:ℝ))
      = Real.log (1 + (1:ℝ)/(2686:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2686:ℝ))^(k+1) / (k+1) := hL
    _ = (1561221259349461:ℝ)/(4194220864814345280:ℝ) := hV
    _ ≤ (372231532310:ℝ)/1000000000000000 := hle

example : Real.log ((2689:ℝ)/(2688:ℝ)) ≤ (371954625826:ℝ)/1000000000000000 := by
  have hq : (2689:ℝ)/(2688:ℝ) = 1 + (1:ℝ)/(2688:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2688:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2688:ℝ))^(k+1) / (k+1)) = (260979437318881:ℝ)/(701643209142435840:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (260979437318881:ℝ)/(701643209142435840:ℝ) ≤ (371954625826:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2689:ℝ)/(2688:ℝ))
      = Real.log (1 + (1:ℝ)/(2688:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2688:ℝ))^(k+1) / (k+1) := hL
    _ = (260979437318881:ℝ)/(701643209142435840:ℝ) := hV
    _ ≤ (371954625826:ℝ)/1000000000000000 := hle

example : Real.log ((2693:ℝ)/(2692:ℝ)) ≤ (371402046982:ℝ)/1000000000000000 := by
  have hq : (2693:ℝ)/(2692:ℝ) = 1 + (1:ℝ)/(2692:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2692:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2692:ℝ))^(k+1) / (k+1)) = (196902322389377:ℝ)/(530159496939237120:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (196902322389377:ℝ)/(530159496939237120:ℝ) ≤ (371402046982:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2693:ℝ)/(2692:ℝ))
      = Real.log (1 + (1:ℝ)/(2692:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2692:ℝ))^(k+1) / (k+1) := hL
    _ = (196902322389377:ℝ)/(530159496939237120:ℝ) := hV
    _ ≤ (371402046982:ℝ)/1000000000000000 := hle

example : Real.log ((2699:ℝ)/(2698:ℝ)) ≤ (370576250305:ℝ)/1000000000000000 := by
  have hq : (2699:ℝ)/(2698:ℝ) = 1 + (1:ℝ)/(2698:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2698:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2698:ℝ))^(k+1) / (k+1)) = (1589309809594411:ℝ)/(4288752472110479040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1589309809594411:ℝ)/(4288752472110479040:ℝ) ≤ (370576250305:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2699:ℝ)/(2698:ℝ))
      = Real.log (1 + (1:ℝ)/(2698:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2698:ℝ))^(k+1) / (k+1) := hL
    _ = (1589309809594411:ℝ)/(4288752472110479040:ℝ) := hV
    _ ≤ (370576250305:ℝ)/1000000000000000 := hle

example : Real.log ((2707:ℝ)/(2706:ℝ)) ≤ (369480883569:ℝ)/1000000000000000 := by
  have hq : (2707:ℝ)/(2706:ℝ) = 1 + (1:ℝ)/(2706:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2706:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2706:ℝ))^(k+1) / (k+1)) = (536081641583237:ℝ)/(1450904946439037760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (536081641583237:ℝ)/(1450904946439037760:ℝ) ≤ (369480883569:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2707:ℝ)/(2706:ℝ))
      = Real.log (1 + (1:ℝ)/(2706:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2706:ℝ))^(k+1) / (k+1) := hL
    _ = (536081641583237:ℝ)/(1450904946439037760:ℝ) := hV
    _ ≤ (369480883569:ℝ)/1000000000000000 := hle

example : Real.log ((2713:ℝ)/(2712:ℝ)) ≤ (368663598647:ℝ)/1000000000000000 := by
  have hq : (2713:ℝ)/(2712:ℝ) = 1 + (1:ℝ)/(2712:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2712:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2712:ℝ))^(k+1) / (k+1)) = (270426151950211:ℝ)/(733530928856924160:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (270426151950211:ℝ)/(733530928856924160:ℝ) ≤ (368663598647:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2713:ℝ)/(2712:ℝ))
      = Real.log (1 + (1:ℝ)/(2712:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2712:ℝ))^(k+1) / (k+1) := hL
    _ = (270426151950211:ℝ)/(733530928856924160:ℝ) := hV
    _ ≤ (368663598647:ℝ)/1000000000000000 := hle

example : Real.log ((2719:ℝ)/(2718:ℝ)) ≤ (367849921383:ℝ)/1000000000000000 := by
  have hq : (2719:ℝ)/(2718:ℝ) = 1 + (1:ℝ)/(2718:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2718:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2718:ℝ))^(k+1) / (k+1)) = (545654736672887:ℝ)/(1483362384918655680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (545654736672887:ℝ)/(1483362384918655680:ℝ) ≤ (367849921383:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2719:ℝ)/(2718:ℝ))
      = Real.log (1 + (1:ℝ)/(2718:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2718:ℝ))^(k+1) / (k+1) := hL
    _ = (545654736672887:ℝ)/(1483362384918655680:ℝ) := hV
    _ ≤ (367849921383:ℝ)/1000000000000000 := hle

example : Real.log ((2729:ℝ)/(2728:ℝ)) ≤ (366501744987:ℝ)/1000000000000000 := by
  have hq : (2729:ℝ)/(2728:ℝ) = 1 + (1:ℝ)/(2728:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2728:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2728:ℝ))^(k+1) / (k+1)) = (830594662050893:ℝ)/(2266277510037995520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (830594662050893:ℝ)/(2266277510037995520:ℝ) ≤ (366501744987:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2729:ℝ)/(2728:ℝ))
      = Real.log (1 + (1:ℝ)/(2728:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2728:ℝ))^(k+1) / (k+1) := hL
    _ = (830594662050893:ℝ)/(2266277510037995520:ℝ) := hV
    _ ≤ (366501744987:ℝ)/1000000000000000 := hle

example : Real.log ((2749:ℝ)/(2748:ℝ)) ≤ (363834823007:ℝ)/1000000000000000 := by
  have hq : (2749:ℝ)/(2748:ℝ) = 1 + (1:ℝ)/(2748:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2748:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2748:ℝ))^(k+1) / (k+1)) = (142537098530003:ℝ)/(391763210988049920:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (142537098530003:ℝ)/(391763210988049920:ℝ) ≤ (363834823007:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2749:ℝ)/(2748:ℝ))
      = Real.log (1 + (1:ℝ)/(2748:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2748:ℝ))^(k+1) / (k+1) := hL
    _ = (142537098530003:ℝ)/(391763210988049920:ℝ) := hV
    _ ≤ (363834823007:ℝ)/1000000000000000 := hle

example : Real.log ((2753:ℝ)/(2752:ℝ)) ≤ (363306089375:ℝ)/1000000000000000 := by
  have hq : (2753:ℝ)/(2752:ℝ) = 1 + (1:ℝ)/(2752:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2752:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2752:ℝ))^(k+1) / (k+1)) = (860213163304883:ℝ)/(2367736705953300480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (860213163304883:ℝ)/(2367736705953300480:ℝ) ≤ (363306089375:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2753:ℝ)/(2752:ℝ))
      = Real.log (1 + (1:ℝ)/(2752:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2752:ℝ))^(k+1) / (k+1) := hL
    _ = (860213163304883:ℝ)/(2367736705953300480:ℝ) := hV
    _ ≤ (363306089375:ℝ)/1000000000000000 := hle

example : Real.log ((2767:ℝ)/(2766:ℝ)) ≤ (361467562224:ℝ)/1000000000000000 := by
  have hq : (2767:ℝ)/(2766:ℝ) = 1 + (1:ℝ)/(2766:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2766:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2766:ℝ))^(k+1) / (k+1)) = (585234889255487:ℝ)/(1619052303496685760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (585234889255487:ℝ)/(1619052303496685760:ℝ) ≤ (361467562224:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2767:ℝ)/(2766:ℝ))
      = Real.log (1 + (1:ℝ)/(2766:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2766:ℝ))^(k+1) / (k+1) := hL
    _ = (585234889255487:ℝ)/(1619052303496685760:ℝ) := hV
    _ ≤ (361467562224:ℝ)/1000000000000000 := hle

example : Real.log ((2777:ℝ)/(2776:ℝ)) ≤ (360165680106:ℝ)/1000000000000000 := by
  have hq : (2777:ℝ)/(2776:ℝ) = 1 + (1:ℝ)/(2776:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2776:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2776:ℝ))^(k+1) / (k+1)) = (890616824080793:ℝ)/(2472797585329520640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (890616824080793:ℝ)/(2472797585329520640:ℝ) ≤ (360165680106:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2777:ℝ)/(2776:ℝ))
      = Real.log (1 + (1:ℝ)/(2776:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2776:ℝ))^(k+1) / (k+1) := hL
    _ = (890616824080793:ℝ)/(2472797585329520640:ℝ) := hV
    _ ≤ (360165680106:ℝ)/1000000000000000 := hle

example : Real.log ((2789:ℝ)/(2788:ℝ)) ≤ (358615747076:ℝ)/1000000000000000 := by
  have hq : (2789:ℝ)/(2788:ℝ) = 1 + (1:ℝ)/(2788:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2788:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2788:ℝ))^(k+1) / (k+1)) = (226529345750567:ℝ)/(631677073855706880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (226529345750567:ℝ)/(631677073855706880:ℝ) ≤ (358615747076:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2789:ℝ)/(2788:ℝ))
      = Real.log (1 + (1:ℝ)/(2788:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2788:ℝ))^(k+1) / (k+1) := hL
    _ = (226529345750567:ℝ)/(631677073855706880:ℝ) := hV
    _ ≤ (358615747076:ℝ)/1000000000000000 := hle

example : Real.log ((2797:ℝ)/(2796:ℝ)) ≤ (357589848260:ℝ)/1000000000000000 := by
  have hq : (2797:ℝ)/(2796:ℝ) = 1 + (1:ℝ)/(2796:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2796:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2796:ℝ))^(k+1) / (k+1)) = (152760483753653:ℝ)/(427194688264957440:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (152760483753653:ℝ)/(427194688264957440:ℝ) ≤ (357589848260:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2797:ℝ)/(2796:ℝ))
      = Real.log (1 + (1:ℝ)/(2796:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2796:ℝ))^(k+1) / (k+1) := hL
    _ = (152760483753653:ℝ)/(427194688264957440:ℝ) := hV
    _ ≤ (357589848260:ℝ)/1000000000000000 := hle

example : Real.log ((2803:ℝ)/(2802:ℝ)) ≤ (356824267837:ℝ)/1000000000000000 := by
  have hq : (2803:ℝ)/(2802:ℝ) = 1 + (1:ℝ)/(2802:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2802:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2802:ℝ))^(k+1) / (k+1)) = (616304073291797:ℝ)/(1727192147074240320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (616304073291797:ℝ)/(1727192147074240320:ℝ) ≤ (356824267837:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2803:ℝ)/(2802:ℝ))
      = Real.log (1 + (1:ℝ)/(2802:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2802:ℝ))^(k+1) / (k+1) := hL
    _ = (616304073291797:ℝ)/(1727192147074240320:ℝ) := hV
    _ ≤ (356824267837:ℝ)/1000000000000000 := hle

example : Real.log ((2819:ℝ)/(2818:ℝ)) ≤ (354798655489:ℝ)/1000000000000000 := by
  have hq : (2819:ℝ)/(2818:ℝ) = 1 + (1:ℝ)/(2818:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2818:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2818:ℝ))^(k+1) / (k+1)) = (1891507919579911:ℝ)/(5331215015410607040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1891507919579911:ℝ)/(5331215015410607040:ℝ) ≤ (354798655489:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2819:ℝ)/(2818:ℝ))
      = Real.log (1 + (1:ℝ)/(2818:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2818:ℝ))^(k+1) / (k+1) := hL
    _ = (1891507919579911:ℝ)/(5331215015410607040:ℝ) := hV
    _ ≤ (354798655489:ℝ)/1000000000000000 := hle

example : Real.log ((2833:ℝ)/(2832:ℝ)) ≤ (353045016908:ℝ)/1000000000000000 := by
  have hq : (2833:ℝ)/(2832:ℝ) = 1 + (1:ℝ)/(2832:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2832:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2832:ℝ))^(k+1) / (k+1)) = (321563195228461:ℝ)/(910827741024092160:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (321563195228461:ℝ)/(910827741024092160:ℝ) ≤ (353045016908:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2833:ℝ)/(2832:ℝ))
      = Real.log (1 + (1:ℝ)/(2832:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2832:ℝ))^(k+1) / (k+1) := hL
    _ = (321563195228461:ℝ)/(910827741024092160:ℝ) := hV
    _ ≤ (353045016908:ℝ)/1000000000000000 := hle

example : Real.log ((2837:ℝ)/(2836:ℝ)) ≤ (352547156835:ℝ)/1000000000000000 := by
  have hq : (2837:ℝ)/(2836:ℝ) = 1 + (1:ℝ)/(2836:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2836:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2836:ℝ))^(k+1) / (k+1)) = (121268951101021:ℝ)/(343979376235294080:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (121268951101021:ℝ)/(343979376235294080:ℝ) ≤ (352547156835:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2837:ℝ)/(2836:ℝ))
      = Real.log (1 + (1:ℝ)/(2836:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2836:ℝ))^(k+1) / (k+1) := hL
    _ = (121268951101021:ℝ)/(343979376235294080:ℝ) := hV
    _ ≤ (352547156835:ℝ)/1000000000000000 := hle

example : Real.log ((2843:ℝ)/(2842:ℝ)) ≤ (351802993955:ℝ)/1000000000000000 := by
  have hq : (2843:ℝ)/(2842:ℝ) = 1 + (1:ℝ)/(2842:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2842:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2842:ℝ))^(k+1) / (k+1)) = (1956776183491891:ℝ)/(5562136244209056960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1956776183491891:ℝ)/(5562136244209056960:ℝ) ≤ (351802993955:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2843:ℝ)/(2842:ℝ))
      = Real.log (1 + (1:ℝ)/(2842:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2842:ℝ))^(k+1) / (k+1) := hL
    _ = (1956776183491891:ℝ)/(5562136244209056960:ℝ) := hV
    _ ≤ (351802993955:ℝ)/1000000000000000 := hle

example : Real.log ((2857:ℝ)/(2856:ℝ)) ≤ (350078771300:ℝ)/1000000000000000 := by
  have hq : (2857:ℝ)/(2856:ℝ) = 1 + (1:ℝ)/(2856:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2856:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2856:ℝ))^(k+1) / (k+1)) = (332603485364431:ℝ)/(950081846240378880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (332603485364431:ℝ)/(950081846240378880:ℝ) ≤ (350078771300:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2857:ℝ)/(2856:ℝ))
      = Real.log (1 + (1:ℝ)/(2856:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2856:ℝ))^(k+1) / (k+1) := hL
    _ = (332603485364431:ℝ)/(950081846240378880:ℝ) := hV
    _ ≤ (350078771300:ℝ)/1000000000000000 := hle

example : Real.log ((2879:ℝ)/(2878:ℝ)) ≤ (347403164864:ℝ)/1000000000000000 := by
  have hq : (2879:ℝ)/(2878:ℝ) = 1 + (1:ℝ)/(2878:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2878:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2878:ℝ))^(k+1) / (k+1)) = (2057827531428661:ℝ)/(5923456489642751040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2057827531428661:ℝ)/(5923456489642751040:ℝ) ≤ (347403164864:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2879:ℝ)/(2878:ℝ))
      = Real.log (1 + (1:ℝ)/(2878:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2878:ℝ))^(k+1) / (k+1) := hL
    _ = (2057827531428661:ℝ)/(5923456489642751040:ℝ) := hV
    _ ≤ (347403164864:ℝ)/1000000000000000 := hle

example : Real.log ((2887:ℝ)/(2886:ℝ)) ≤ (346440329120:ℝ)/1000000000000000 := by
  have hq : (2887:ℝ)/(2886:ℝ) = 1 + (1:ℝ)/(2886:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2886:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2886:ℝ))^(k+1) / (k+1)) = (693601584023987:ℝ)/(2002080952260941760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (693601584023987:ℝ)/(2002080952260941760:ℝ) ≤ (346440329120:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2887:ℝ)/(2886:ℝ))
      = Real.log (1 + (1:ℝ)/(2886:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2886:ℝ))^(k+1) / (k+1) := hL
    _ = (693601584023987:ℝ)/(2002080952260941760:ℝ) := hV
    _ ≤ (346440329120:ℝ)/1000000000000000 := hle

example : Real.log ((2897:ℝ)/(2896:ℝ)) ≤ (345244263745:ℝ)/1000000000000000 := by
  have hq : (2897:ℝ)/(2896:ℝ) = 1 + (1:ℝ)/(2896:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2896:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2896:ℝ))^(k+1) / (k+1)) = (1054898119547543:ℝ)/(3055512372919664640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1054898119547543:ℝ)/(3055512372919664640:ℝ) ≤ (345244263745:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2897:ℝ)/(2896:ℝ))
      = Real.log (1 + (1:ℝ)/(2896:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2896:ℝ))^(k+1) / (k+1) := hL
    _ = (1054898119547543:ℝ)/(3055512372919664640:ℝ) := hV
    _ ≤ (345244263745:ℝ)/1000000000000000 := hle

example : Real.log ((2903:ℝ)/(2902:ℝ)) ≤ (344530580498:ℝ)/1000000000000000 := by
  have hq : (2903:ℝ)/(2902:ℝ) = 1 + (1:ℝ)/(2902:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2902:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2902:ℝ))^(k+1) / (k+1)) = (2127335909756641:ℝ)/(6174592416990960960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2127335909756641:ℝ)/(6174592416990960960:ℝ) ≤ (344530580498:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2903:ℝ)/(2902:ℝ))
      = Real.log (1 + (1:ℝ)/(2902:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2902:ℝ))^(k+1) / (k+1) := hL
    _ = (2127335909756641:ℝ)/(6174592416990960960:ℝ) := hV
    _ ≤ (344530580498:ℝ)/1000000000000000 := hle

example : Real.log ((2909:ℝ)/(2908:ℝ)) ≤ (343819841793:ℝ)/1000000000000000 := by
  have hq : (2909:ℝ)/(2908:ℝ) = 1 + (1:ℝ)/(2908:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2908:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2908:ℝ))^(k+1) / (k+1)) = (536246178770509:ℝ)/(1559671995589685760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (536246178770509:ℝ)/(1559671995589685760:ℝ) ≤ (343819841793:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2909:ℝ)/(2908:ℝ))
      = Real.log (1 + (1:ℝ)/(2908:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2908:ℝ))^(k+1) / (k+1) := hL
    _ = (536246178770509:ℝ)/(1559671995589685760:ℝ) := hV
    _ ≤ (343819841793:ℝ)/1000000000000000 := hle

example : Real.log ((2917:ℝ)/(2916:ℝ)) ≤ (342876739174:ℝ)/1000000000000000 := by
  have hq : (2917:ℝ)/(2916:ℝ) = 1 + (1:ℝ)/(2916:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2916:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2916:ℝ))^(k+1) / (k+1)) = (90361958396389:ℝ)/(263540649081150720:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (90361958396389:ℝ)/(263540649081150720:ℝ) ≤ (342876739174:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2917:ℝ)/(2916:ℝ))
      = Real.log (1 + (1:ℝ)/(2916:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2916:ℝ))^(k+1) / (k+1) := hL
    _ = (90361958396389:ℝ)/(263540649081150720:ℝ) := hV
    _ ≤ (342876739174:ℝ)/1000000000000000 := hle

example : Real.log ((2927:ℝ)/(2926:ℝ)) ≤ (341705111818:ℝ)/1000000000000000 := by
  have hq : (2927:ℝ)/(2926:ℝ) = 1 + (1:ℝ)/(2926:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2926:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2926:ℝ))^(k+1) / (k+1)) = (2198590461368461:ℝ)/(6434174922589001280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2198590461368461:ℝ)/(6434174922589001280:ℝ) ≤ (341705111818:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2927:ℝ)/(2926:ℝ))
      = Real.log (1 + (1:ℝ)/(2926:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2926:ℝ))^(k+1) / (k+1) := hL
    _ = (2198590461368461:ℝ)/(6434174922589001280:ℝ) := hV
    _ ≤ (341705111818:ℝ)/1000000000000000 := hle

example : Real.log ((2939:ℝ)/(2938:ℝ)) ≤ (340309685096:ℝ)/1000000000000000 := by
  have hq : (2939:ℝ)/(2938:ℝ) = 1 + (1:ℝ)/(2938:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2938:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2938:ℝ))^(k+1) / (k+1)) = (2234881606141411:ℝ)/(6567199536267215040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2234881606141411:ℝ)/(6567199536267215040:ℝ) ≤ (340309685096:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2939:ℝ)/(2938:ℝ))
      = Real.log (1 + (1:ℝ)/(2938:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2938:ℝ))^(k+1) / (k+1) := hL
    _ = (2234881606141411:ℝ)/(6567199536267215040:ℝ) := hV
    _ ≤ (340309685096:ℝ)/1000000000000000 := hle

example : Real.log ((2953:ℝ)/(2952:ℝ)) ≤ (338696023561:ℝ)/1000000000000000 := by
  have hq : (2953:ℝ)/(2952:ℝ) = 1 + (1:ℝ)/(2952:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2952:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2952:ℝ))^(k+1) / (k+1)) = (379631173978711:ℝ)/(1120861030457180160:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (379631173978711:ℝ)/(1120861030457180160:ℝ) ≤ (338696023561:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2953:ℝ)/(2952:ℝ))
      = Real.log (1 + (1:ℝ)/(2952:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2952:ℝ))^(k+1) / (k+1) := hL
    _ = (379631173978711:ℝ)/(1120861030457180160:ℝ) := hV
    _ ≤ (338696023561:ℝ)/1000000000000000 := hle

example : Real.log ((2957:ℝ)/(2956:ℝ)) ≤ (338237784386:ℝ)/1000000000000000 := by
  have hq : (2957:ℝ)/(2956:ℝ) = 1 + (1:ℝ)/(2956:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2956:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2956:ℝ))^(k+1) / (k+1)) = (572539603369459:ℝ)/(1692713321223928320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (572539603369459:ℝ)/(1692713321223928320:ℝ) ≤ (338237784386:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2957:ℝ)/(2956:ℝ))
      = Real.log (1 + (1:ℝ)/(2956:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2956:ℝ))^(k+1) / (k+1) := hL
    _ = (572539603369459:ℝ)/(1692713321223928320:ℝ) := hV
    _ ≤ (338237784386:ℝ)/1000000000000000 := hle

example : Real.log ((2963:ℝ)/(2962:ℝ)) ≤ (337552745823:ℝ)/1000000000000000 := by
  have hq : (2963:ℝ)/(2962:ℝ) = 1 + (1:ℝ)/(2962:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2962:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2962:ℝ))^(k+1) / (k+1)) = (2308809872229391:ℝ)/(6839849181534144960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2308809872229391:ℝ)/(6839849181534144960:ℝ) ≤ (337552745823:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2963:ℝ)/(2962:ℝ))
      = Real.log (1 + (1:ℝ)/(2962:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2962:ℝ))^(k+1) / (k+1) := hL
    _ = (2308809872229391:ℝ)/(6839849181534144960:ℝ) := hV
    _ ≤ (337552745823:ℝ)/1000000000000000 := hle

example : Real.log ((2969:ℝ)/(2968:ℝ)) ≤ (336870476490:ℝ)/1000000000000000 := by
  have hq : (2969:ℝ)/(2968:ℝ) = 1 + (1:ℝ)/(2968:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2968:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2968:ℝ))^(k+1) / (k+1)) = (1163787512648393:ℝ)/(3454703198626283520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1163787512648393:ℝ)/(3454703198626283520:ℝ) ≤ (336870476490:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2969:ℝ)/(2968:ℝ))
      = Real.log (1 + (1:ℝ)/(2968:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2968:ℝ))^(k+1) / (k+1) := hL
    _ = (1163787512648393:ℝ)/(3454703198626283520:ℝ) := hV
    _ ≤ (336870476490:ℝ)/1000000000000000 := hle

example : Real.log ((2999:ℝ)/(2998:ℝ)) ≤ (333500086468:ℝ)/1000000000000000 := by
  have hq : (2999:ℝ)/(2998:ℝ) = 1 + (1:ℝ)/(2998:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(2998:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2998:ℝ))^(k+1) / (k+1)) = (2423122376438161:ℝ)/(7265732378407199040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2423122376438161:ℝ)/(7265732378407199040:ℝ) ≤ (333500086468:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((2999:ℝ)/(2998:ℝ))
      = Real.log (1 + (1:ℝ)/(2998:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(2998:ℝ))^(k+1) / (k+1) := hL
    _ = (2423122376438161:ℝ)/(7265732378407199040:ℝ) := hV
    _ ≤ (333500086468:ℝ)/1000000000000000 := hle

example : Real.log ((3019:ℝ)/(3018:ℝ)) ≤ (331290379046:ℝ)/1000000000000000 := by
  have hq : (3019:ℝ)/(3018:ℝ) = 1 + (1:ℝ)/(3018:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3018:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3018:ℝ))^(k+1) / (k+1)) = (829478246634137:ℝ)/(2503780064565295680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (829478246634137:ℝ)/(2503780064565295680:ℝ) ≤ (331290379046:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3019:ℝ)/(3018:ℝ))
      = Real.log (1 + (1:ℝ)/(3018:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3018:ℝ))^(k+1) / (k+1) := hL
    _ = (829478246634137:ℝ)/(2503780064565295680:ℝ) := hV
    _ ≤ (331290379046:ℝ)/1000000000000000 := hle

example : Real.log ((3023:ℝ)/(3022:ℝ)) ≤ (330851946775:ℝ)/1000000000000000 := by
  have hq : (3023:ℝ)/(3022:ℝ) = 1 + (1:ℝ)/(3022:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3022:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3022:ℝ))^(k+1) / (k+1)) = (2501654036110141:ℝ)/(7561249255169808960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2501654036110141:ℝ)/(7561249255169808960:ℝ) ≤ (330851946775:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3023:ℝ)/(3022:ℝ))
      = Real.log (1 + (1:ℝ)/(3022:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3022:ℝ))^(k+1) / (k+1) := hL
    _ = (2501654036110141:ℝ)/(7561249255169808960:ℝ) := hV
    _ ≤ (330851946775:ℝ)/1000000000000000 := hle

example : Real.log ((3037:ℝ)/(3036:ℝ)) ≤ (329326530230:ℝ)/1000000000000000 := by
  have hq : (3037:ℝ)/(3036:ℝ) = 1 + (1:ℝ)/(3036:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3036:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3036:ℝ))^(k+1) / (k+1)) = (212361391919903:ℝ)/(644835360736765440:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (212361391919903:ℝ)/(644835360736765440:ℝ) ≤ (329326530230:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3037:ℝ)/(3036:ℝ))
      = Real.log (1 + (1:ℝ)/(3036:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3036:ℝ))^(k+1) / (k+1) := hL
    _ = (212361391919903:ℝ)/(644835360736765440:ℝ) := hV
    _ ≤ (329326530230:ℝ)/1000000000000000 := hle

example : Real.log ((3049:ℝ)/(3048:ℝ)) ≤ (328030181719:ℝ)/1000000000000000 := by
  have hq : (3049:ℝ)/(3048:ℝ) = 1 + (1:ℝ)/(3048:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3048:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3048:ℝ))^(k+1) / (k+1)) = (431477965425631:ℝ)/(1315360565805219840:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (431477965425631:ℝ)/(1315360565805219840:ℝ) ≤ (328030181719:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3049:ℝ)/(3048:ℝ))
      = Real.log (1 + (1:ℝ)/(3048:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3048:ℝ))^(k+1) / (k+1) := hL
    _ = (431477965425631:ℝ)/(1315360565805219840:ℝ) := hV
    _ ≤ (328030181719:ℝ)/1000000000000000 := hle

example : Real.log ((3067:ℝ)/(3066:ℝ)) ≤ (326104682494:ℝ)/1000000000000000 := by
  have hq : (3067:ℝ)/(3066:ℝ) = 1 + (1:ℝ)/(3066:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3066:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3066:ℝ))^(k+1) / (k+1)) = (883522853136737:ℝ)/(2709322805133725760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (883522853136737:ℝ)/(2709322805133725760:ℝ) ≤ (326104682494:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3067:ℝ)/(3066:ℝ))
      = Real.log (1 + (1:ℝ)/(3066:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3066:ℝ))^(k+1) / (k+1) := hL
    _ = (883522853136737:ℝ)/(2709322805133725760:ℝ) := hV
    _ ≤ (326104682494:ℝ)/1000000000000000 := hle

example : Real.log ((3079:ℝ)/(3078:ℝ)) ≤ (324833525677:ℝ)/1000000000000000 := by
  have hq : (3079:ℝ)/(3078:ℝ) = 1 + (1:ℝ)/(3078:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3078:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3078:ℝ))^(k+1) / (k+1)) = (897436901810387:ℝ)/(2762759477930143680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (897436901810387:ℝ)/(2762759477930143680:ℝ) ≤ (324833525677:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3079:ℝ)/(3078:ℝ))
      = Real.log (1 + (1:ℝ)/(3078:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3078:ℝ))^(k+1) / (k+1) := hL
    _ = (897436901810387:ℝ)/(2762759477930143680:ℝ) := hV
    _ ≤ (324833525677:ℝ)/1000000000000000 := hle

example : Real.log ((3083:ℝ)/(3082:ℝ)) ≤ (324412006091:ℝ)/1000000000000000 := by
  have hq : (3083:ℝ)/(3082:ℝ) = 1 + (1:ℝ)/(3082:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3082:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3082:ℝ))^(k+1) / (k+1)) = (2706333697798891:ℝ)/(8342273550301152960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2706333697798891:ℝ)/(8342273550301152960:ℝ) ≤ (324412006091:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3083:ℝ)/(3082:ℝ))
      = Real.log (1 + (1:ℝ)/(3082:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3082:ℝ))^(k+1) / (k+1) := hL
    _ = (2706333697798891:ℝ)/(8342273550301152960:ℝ) := hV
    _ ≤ (324412006091:ℝ)/1000000000000000 := hle

example : Real.log ((3089:ℝ)/(3088:ℝ)) ≤ (323781773916:ℝ)/1000000000000000 := by
  have hq : (3089:ℝ)/(3088:ℝ) = 1 + (1:ℝ)/(3088:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3088:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3088:ℝ))^(k+1) / (k+1)) = (1363735404339143:ℝ)/(4211896759505387520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1363735404339143:ℝ)/(4211896759505387520:ℝ) ≤ (323781773916:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3089:ℝ)/(3088:ℝ))
      = Real.log (1 + (1:ℝ)/(3088:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3088:ℝ))^(k+1) / (k+1) := hL
    _ = (1363735404339143:ℝ)/(4211896759505387520:ℝ) := hV
    _ ≤ (323781773916:ℝ)/1000000000000000 := hle

example : Real.log ((3109:ℝ)/(3108:ℝ)) ≤ (321698571217:ℝ)/1000000000000000 := by
  have hq : (3109:ℝ)/(3108:ℝ) = 1 + (1:ℝ)/(3108:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3108:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3108:ℝ))^(k+1) / (k+1)) = (116617625867689:ℝ)/(362505886883400960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (116617625867689:ℝ)/(362505886883400960:ℝ) ≤ (321698571217:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3109:ℝ)/(3108:ℝ))
      = Real.log (1 + (1:ℝ)/(3108:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3108:ℝ))^(k+1) / (k+1) := hL
    _ = (116617625867689:ℝ)/(362505886883400960:ℝ) := hV
    _ ≤ (321698571217:ℝ)/1000000000000000 := hle

example : Real.log ((3119:ℝ)/(3118:ℝ)) ≤ (320666990083:ℝ)/1000000000000000 := by
  have hq : (3119:ℝ)/(3118:ℝ) = 1 + (1:ℝ)/(3118:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3118:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3118:ℝ))^(k+1) / (k+1)) = (2835019590663661:ℝ)/(8841008517726527040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2835019590663661:ℝ)/(8841008517726527040:ℝ) ≤ (320666990083:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3119:ℝ)/(3118:ℝ))
      = Real.log (1 + (1:ℝ)/(3118:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3118:ℝ))^(k+1) / (k+1) := hL
    _ = (2835019590663661:ℝ)/(8841008517726527040:ℝ) := hV
    _ ≤ (320666990083:ℝ)/1000000000000000 := hle

example : Real.log ((3137:ℝ)/(3136:ℝ)) ≤ (318826720381:ℝ)/1000000000000000 := by
  have hq : (3137:ℝ)/(3136:ℝ) = 1 + (1:ℝ)/(3136:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3136:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3136:ℝ))^(k+1) / (k+1)) = (1450528415425043:ℝ)/(4549582336441712640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1450528415425043:ℝ)/(4549582336441712640:ℝ) ≤ (318826720381:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3137:ℝ)/(3136:ℝ))
      = Real.log (1 + (1:ℝ)/(3136:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3136:ℝ))^(k+1) / (k+1) := hL
    _ = (1450528415425043:ℝ)/(4549582336441712640:ℝ) := hV
    _ ≤ (318826720381:ℝ)/1000000000000000 := hle

example : Real.log ((3163:ℝ)/(3162:ℝ)) ≤ (316205536233:ℝ)/1000000000000000 := by
  have hq : (3163:ℝ)/(3162:ℝ) = 1 + (1:ℝ)/(3162:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3162:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3162:ℝ))^(k+1) / (k+1)) = (999490791917297:ℝ)/(3160889603101408320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (999490791917297:ℝ)/(3160889603101408320:ℝ) ≤ (316205536233:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3163:ℝ)/(3162:ℝ))
      = Real.log (1 + (1:ℝ)/(3162:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3162:ℝ))^(k+1) / (k+1) := hL
    _ = (999490791917297:ℝ)/(3160889603101408320:ℝ) := hV
    _ ≤ (316205536233:ℝ)/1000000000000000 := hle

example : Real.log ((3167:ℝ)/(3166:ℝ)) ≤ (315806097684:ℝ)/1000000000000000 := by
  have hq : (3167:ℝ)/(3166:ℝ) = 1 + (1:ℝ)/(3166:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3166:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3166:ℝ))^(k+1) / (k+1)) = (3013674328091461:ℝ)/(9542799680590217280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3013674328091461:ℝ)/(9542799680590217280:ℝ) ≤ (315806097684:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3167:ℝ)/(3166:ℝ))
      = Real.log (1 + (1:ℝ)/(3166:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3166:ℝ))^(k+1) / (k+1) := hL
    _ = (3013674328091461:ℝ)/(9542799680590217280:ℝ) := hV
    _ ≤ (315806097684:ℝ)/1000000000000000 := hle

example : Real.log ((3169:ℝ)/(3168:ℝ)) ≤ (315606756606:ℝ)/1000000000000000 := by
  have hq : (3169:ℝ)/(3168:ℝ) = 1 + (1:ℝ)/(3168:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3168:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3168:ℝ))^(k+1) / (k+1)) = (503549490719881:ℝ)/(1595496548102307840:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (503549490719881:ℝ)/(1595496548102307840:ℝ) ≤ (315606756606:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3169:ℝ)/(3168:ℝ))
      = Real.log (1 + (1:ℝ)/(3168:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3168:ℝ))^(k+1) / (k+1) := hL
    _ = (503549490719881:ℝ)/(1595496548102307840:ℝ) := hV
    _ ≤ (315606756606:ℝ)/1000000000000000 := hle

example : Real.log ((3187:ℝ)/(3186:ℝ)) ≤ (313823947344:ℝ)/1000000000000000 := by
  have hq : (3187:ℝ)/(3186:ℝ) = 1 + (1:ℝ)/(3186:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3186:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3186:ℝ))^(k+1) / (k+1)) = (1030184326385237:ℝ)/(3282682329085181760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1030184326385237:ℝ)/(3282682329085181760:ℝ) ≤ (313823947344:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3187:ℝ)/(3186:ℝ))
      = Real.log (1 + (1:ℝ)/(3186:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3186:ℝ))^(k+1) / (k+1) := hL
    _ = (1030184326385237:ℝ)/(3282682329085181760:ℝ) := hV
    _ ≤ (313823947344:ℝ)/1000000000000000 := hle

example : Real.log ((3203:ℝ)/(3202:ℝ)) ≤ (312256052500:ℝ)/1000000000000000 := by
  have hq : (3203:ℝ)/(3202:ℝ) = 1 + (1:ℝ)/(3202:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3202:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3202:ℝ))^(k+1) / (k+1)) = (3153107356200391:ℝ)/(10097826226183680960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3153107356200391:ℝ)/(10097826226183680960:ℝ) ≤ (312256052500:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3203:ℝ)/(3202:ℝ))
      = Real.log (1 + (1:ℝ)/(3202:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3202:ℝ))^(k+1) / (k+1) := hL
    _ = (3153107356200391:ℝ)/(10097826226183680960:ℝ) := hV
    _ ≤ (312256052500:ℝ)/1000000000000000 := hle

example : Real.log ((3209:ℝ)/(3208:ℝ)) ≤ (311672123453:ℝ)/1000000000000000 := by
  have hq : (3209:ℝ)/(3208:ℝ) = 1 + (1:ℝ)/(3208:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3208:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3208:ℝ))^(k+1) / (k+1)) = (1588404164397893:ℝ)/(5096394720215531520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1588404164397893:ℝ)/(5096394720215531520:ℝ) ≤ (311672123453:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3209:ℝ)/(3208:ℝ))
      = Real.log (1 + (1:ℝ)/(3208:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3208:ℝ))^(k+1) / (k+1) := hL
    _ = (1588404164397893:ℝ)/(5096394720215531520:ℝ) := hV
    _ ≤ (311672123453:ℝ)/1000000000000000 := hle

example : Real.log ((3217:ℝ)/(3216:ℝ)) ≤ (310896940171:ℝ)/1000000000000000 := by
  have hq : (3217:ℝ)/(3216:ℝ) = 1 + (1:ℝ)/(3216:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3216:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3216:ℝ))^(k+1) / (k+1)) = (534769527951181:ℝ)/(1720086172800122880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (534769527951181:ℝ)/(1720086172800122880:ℝ) ≤ (310896940171:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3217:ℝ)/(3216:ℝ))
      = Real.log (1 + (1:ℝ)/(3216:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3216:ℝ))^(k+1) / (k+1) := hL
    _ = (534769527951181:ℝ)/(1720086172800122880:ℝ) := hV
    _ ≤ (310896940171:ℝ)/1000000000000000 := hle

example : Real.log ((3229:ℝ)/(3228:ℝ)) ≤ (309741368437:ℝ)/1000000000000000 := by
  have hq : (3229:ℝ)/(3228:ℝ) = 1 + (1:ℝ)/(3228:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3228:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3228:ℝ))^(k+1) / (k+1)) = (271398130446503:ℝ)/(876208857141265920:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (271398130446503:ℝ)/(876208857141265920:ℝ) ≤ (309741368437:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3229:ℝ)/(3228:ℝ))
      = Real.log (1 + (1:ℝ)/(3228:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3228:ℝ))^(k+1) / (k+1) := hL
    _ = (271398130446503:ℝ)/(876208857141265920:ℝ) := hV
    _ ≤ (309741368437:ℝ)/1000000000000000 := hle

example : Real.log ((3253:ℝ)/(3252:ℝ)) ≤ (307455805652:ℝ)/1000000000000000 := by
  have hq : (3253:ℝ)/(3252:ℝ) = 1 + (1:ℝ)/(3252:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3252:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3252:ℝ))^(k+1) / (k+1)) = (34945028940271:ℝ)/(113658705732893760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (34945028940271:ℝ)/(113658705732893760:ℝ) ≤ (307455805652:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3253:ℝ)/(3252:ℝ))
      = Real.log (1 + (1:ℝ)/(3252:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3252:ℝ))^(k+1) / (k+1) := hL
    _ = (34945028940271:ℝ)/(113658705732893760:ℝ) := hV
    _ ≤ (307455805652:ℝ)/1000000000000000 := hle

example : Real.log ((3257:ℝ)/(3256:ℝ)) ≤ (307078153804:ℝ)/1000000000000000 := by
  have hq : (3257:ℝ)/(3256:ℝ) = 1 + (1:ℝ)/(3256:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3256:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3256:ℝ))^(k+1) / (k+1)) = (1685629646875793:ℝ)/(5489252901916016640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1685629646875793:ℝ)/(5489252901916016640:ℝ) ≤ (307078153804:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3257:ℝ)/(3256:ℝ))
      = Real.log (1 + (1:ℝ)/(3256:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3256:ℝ))^(k+1) / (k+1) := hL
    _ = (1685629646875793:ℝ)/(5489252901916016640:ℝ) := hV
    _ ≤ (307078153804:ℝ)/1000000000000000 := hle

example : Real.log ((3259:ℝ)/(3258:ℝ)) ≤ (306889675573:ℝ)/1000000000000000 := by
  have hq : (3259:ℝ)/(3258:ℝ) = 1 + (1:ℝ)/(3258:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3258:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3258:ℝ))^(k+1) / (k+1)) = (1126516813227137:ℝ)/(3670755007090927680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1126516813227137:ℝ)/(3670755007090927680:ℝ) ≤ (306889675573:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3259:ℝ)/(3258:ℝ))
      = Real.log (1 + (1:ℝ)/(3258:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3258:ℝ))^(k+1) / (k+1) := hL
    _ = (1126516813227137:ℝ)/(3670755007090927680:ℝ) := hV
    _ ≤ (306889675573:ℝ)/1000000000000000 := hle

example : Real.log ((3299:ℝ)/(3298:ℝ)) ≤ (303168109039:ℝ)/1000000000000000 := by
  have hq : (3299:ℝ)/(3298:ℝ) = 1 + (1:ℝ)/(3298:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3298:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3298:ℝ))^(k+1) / (k+1)) = (3548607990881911:ℝ)/(11705083368271919040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3548607990881911:ℝ)/(11705083368271919040:ℝ) ≤ (303168109039:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3299:ℝ)/(3298:ℝ))
      = Real.log (1 + (1:ℝ)/(3298:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3298:ℝ))^(k+1) / (k+1) := hL
    _ = (3548607990881911:ℝ)/(11705083368271919040:ℝ) := hV
    _ ≤ (303168109039:ℝ)/1000000000000000 := hle

example : Real.log ((3307:ℝ)/(3306:ℝ)) ≤ (302434600825:ℝ)/1000000000000000 := by
  have hq : (3307:ℝ)/(3306:ℝ) = 1 + (1:ℝ)/(3306:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3306:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3306:ℝ))^(k+1) / (k+1)) = (1194388800465737:ℝ)/(3949246538637917760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1194388800465737:ℝ)/(3949246538637917760:ℝ) ≤ (302434600825:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3307:ℝ)/(3306:ℝ))
      = Real.log (1 + (1:ℝ)/(3306:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3306:ℝ))^(k+1) / (k+1) := hL
    _ = (1194388800465737:ℝ)/(3949246538637917760:ℝ) := hV
    _ ≤ (302434600825:ℝ)/1000000000000000 := hle

example : Real.log ((3313:ℝ)/(3312:ℝ)) ≤ (301886794747:ℝ)/1000000000000000 := by
  have hq : (3313:ℝ)/(3312:ℝ) = 1 + (1:ℝ)/(3312:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3312:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3312:ℝ))^(k+1) / (k+1)) = (601541731061461:ℝ)/(1992606969007964160:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (601541731061461:ℝ)/(1992606969007964160:ℝ) ≤ (301886794747:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3313:ℝ)/(3312:ℝ))
      = Real.log (1 + (1:ℝ)/(3312:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3312:ℝ))^(k+1) / (k+1) := hL
    _ = (601541731061461:ℝ)/(1992606969007964160:ℝ) := hV
    _ ≤ (301886794747:ℝ)/1000000000000000 := hle

example : Real.log ((3319:ℝ)/(3318:ℝ)) ≤ (301340969586:ℝ)/1000000000000000 := by
  have hq : (3319:ℝ)/(3318:ℝ) = 1 + (1:ℝ)/(3318:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3318:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3318:ℝ))^(k+1) / (k+1)) = (1211825507795387:ℝ)/(4021442917187935680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1211825507795387:ℝ)/(4021442917187935680:ℝ) ≤ (301340969586:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3319:ℝ)/(3318:ℝ))
      = Real.log (1 + (1:ℝ)/(3318:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3318:ℝ))^(k+1) / (k+1) := hL
    _ = (1211825507795387:ℝ)/(4021442917187935680:ℝ) := hV
    _ ≤ (301340969586:ℝ)/1000000000000000 := hle

example : Real.log ((3323:ℝ)/(3322:ℝ)) ≤ (300978181356:ℝ)/1000000000000000 := by
  have hq : (3323:ℝ)/(3322:ℝ) = 1 + (1:ℝ)/(3322:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3322:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3322:ℝ))^(k+1) / (k+1)) = (3653039842633891:ℝ)/(12137224785527328960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3653039842633891:ℝ)/(12137224785527328960:ℝ) ≤ (300978181356:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3323:ℝ)/(3322:ℝ))
      = Real.log (1 + (1:ℝ)/(3322:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3322:ℝ))^(k+1) / (k+1) := hL
    _ = (3653039842633891:ℝ)/(12137224785527328960:ℝ) := hV
    _ ≤ (300978181356:ℝ)/1000000000000000 := hle

example : Real.log ((3329:ℝ)/(3328:ℝ)) ≤ (300435633927:ℝ)/1000000000000000 := by
  have hq : (3329:ℝ)/(3328:ℝ) = 1 + (1:ℝ)/(3328:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3328:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3328:ℝ))^(k+1) / (k+1)) = (1839752022904643:ℝ)/(6123614562177515520:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1839752022904643:ℝ)/(6123614562177515520:ℝ) ≤ (300435633927:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3329:ℝ)/(3328:ℝ))
      = Real.log (1 + (1:ℝ)/(3328:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3328:ℝ))^(k+1) / (k+1) := hL
    _ = (1839752022904643:ℝ)/(6123614562177515520:ℝ) := hV
    _ ≤ (300435633927:ℝ)/1000000000000000 := hle

example : Real.log ((3343:ℝ)/(3342:ℝ)) ≤ (299177264761:ℝ)/1000000000000000 := by
  have hq : (3343:ℝ)/(3342:ℝ) = 1 + (1:ℝ)/(3342:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3342:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3342:ℝ))^(k+1) / (k+1)) = (1247270972166047:ℝ)/(4169003193368752320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1247270972166047:ℝ)/(4169003193368752320:ℝ) ≤ (299177264761:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3343:ℝ)/(3342:ℝ))
      = Real.log (1 + (1:ℝ)/(3342:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3342:ℝ))^(k+1) / (k+1) := hL
    _ = (1247270972166047:ℝ)/(4169003193368752320:ℝ) := hV
    _ ≤ (299177264761:ℝ)/1000000000000000 := hle

example : Real.log ((3347:ℝ)/(3346:ℝ)) ≤ (298819664559:ℝ)/1000000000000000 := by
  have hq : (3347:ℝ)/(3346:ℝ) = 1 + (1:ℝ)/(3346:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3346:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3346:ℝ))^(k+1) / (k+1)) = (3759759901525711:ℝ)/(12582036416831609280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3759759901525711:ℝ)/(12582036416831609280:ℝ) ≤ (298819664559:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3347:ℝ)/(3346:ℝ))
      = Real.log (1 + (1:ℝ)/(3346:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3346:ℝ))^(k+1) / (k+1) := hL
    _ = (3759759901525711:ℝ)/(12582036416831609280:ℝ) := hV
    _ ≤ (298819664559:ℝ)/1000000000000000 := hle

example : Real.log ((3359:ℝ)/(3358:ℝ)) ≤ (297751974808:ℝ)/1000000000000000 := by
  have hq : (3359:ℝ)/(3358:ℝ) = 1 + (1:ℝ)/(3358:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3358:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3358:ℝ))^(k+1) / (k+1)) = (3813988369002661:ℝ)/(12809279842660223040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3813988369002661:ℝ)/(12809279842660223040:ℝ) ≤ (297751974808:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3359:ℝ)/(3358:ℝ))
      = Real.log (1 + (1:ℝ)/(3358:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3358:ℝ))^(k+1) / (k+1) := hL
    _ = (3813988369002661:ℝ)/(12809279842660223040:ℝ) := hV
    _ ≤ (297751974808:ℝ)/1000000000000000 := hle

example : Real.log ((3373:ℝ)/(3372:ℝ)) ≤ (296515939906:ℝ)/1000000000000000 := by
  have hq : (3373:ℝ)/(3372:ℝ) = 1 + (1:ℝ)/(3372:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3372:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3372:ℝ))^(k+1) / (k+1)) = (323166164073293:ℝ)/(1089877880351854080:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (323166164073293:ℝ)/(1089877880351854080:ℝ) ≤ (296515939906:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3373:ℝ)/(3372:ℝ))
      = Real.log (1 + (1:ℝ)/(3372:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3372:ℝ))^(k+1) / (k+1) := hL
    _ = (323166164073293:ℝ)/(1089877880351854080:ℝ) := hV
    _ ≤ (296515939906:ℝ)/1000000000000000 := hle

example : Real.log ((3389:ℝ)/(3388:ℝ)) ≤ (295115835108:ℝ)/1000000000000000 := by
  have hq : (3389:ℝ)/(3388:ℝ) = 1 + (1:ℝ)/(3388:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3388:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3388:ℝ))^(k+1) / (k+1)) = (988031486488009:ℝ)/(3347944667665973760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (988031486488009:ℝ)/(3347944667665973760:ℝ) ≤ (295115835108:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3389:ℝ)/(3388:ℝ))
      = Real.log (1 + (1:ℝ)/(3388:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3388:ℝ))^(k+1) / (k+1) := hL
    _ = (988031486488009:ℝ)/(3347944667665973760:ℝ) := hV
    _ ≤ (295115835108:ℝ)/1000000000000000 := hle

example : Real.log ((3407:ℝ)/(3406:ℝ)) ≤ (293556438334:ℝ)/1000000000000000 := by
  have hq : (3407:ℝ)/(3406:ℝ) = 1 + (1:ℝ)/(3406:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3406:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3406:ℝ))^(k+1) / (k+1)) = (4036789306238461:ℝ)/(13751322672949193280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4036789306238461:ℝ)/(13751322672949193280:ℝ) ≤ (293556438334:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3407:ℝ)/(3406:ℝ))
      = Real.log (1 + (1:ℝ)/(3406:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3406:ℝ))^(k+1) / (k+1) := hL
    _ = (4036789306238461:ℝ)/(13751322672949193280:ℝ) := hV
    _ ≤ (293556438334:ℝ)/1000000000000000 := hle

example : Real.log ((3413:ℝ)/(3412:ℝ)) ≤ (293040295139:ℝ)/1000000000000000 := by
  have hq : (3413:ℝ)/(3412:ℝ) = 1 + (1:ℝ)/(3412:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3412:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3412:ℝ))^(k+1) / (k+1)) = (254081899548751:ℝ)/(867054476005426560:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (254081899548751:ℝ)/(867054476005426560:ℝ) ≤ (293040295139:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3413:ℝ)/(3412:ℝ))
      = Real.log (1 + (1:ℝ)/(3412:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3412:ℝ))^(k+1) / (k+1) := hL
    _ = (254081899548751:ℝ)/(867054476005426560:ℝ) := hV
    _ ≤ (293040295139:ℝ)/1000000000000000 := hle

example : Real.log ((3457:ℝ)/(3456:ℝ)) ≤ (289309997680:ℝ)/1000000000000000 := by
  have hq : (3457:ℝ)/(3456:ℝ) = 1 + (1:ℝ)/(3456:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3456:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3456:ℝ))^(k+1) / (k+1)) = (713184860155681:ℝ)/(2465123451933818880:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (713184860155681:ℝ)/(2465123451933818880:ℝ) ≤ (289309997680:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3457:ℝ)/(3456:ℝ))
      = Real.log (1 + (1:ℝ)/(3456:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3456:ℝ))^(k+1) / (k+1) := hL
    _ = (713184860155681:ℝ)/(2465123451933818880:ℝ) := hV
    _ ≤ (289309997680:ℝ)/1000000000000000 := hle

example : Real.log ((3463:ℝ)/(3462:ℝ)) ≤ (288808666269:ℝ)/1000000000000000 := by
  have hq : (3463:ℝ)/(3462:ℝ) = 1 + (1:ℝ)/(3462:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3462:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3462:ℝ))^(k+1) / (k+1)) = (1436301250678547:ℝ)/(4973193045906448320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1436301250678547:ℝ)/(4973193045906448320:ℝ) ≤ (288808666269:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3463:ℝ)/(3462:ℝ))
      = Real.log (1 + (1:ℝ)/(3462:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3462:ℝ))^(k+1) / (k+1) := hL
    _ = (1436301250678547:ℝ)/(4973193045906448320:ℝ) := hV
    _ ≤ (288808666269:ℝ)/1000000000000000 := hle

example : Real.log ((3499:ℝ)/(3498:ℝ)) ≤ (285836789142:ℝ)/1000000000000000 := by
  have hq : (3499:ℝ)/(3498:ℝ) = 1 + (1:ℝ)/(3498:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3498:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3498:ℝ))^(k+1) / (k+1)) = (1496983971948137:ℝ)/(5237198390202799680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1496983971948137:ℝ)/(5237198390202799680:ℝ) ≤ (285836789142:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3499:ℝ)/(3498:ℝ))
      = Real.log (1 + (1:ℝ)/(3498:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3498:ℝ))^(k+1) / (k+1) := hL
    _ = (1496983971948137:ℝ)/(5237198390202799680:ℝ) := hV
    _ ≤ (285836789142:ℝ)/1000000000000000 := hle

example : Real.log ((3517:ℝ)/(3516:ℝ)) ≤ (284373668916:ℝ)/1000000000000000 := by
  have hq : (3517:ℝ)/(3516:ℝ) = 1 + (1:ℝ)/(3516:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3516:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3516:ℝ))^(k+1) / (k+1)) = (382009111708403:ℝ)/(1343335032269821440:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (382009111708403:ℝ)/(1343335032269821440:ℝ) ≤ (284373668916:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3517:ℝ)/(3516:ℝ))
      = Real.log (1 + (1:ℝ)/(3516:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3516:ℝ))^(k+1) / (k+1) := hL
    _ = (382009111708403:ℝ)/(1343335032269821440:ℝ) := hV
    _ ≤ (284373668916:ℝ)/1000000000000000 := hle

example : Real.log ((3527:ℝ)/(3526:ℝ)) ≤ (283567278238:ℝ)/1000000000000000 := by
  have hq : (3527:ℝ)/(3526:ℝ) = 1 + (1:ℝ)/(3526:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3526:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3526:ℝ))^(k+1) / (k+1)) = (4636485535695961:ℝ)/(16350566132068841280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4636485535695961:ℝ)/(16350566132068841280:ℝ) ≤ (283567278238:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3527:ℝ)/(3526:ℝ))
      = Real.log (1 + (1:ℝ)/(3526:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3526:ℝ))^(k+1) / (k+1) := hL
    _ = (4636485535695961:ℝ)/(16350566132068841280:ℝ) := hV
    _ ≤ (283567278238:ℝ)/1000000000000000 := hle

example : Real.log ((3533:ℝ)/(3532:ℝ)) ≤ (283085635296:ℝ)/1000000000000000 := by
  have hq : (3533:ℝ)/(3532:ℝ) = 1 + (1:ℝ)/(3532:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3532:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3532:ℝ))^(k+1) / (k+1)) = (1167031477992379:ℝ)/(4122538668477258240:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1167031477992379:ℝ)/(4122538668477258240:ℝ) ≤ (283085635296:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3533:ℝ)/(3532:ℝ))
      = Real.log (1 + (1:ℝ)/(3532:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3532:ℝ))^(k+1) / (k+1) := hL
    _ = (1167031477992379:ℝ)/(4122538668477258240:ℝ) := hV
    _ ≤ (283085635296:ℝ)/1000000000000000 := hle

example : Real.log ((3539:ℝ)/(3538:ℝ)) ≤ (282605625734:ℝ)/1000000000000000 := by
  have hq : (3539:ℝ)/(3538:ℝ) = 1 + (1:ℝ)/(3538:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3538:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3538:ℝ))^(k+1) / (k+1)) = (4699927953188911:ℝ)/(16630694951673455040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4699927953188911:ℝ)/(16630694951673455040:ℝ) ≤ (282605625734:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3539:ℝ)/(3538:ℝ))
      = Real.log (1 + (1:ℝ)/(3538:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3538:ℝ))^(k+1) / (k+1) := hL
    _ = (4699927953188911:ℝ)/(16630694951673455040:ℝ) := hV
    _ ≤ (282605625734:ℝ)/1000000000000000 := hle

example : Real.log ((3547:ℝ)/(3546:ℝ)) ≤ (281968139470:ℝ)/1000000000000000 := by
  have hq : (3547:ℝ)/(3546:ℝ) = 1 + (1:ℝ)/(3546:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3546:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3546:ℝ))^(k+1) / (k+1)) = (1580861034642737:ℝ)/(5606523622214429760:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1580861034642737:ℝ)/(5606523622214429760:ℝ) ≤ (281968139470:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3547:ℝ)/(3546:ℝ))
      = Real.log (1 + (1:ℝ)/(3546:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3546:ℝ))^(k+1) / (k+1) := hL
    _ = (1580861034642737:ℝ)/(5606523622214429760:ℝ) := hV
    _ ≤ (281968139470:ℝ)/1000000000000000 := hle

example : Real.log ((3583:ℝ)/(3582:ℝ)) ≤ (279134684298:ℝ)/1000000000000000 := by
  have hq : (3583:ℝ)/(3582:ℝ) = 1 + (1:ℝ)/(3582:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3582:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3582:ℝ))^(k+1) / (k+1)) = (1646045028135047:ℝ)/(5896956275004784320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1646045028135047:ℝ)/(5896956275004784320:ℝ) ≤ (279134684298:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3583:ℝ)/(3582:ℝ))
      = Real.log (1 + (1:ℝ)/(3582:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3582:ℝ))^(k+1) / (k+1) := hL
    _ = (1646045028135047:ℝ)/(5896956275004784320:ℝ) := hV
    _ ≤ (279134684298:ℝ)/1000000000000000 := hle

example : Real.log ((3593:ℝ)/(3592:ℝ)) ≤ (278357691430:ℝ)/1000000000000000 := by
  have hq : (3593:ℝ)/(3592:ℝ) = 1 + (1:ℝ)/(3592:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3592:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3592:ℝ))^(k+1) / (k+1)) = (2496756131188133:ℝ)/(8969596343377428480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2496756131188133:ℝ)/(8969596343377428480:ℝ) ≤ (278357691430:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3593:ℝ)/(3592:ℝ))
      = Real.log (1 + (1:ℝ)/(3592:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3592:ℝ))^(k+1) / (k+1) := hL
    _ = (2496756131188133:ℝ)/(8969596343377428480:ℝ) := hV
    _ ≤ (278357691430:ℝ)/1000000000000000 := hle

example : Real.log ((3617:ℝ)/(3616:ℝ)) ≤ (276510440032:ℝ)/1000000000000000 := by
  have hq : (3617:ℝ)/(3616:ℝ) = 1 + (1:ℝ)/(3616:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3616:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3616:ℝ))^(k+1) / (k+1)) = (2564158703116043:ℝ)/(9273279890734448640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2564158703116043:ℝ)/(9273279890734448640:ℝ) ≤ (276510440032:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3617:ℝ)/(3616:ℝ))
      = Real.log (1 + (1:ℝ)/(3616:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3616:ℝ))^(k+1) / (k+1) := hL
    _ = (2564158703116043:ℝ)/(9273279890734448640:ℝ) := hV
    _ ≤ (276510440032:ℝ)/1000000000000000 := hle

example : Real.log ((3637:ℝ)/(3636:ℝ)) ≤ (274989689621:ℝ)/1000000000000000 := by
  have hq : (3637:ℝ)/(3636:ℝ) = 1 + (1:ℝ)/(3636:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3636:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3636:ℝ))^(k+1) / (k+1)) = (54611713759441:ℝ)/(198595495834735680:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (54611713759441:ℝ)/(198595495834735680:ℝ) ≤ (274989689621:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3637:ℝ)/(3636:ℝ))
      = Real.log (1 + (1:ℝ)/(3636:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3636:ℝ))^(k+1) / (k+1) := hL
    _ = (54611713759441:ℝ)/(198595495834735680:ℝ) := hV
    _ ≤ (274989689621:ℝ)/1000000000000000 := hle

example : Real.log ((3659:ℝ)/(3658:ℝ)) ≤ (273336068397:ℝ)/1000000000000000 := by
  have hq : (3659:ℝ)/(3658:ℝ) = 1 + (1:ℝ)/(3658:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3658:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3658:ℝ))^(k+1) / (k+1)) = (5370771847366411:ℝ)/(19648968681254543040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5370771847366411:ℝ)/(19648968681254543040:ℝ) ≤ (273336068397:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3659:ℝ)/(3658:ℝ))
      = Real.log (1 + (1:ℝ)/(3658:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3658:ℝ))^(k+1) / (k+1) := hL
    _ = (5370771847366411:ℝ)/(19648968681254543040:ℝ) := hV
    _ ≤ (273336068397:ℝ)/1000000000000000 := hle

example : Real.log ((3719:ℝ)/(3718:ℝ)) ≤ (268925643682:ℝ)/1000000000000000 := by
  have hq : (3719:ℝ)/(3718:ℝ) = 1 + (1:ℝ)/(3718:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3718:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3718:ℝ))^(k+1) / (k+1)) = (5731923673631161:ℝ)/(21314158051942367040:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5731923673631161:ℝ)/(21314158051942367040:ℝ) ≤ (268925643682:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3719:ℝ)/(3718:ℝ))
      = Real.log (1 + (1:ℝ)/(3718:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3718:ℝ))^(k+1) / (k+1) := hL
    _ = (5731923673631161:ℝ)/(21314158051942367040:ℝ) := hV
    _ ≤ (268925643682:ℝ)/1000000000000000 := hle

example : Real.log ((3797:ℝ)/(3796:ℝ)) ≤ (263400501985:ℝ)/1000000000000000 := by
  have hq : (3797:ℝ)/(3796:ℝ) = 1 + (1:ℝ)/(3796:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3796:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3796:ℝ))^(k+1) / (k+1)) = (389268166159771:ℝ)/(1477856584281118080:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (389268166159771:ℝ)/(1477856584281118080:ℝ) ≤ (263400501985:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3797:ℝ)/(3796:ℝ))
      = Real.log (1 + (1:ℝ)/(3796:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3796:ℝ))^(k+1) / (k+1) := hL
    _ = (389268166159771:ℝ)/(1477856584281118080:ℝ) := hV
    _ ≤ (263400501985:ℝ)/1000000000000000 := hle

example : Real.log ((3833:ℝ)/(3832:ℝ)) ≤ (260926289805:ℝ)/1000000000000000 := by
  have hq : (3833:ℝ)/(3832:ℝ) = 1 + (1:ℝ)/(3832:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3832:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3832:ℝ))^(k+1) / (k+1)) = (3233974566041633:ℝ)/(12394207454035476480:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3233974566041633:ℝ)/(12394207454035476480:ℝ) ≤ (260926289805:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3833:ℝ)/(3832:ℝ))
      = Real.log (1 + (1:ℝ)/(3832:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3832:ℝ))^(k+1) / (k+1) := hL
    _ = (3233974566041633:ℝ)/(12394207454035476480:ℝ) := hV
    _ ≤ (260926289805:ℝ)/1000000000000000 := hle

example : Real.log ((3923:ℝ)/(3922:ℝ)) ≤ (254939453262:ℝ)/1000000000000000 := by
  have hq : (3923:ℝ)/(3922:ℝ) = 1 + (1:ℝ)/(3922:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3922:ℝ)) (by positivity) 5 (by decide)
  have hV : (∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3922:ℝ))^(k+1) / (k+1)) = (7097350471281391:ℝ)/(27839357072818368960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7097350471281391:ℝ)/(27839357072818368960:ℝ) ≤ (254939453262:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3923:ℝ)/(3922:ℝ))
      = Real.log (1 + (1:ℝ)/(3922:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 5, (-1:ℝ)^k * ((1:ℝ)/(3922:ℝ))^(k+1) / (k+1) := hL
    _ = (7097350471281391:ℝ)/(27839357072818368960:ℝ) := hV
    _ ≤ (254939453262:ℝ)/1000000000000000 := hle

example : Real.log ((3433:ℝ)/(3432:ℝ)) ≤ (291332849841:ℝ)/1000000000000000 := by
  have hq : (3433:ℝ)/(3432:ℝ) = 1 + (1:ℝ)/(3432:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(3432:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(3432:ℝ))^(k+1) / (k+1)) = (35330725:ℝ)/(121272712704:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (35330725:ℝ)/(121272712704:ℝ) ≤ (291332849841:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((3433:ℝ)/(3432:ℝ))
      = Real.log (1 + (1:ℝ)/(3432:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(3432:ℝ))^(k+1) / (k+1) := hL
    _ = (35330725:ℝ)/(121272712704:ℝ) := hV
    _ ≤ (291332849841:ℝ)/1000000000000000 := hle

example : Real.log ((5417:ℝ)/(5416:ℝ)) ≤ (184621065789:ℝ)/1000000000000000 := by
  have hq : (5417:ℝ)/(5416:ℝ) = 1 + (1:ℝ)/(5416:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(5416:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(5416:ℝ))^(k+1) / (k+1)) = (87991045:ℝ)/(476603493888:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (87991045:ℝ)/(476603493888:ℝ) ≤ (184621065789:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((5417:ℝ)/(5416:ℝ))
      = Real.log (1 + (1:ℝ)/(5416:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(5416:ℝ))^(k+1) / (k+1) := hL
    _ = (87991045:ℝ)/(476603493888:ℝ) := hV
    _ ≤ (184621065789:ℝ)/1000000000000000 := hle

example : Real.log ((7309:ℝ)/(7308:ℝ)) ≤ (136826982496:ℝ)/1000000000000000 := by
  have hq : (7309:ℝ)/(7308:ℝ) = 1 + (1:ℝ)/(7308:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(7308:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(7308:ℝ))^(k+1) / (k+1)) = (160209631:ℝ)/(1170892086336:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (160209631:ℝ)/(1170892086336:ℝ) ≤ (136826982496:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((7309:ℝ)/(7308:ℝ))
      = Real.log (1 + (1:ℝ)/(7308:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(7308:ℝ))^(k+1) / (k+1) := hL
    _ = (160209631:ℝ)/(1170892086336:ℝ) := hV
    _ ≤ (136826982496:ℝ)/1000000000000000 := hle

example : Real.log ((9227:ℝ)/(9226:ℝ)) ≤ (108383460791:ℝ)/1000000000000000 := by
  have hq : (9227:ℝ)/(9226:ℝ) = 1 + (1:ℝ)/(9226:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(9226:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(9226:ℝ))^(k+1) / (k+1)) = (127671695:ℝ)/(1177962892764:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (127671695:ℝ)/(1177962892764:ℝ) ≤ (108383460791:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((9227:ℝ)/(9226:ℝ))
      = Real.log (1 + (1:ℝ)/(9226:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(9226:ℝ))^(k+1) / (k+1) := hL
    _ = (127671695:ℝ)/(1177962892764:ℝ) := hV
    _ ≤ (108383460791:ℝ)/1000000000000000 := hle

example : Real.log ((11239:ℝ)/(11238:ℝ)) ≤ (88979846125:ℝ)/1000000000000000 := by
  have hq : (11239:ℝ)/(11238:ℝ) = 1 + (1:ℝ)/(11238:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(11238:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(11238:ℝ))^(k+1) / (k+1)) = (94715269:ℝ)/(1064457549954:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (94715269:ℝ)/(1064457549954:ℝ) ≤ (88979846125:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((11239:ℝ)/(11238:ℝ))
      = Real.log (1 + (1:ℝ)/(11238:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(11238:ℝ))^(k+1) / (k+1) := hL
    _ = (94715269:ℝ)/(1064457549954:ℝ) := hV
    _ ≤ (88979846125:ℝ)/1000000000000000 := hle

example : Real.log ((13187:ℝ)/(13186:ℝ)) ≤ (75835134456:ℝ)/1000000000000000 := by
  have hq : (13187:ℝ)/(13186:ℝ) = 1 + (1:ℝ)/(13186:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(13186:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(13186:ℝ))^(k+1) / (k+1)) = (260796005:ℝ)/(3438986518284:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (260796005:ℝ)/(3438986518284:ℝ) ≤ (75835134456:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((13187:ℝ)/(13186:ℝ))
      = Real.log (1 + (1:ℝ)/(13186:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(13186:ℝ))^(k+1) / (k+1) := hL
    _ = (260796005:ℝ)/(3438986518284:ℝ) := hV
    _ ≤ (75835134456:ℝ)/1000000000000000 := hle

example : Real.log ((15287:ℝ)/(15286:ℝ)) ≤ (65417198206:ℝ)/1000000000000000 := by
  have hq : (15287:ℝ)/(15286:ℝ) = 1 + (1:ℝ)/(15286:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(15286:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(15286:ℝ))^(k+1) / (k+1)) = (175240615:ℝ)/(2678815660242:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (175240615:ℝ)/(2678815660242:ℝ) ≤ (65417198206:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((15287:ℝ)/(15286:ℝ))
      = Real.log (1 + (1:ℝ)/(15286:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(15286:ℝ))^(k+1) / (k+1) := hL
    _ = (175240615:ℝ)/(2678815660242:ℝ) := hV
    _ ≤ (65417198206:ℝ)/1000000000000000 := hle

example : Real.log ((17417:ℝ)/(17416:ℝ)) ≤ (57416817403:ℝ)/1000000000000000 := by
  have hq : (17417:ℝ)/(17416:ℝ) = 1 + (1:ℝ)/(17416:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(17416:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(17416:ℝ))^(k+1) / (k+1)) = (909925045:ℝ)/(15847709541888:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (909925045:ℝ)/(15847709541888:ℝ) ≤ (57416817403:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((17417:ℝ)/(17416:ℝ))
      = Real.log (1 + (1:ℝ)/(17416:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(17416:ℝ))^(k+1) / (k+1) := hL
    _ = (909925045:ℝ)/(15847709541888:ℝ) := hV
    _ ≤ (57416817403:ℝ)/1000000000000000 := hle

example : Real.log ((19583:ℝ)/(19582:ℝ)) ≤ (51066002821:ℝ)/1000000000000000 := by
  have hq : (19583:ℝ)/(19582:ℝ) = 1 + (1:ℝ)/(19582:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(19582:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(19582:ℝ))^(k+1) / (k+1)) = (143791850:ℝ)/(2815803902013:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (143791850:ℝ)/(2815803902013:ℝ) ≤ (51066002821:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((19583:ℝ)/(19582:ℝ))
      = Real.log (1 + (1:ℝ)/(19582:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(19582:ℝ))^(k+1) / (k+1) := hL
    _ = (143791850:ℝ)/(2815803902013:ℝ) := hV
    _ ≤ (51066002821:ℝ)/1000000000000000 := hle

example : Real.log ((21649:ℝ)/(21648:ℝ)) ≤ (46192576863:ℝ)/1000000000000000 := by
  have hq : (21649:ℝ)/(21648:ℝ) = 1 + (1:ℝ)/(21648:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(21648:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(21648:ℝ))^(k+1) / (k+1)) = (1405875241:ℝ)/(30435090149376:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1405875241:ℝ)/(30435090149376:ℝ) ≤ (46192576863:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((21649:ℝ)/(21648:ℝ))
      = Real.log (1 + (1:ℝ)/(21648:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(21648:ℝ))^(k+1) / (k+1) := hL
    _ = (1405875241:ℝ)/(30435090149376:ℝ) := hV
    _ ≤ (46192576863:ℝ)/1000000000000000 := hle

example : Real.log ((23833:ℝ)/(23832:ℝ)) ≤ (41959509081:ℝ)/1000000000000000 := by
  have hq : (23833:ℝ)/(23832:ℝ) = 1 + (1:ℝ)/(23832:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(23832:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(23832:ℝ))^(k+1) / (k+1)) = (1703856925:ℝ)/(40607170159104:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1703856925:ℝ)/(40607170159104:ℝ) ≤ (41959509081:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((23833:ℝ)/(23832:ℝ))
      = Real.log (1 + (1:ℝ)/(23832:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(23832:ℝ))^(k+1) / (k+1) := hL
    _ = (1703856925:ℝ)/(40607170159104:ℝ) := hV
    _ ≤ (41959509081:ℝ)/1000000000000000 := hle

example : Real.log ((26003:ℝ)/(26002:ℝ)) ≤ (38457840598:ℝ)/1000000000000000 := by
  have hq : (26003:ℝ)/(26002:ℝ) = 1 + (1:ℝ)/(26002:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(26002:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(26002:ℝ))^(k+1) / (k+1)) = (1014136505:ℝ)/(26370084468012:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1014136505:ℝ)/(26370084468012:ℝ) ≤ (38457840598:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((26003:ℝ)/(26002:ℝ))
      = Real.log (1 + (1:ℝ)/(26002:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(26002:ℝ))^(k+1) / (k+1) := hL
    _ = (1014136505:ℝ)/(26370084468012:ℝ) := hV
    _ ≤ (38457840598:ℝ)/1000000000000000 := hle

example : Real.log ((28307:ℝ)/(28306:ℝ)) ≤ (35327574944:ℝ)/1000000000000000 := by
  have hq : (28307:ℝ)/(28306:ℝ) = 1 + (1:ℝ)/(28306:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(28306:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(28306:ℝ))^(k+1) / (k+1)) = (1201823225:ℝ)/(34019409114924:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1201823225:ℝ)/(34019409114924:ℝ) ≤ (35327574944:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((28307:ℝ)/(28306:ℝ))
      = Real.log (1 + (1:ℝ)/(28306:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(28306:ℝ))^(k+1) / (k+1) := hL
    _ = (1201823225:ℝ)/(34019409114924:ℝ) := hV
    _ ≤ (35327574944:ℝ)/1000000000000000 := hle

example : Real.log ((30497:ℝ)/(30496:ℝ)) ≤ (32790648112:ℝ)/1000000000000000 := by
  have hq : (30497:ℝ)/(30496:ℝ) = 1 + (1:ℝ)/(30496:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(30496:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(30496:ℝ))^(k+1) / (k+1)) = (2789972305:ℝ)/(85084390391808:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2789972305:ℝ)/(85084390391808:ℝ) ≤ (32790648112:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((30497:ℝ)/(30496:ℝ))
      = Real.log (1 + (1:ℝ)/(30496:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(30496:ℝ))^(k+1) / (k+1) := hL
    _ = (2789972305:ℝ)/(85084390391808:ℝ) := hV
    _ ≤ (32790648112:ℝ)/1000000000000000 := hle

example : Real.log ((32653:ℝ)/(32652:ℝ)) ≤ (30625526380:ℝ)/1000000000000000 := by
  have hq : (32653:ℝ)/(32652:ℝ) = 1 + (1:ℝ)/(32652:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(32652:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(32652:ℝ))^(k+1) / (k+1)) = (3198410335:ℝ)/(104436093455424:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3198410335:ℝ)/(104436093455424:ℝ) ≤ (30625526380:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((32653:ℝ)/(32652:ℝ))
      = Real.log (1 + (1:ℝ)/(32652:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(32652:ℝ))^(k+1) / (k+1) := hL
    _ = (3198410335:ℝ)/(104436093455424:ℝ) := hV
    _ ≤ (30625526380:ℝ)/1000000000000000 := hle

example : Real.log ((34843:ℝ)/(34842:ℝ)) ≤ (28700581190:ℝ)/1000000000000000 := by
  have hq : (34843:ℝ)/(34842:ℝ) = 1 + (1:ℝ)/(34842:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(34842:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(34842:ℝ))^(k+1) / (k+1)) = (1820921315:ℝ)/(63445450913532:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1820921315:ℝ)/(63445450913532:ℝ) ≤ (28700581190:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((34843:ℝ)/(34842:ℝ))
      = Real.log (1 + (1:ℝ)/(34842:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(34842:ℝ))^(k+1) / (k+1) := hL
    _ = (1820921315:ℝ)/(63445450913532:ℝ) := hV
    _ ≤ (28700581190:ℝ)/1000000000000000 := hle

example : Real.log ((37117:ℝ)/(37116:ℝ)) ≤ (26942195523:ℝ)/1000000000000000 := by
  have hq : (37117:ℝ)/(37116:ℝ) = 1 + (1:ℝ)/(37116:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(37116:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(37116:ℝ))^(k+1) / (k+1)) = (4132736695:ℝ)/(153392721530688:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4132736695:ℝ)/(153392721530688:ℝ) ≤ (26942195523:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((37117:ℝ)/(37116:ℝ))
      = Real.log (1 + (1:ℝ)/(37116:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(37116:ℝ))^(k+1) / (k+1) := hL
    _ = (4132736695:ℝ)/(153392721530688:ℝ) := hV
    _ ≤ (26942195523:ℝ)/1000000000000000 := hle

example : Real.log ((39373:ℝ)/(39372:ℝ)) ≤ (25398437999:ℝ)/1000000000000000 := by
  have hq : (39373:ℝ)/(39372:ℝ) = 1 + (1:ℝ)/(39372:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(39372:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(39372:ℝ))^(k+1) / (k+1)) = (4650404095:ℝ)/(183098035220544:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4650404095:ℝ)/(183098035220544:ℝ) ≤ (25398437999:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((39373:ℝ)/(39372:ℝ))
      = Real.log (1 + (1:ℝ)/(39372:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(39372:ℝ))^(k+1) / (k+1) := hL
    _ = (4650404095:ℝ)/(183098035220544:ℝ) := hV
    _ ≤ (25398437999:ℝ)/1000000000000000 := hle

example : Real.log ((41627:ℝ)/(41626:ℝ)) ≤ (24023158327:ℝ)/1000000000000000 := by
  have hq : (41627:ℝ)/(41626:ℝ) = 1 + (1:ℝ)/(41626:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(41626:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(41626:ℝ))^(k+1) / (k+1)) = (2599054595:ℝ)/(108189546093564:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2599054595:ℝ)/(108189546093564:ℝ) ≤ (24023158327:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((41627:ℝ)/(41626:ℝ))
      = Real.log (1 + (1:ℝ)/(41626:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(41626:ℝ))^(k+1) / (k+1) := hL
    _ = (2599054595:ℝ)/(108189546093564:ℝ) := hV
    _ ≤ (24023158327:ℝ)/1000000000000000 := hle

example : Real.log ((43933:ℝ)/(43932:ℝ)) ≤ (22762192002:ℝ)/1000000000000000 := by
  have hq : (43933:ℝ)/(43932:ℝ) = 1 + (1:ℝ)/(43932:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(43932:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(43932:ℝ))^(k+1) / (k+1)) = (5789995975:ℝ)/(254368998160704:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5789995975:ℝ)/(254368998160704:ℝ) ≤ (22762192002:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((43933:ℝ)/(43932:ℝ))
      = Real.log (1 + (1:ℝ)/(43932:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(43932:ℝ))^(k+1) / (k+1) := hL
    _ = (5789995975:ℝ)/(254368998160704:ℝ) := hV
    _ ≤ (22762192002:ℝ)/1000000000000000 := hle

example : Real.log ((46279:ℝ)/(46278:ℝ)) ≤ (21608306235:ℝ)/1000000000000000 := by
  have hq : (46279:ℝ)/(46278:ℝ) = 1 + (1:ℝ)/(46278:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(46278:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(46278:ℝ))^(k+1) / (k+1)) = (1606222609:ℝ)/(74333573007714:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1606222609:ℝ)/(74333573007714:ℝ) ≤ (21608306235:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((46279:ℝ)/(46278:ℝ))
      = Real.log (1 + (1:ℝ)/(46278:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(46278:ℝ))^(k+1) / (k+1) := hL
    _ = (1606222609:ℝ)/(74333573007714:ℝ) := hV
    _ ≤ (21608306235:ℝ)/1000000000000000 := hle

example : Real.log ((48649:ℝ)/(48648:ℝ)) ≤ (20555618367:ℝ)/1000000000000000 := by
  have hq : (48649:ℝ)/(48648:ℝ) = 1 + (1:ℝ)/(48648:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(48648:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(48648:ℝ))^(k+1) / (k+1)) = (7099810741:ℝ)/(345395142821376:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7099810741:ℝ)/(345395142821376:ℝ) ≤ (20555618367:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((48649:ℝ)/(48648:ℝ))
      = Real.log (1 + (1:ℝ)/(48648:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(48648:ℝ))^(k+1) / (k+1) := hL
    _ = (7099810741:ℝ)/(345395142821376:ℝ) := hV
    _ ≤ (20555618367:ℝ)/1000000000000000 := hle

example : Real.log ((50989:ℝ)/(50988:ℝ)) ≤ (19612265513:ℝ)/1000000000000000 := by
  have hq : (50989:ℝ)/(50988:ℝ) = 1 + (1:ℝ)/(50988:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(50988:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(50988:ℝ))^(k+1) / (k+1)) = (7799251951:ℝ)/(397672158090816:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7799251951:ℝ)/(397672158090816:ℝ) ≤ (19612265513:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((50989:ℝ)/(50988:ℝ))
      = Real.log (1 + (1:ℝ)/(50988:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(50988:ℝ))^(k+1) / (k+1) := hL
    _ = (7799251951:ℝ)/(397672158090816:ℝ) := hV
    _ ≤ (19612265513:ℝ)/1000000000000000 := hle

example : Real.log ((53299:ℝ)/(53298:ℝ)) ≤ (18762254099:ℝ)/1000000000000000 := by
  have hq : (53299:ℝ)/(53298:ℝ) = 1 + (1:ℝ)/(53298:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(53298:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(53298:ℝ))^(k+1) / (k+1)) = (4260975233:ℝ)/(227103588449388:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4260975233:ℝ)/(227103588449388:ℝ) ≤ (18762254099:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((53299:ℝ)/(53298:ℝ))
      = Real.log (1 + (1:ℝ)/(53298:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(53298:ℝ))^(k+1) / (k+1) := hL
    _ = (4260975233:ℝ)/(227103588449388:ℝ) := hV
    _ ≤ (18762254099:ℝ)/1000000000000000 := hle

example : Real.log ((55787:ℝ)/(55786:ℝ)) ≤ (17925483766:ℝ)/1000000000000000 := by
  have hq : (55787:ℝ)/(55786:ℝ) = 1 + (1:ℝ)/(55786:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(55786:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(55786:ℝ))^(k+1) / (k+1)) = (4668074855:ℝ)/(260415557891484:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4668074855:ℝ)/(260415557891484:ℝ) ≤ (17925483766:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((55787:ℝ)/(55786:ℝ))
      = Real.log (1 + (1:ℝ)/(55786:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(55786:ℝ))^(k+1) / (k+1) := hL
    _ = (4668074855:ℝ)/(260415557891484:ℝ) := hV
    _ ≤ (17925483766:ℝ)/1000000000000000 := hle

example : Real.log ((57859:ℝ)/(57858:ℝ)) ≤ (17283545203:ℝ)/1000000000000000 := by
  have hq : (57859:ℝ)/(57858:ℝ) = 1 + (1:ℝ)/(57858:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(57858:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(57858:ℝ))^(k+1) / (k+1)) = (5021278853:ℝ)/(290523662509068:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5021278853:ℝ)/(290523662509068:ℝ) ≤ (17283545203:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((57859:ℝ)/(57858:ℝ))
      = Real.log (1 + (1:ℝ)/(57858:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(57858:ℝ))^(k+1) / (k+1) := hL
    _ = (5021278853:ℝ)/(290523662509068:ℝ) := hV
    _ ≤ (17283545203:ℝ)/1000000000000000 := hle

example : Real.log ((60217:ℝ)/(60216:ℝ)) ≤ (16606744001:ℝ)/1000000000000000 := by
  have hq : (60217:ℝ)/(60216:ℝ) = 1 + (1:ℝ)/(60216:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(60216:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(60216:ℝ))^(k+1) / (k+1)) = (10877809645:ℝ)/(655023624473088:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (10877809645:ℝ)/(655023624473088:ℝ) ≤ (16606744001:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((60217:ℝ)/(60216:ℝ))
      = Real.log (1 + (1:ℝ)/(60216:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(60216:ℝ))^(k+1) / (k+1) := hL
    _ = (10877809645:ℝ)/(655023624473088:ℝ) := hV
    _ ≤ (16606744001:ℝ)/1000000000000000 := hle

example : Real.log ((62687:ℝ)/(62686:ℝ)) ≤ (15952398046:ℝ)/1000000000000000 := by
  have hq : (62687:ℝ)/(62686:ℝ) = 1 + (1:ℝ)/(62686:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(62686:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(62686:ℝ))^(k+1) / (k+1)) = (1473563720:ℝ)/(92372552131821:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1473563720:ℝ)/(92372552131821:ℝ) ≤ (15952398046:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((62687:ℝ)/(62686:ℝ))
      = Real.log (1 + (1:ℝ)/(62686:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(62686:ℝ))^(k+1) / (k+1) := hL
    _ = (1473563720:ℝ)/(92372552131821:ℝ) := hV
    _ ≤ (15952398046:ℝ)/1000000000000000 := hle

example : Real.log ((65129:ℝ)/(65128:ℝ)) ≤ (15354261193:ℝ)/1000000000000000 := by
  have hq : (65129:ℝ)/(65128:ℝ) = 1 + (1:ℝ)/(65128:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(65128:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(65128:ℝ))^(k+1) / (k+1)) = (12724871461:ℝ)/(828751790931456:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (12724871461:ℝ)/(828751790931456:ℝ) ≤ (15354261193:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((65129:ℝ)/(65128:ℝ))
      = Real.log (1 + (1:ℝ)/(65128:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(65128:ℝ))^(k+1) / (k+1) := hL
    _ = (12724871461:ℝ)/(828751790931456:ℝ) := hV
    _ ≤ (15354261193:ℝ)/1000000000000000 := hle

example : Real.log ((67447:ℝ)/(67446:ℝ)) ≤ (14826566243:ℝ)/1000000000000000 := by
  have hq : (67447:ℝ)/(67446:ℝ) = 1 + (1:ℝ)/(67446:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(67446:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(67446:ℝ))^(k+1) / (k+1)) = (3411696895:ℝ)/(230107014624402:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3411696895:ℝ)/(230107014624402:ℝ) ≤ (14826566243:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((67447:ℝ)/(67446:ℝ))
      = Real.log (1 + (1:ℝ)/(67446:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(67446:ℝ))^(k+1) / (k+1) := hL
    _ = (3411696895:ℝ)/(230107014624402:ℝ) := hV
    _ ≤ (14826566243:ℝ)/1000000000000000 := hle

example : Real.log ((70009:ℝ)/(70008:ℝ)) ≤ (14283979804:ℝ)/1000000000000000 := by
  have hq : (70009:ℝ)/(70008:ℝ) = 1 + (1:ℝ)/(70008:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(70008:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(70008:ℝ))^(k+1) / (k+1)) = (14703255181:ℝ)/(1029352840321536:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (14703255181:ℝ)/(1029352840321536:ℝ) ≤ (14283979804:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((70009:ℝ)/(70008:ℝ))
      = Real.log (1 + (1:ℝ)/(70008:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(70008:ℝ))^(k+1) / (k+1) := hL
    _ = (14703255181:ℝ)/(1029352840321536:ℝ) := hV
    _ ≤ (14283979804:ℝ)/1000000000000000 := hle

example : Real.log ((72223:ℝ)/(72222:ℝ)) ≤ (13846100594:ℝ)/1000000000000000 := by
  have hq : (72223:ℝ)/(72222:ℝ) = 1 + (1:ℝ)/(72222:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(72222:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(72222:ℝ))^(k+1) / (k+1)) = (1955992940:ℝ)/(141266700106893:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1955992940:ℝ)/(141266700106893:ℝ) ≤ (13846100594:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((72223:ℝ)/(72222:ℝ))
      = Real.log (1 + (1:ℝ)/(72222:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(72222:ℝ))^(k+1) / (k+1) := hL
    _ = (1955992940:ℝ)/(141266700106893:ℝ) := hV
    _ ≤ (13846100594:ℝ)/1000000000000000 := hle

example : Real.log ((74653:ℝ)/(74652:ℝ)) ≤ (13395398682:ℝ)/1000000000000000 := by
  have hq : (74653:ℝ)/(74652:ℝ) = 1 + (1:ℝ)/(74652:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(74652:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(74652:ℝ))^(k+1) / (k+1)) = (16718651335:ℝ)/(1248089118767424:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (16718651335:ℝ)/(1248089118767424:ℝ) ≤ (13395398682:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((74653:ℝ)/(74652:ℝ))
      = Real.log (1 + (1:ℝ)/(74652:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(74652:ℝ))^(k+1) / (k+1) := hL
    _ = (16718651335:ℝ)/(1248089118767424:ℝ) := hV
    _ ≤ (13395398682:ℝ)/1000000000000000 := hle

example : Real.log ((77093:ℝ)/(77092:ℝ)) ≤ (12971430426:ℝ)/1000000000000000 := by
  have hq : (77093:ℝ)/(77092:ℝ) = 1 + (1:ℝ)/(77092:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(77092:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(77092:ℝ))^(k+1) / (k+1)) = (17829413755:ℝ)/(1374514079888064:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (17829413755:ℝ)/(1374514079888064:ℝ) ≤ (12971430426:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((77093:ℝ)/(77092:ℝ))
      = Real.log (1 + (1:ℝ)/(77092:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(77092:ℝ))^(k+1) / (k+1) := hL
    _ = (17829413755:ℝ)/(1374514079888064:ℝ) := hV
    _ ≤ (12971430426:ℝ)/1000000000000000 := hle

example : Real.log ((79537:ℝ)/(79536:ℝ)) ≤ (12572843916:ℝ)/1000000000000000 := by
  have hq : (79537:ℝ)/(79536:ℝ) = 1 + (1:ℝ)/(79536:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(79536:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(79536:ℝ))^(k+1) / (k+1)) = (18977806585:ℝ)/(1509428313427968:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (18977806585:ℝ)/(1509428313427968:ℝ) ≤ (12572843916:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((79537:ℝ)/(79536:ℝ))
      = Real.log (1 + (1:ℝ)/(79536:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(79536:ℝ))^(k+1) / (k+1) := hL
    _ = (18977806585:ℝ)/(1509428313427968:ℝ) := hV
    _ ≤ (12572843916:ℝ)/1000000000000000 := hle

example : Real.log ((81799:ℝ)/(81798:ℝ)) ≤ (12225163055:ℝ)/1000000000000000 := by
  have hq : (81799:ℝ)/(81798:ℝ) = 1 + (1:ℝ)/(81798:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(81798:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(81798:ℝ))^(k+1) / (k+1)) = (5018153929:ℝ)/(410477464156194:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5018153929:ℝ)/(410477464156194:ℝ) ≤ (12225163055:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((81799:ℝ)/(81798:ℝ))
      = Real.log (1 + (1:ℝ)/(81798:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(81798:ℝ))^(k+1) / (k+1) := hL
    _ = (5018153929:ℝ)/(410477464156194:ℝ) := hV
    _ ≤ (12225163055:ℝ)/1000000000000000 := hle

example : Real.log ((84263:ℝ)/(84262:ℝ)) ≤ (11867675421:ℝ)/1000000000000000 := by
  have hq : (84263:ℝ)/(84262:ℝ) = 1 + (1:ℝ)/(84262:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(84262:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(84262:ℝ))^(k+1) / (k+1)) = (5325031885:ℝ)/(448700499204546:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5325031885:ℝ)/(448700499204546:ℝ) ≤ (11867675421:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((84263:ℝ)/(84262:ℝ))
      = Real.log (1 + (1:ℝ)/(84262:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(84262:ℝ))^(k+1) / (k+1) := hL
    _ = (5325031885:ℝ)/(448700499204546:ℝ) := hV
    _ ≤ (11867675421:ℝ)/1000000000000000 := hle

example : Real.log ((86837:ℝ)/(86836:ℝ)) ≤ (11515894815:ℝ)/1000000000000000 := by
  have hq : (86837:ℝ)/(86836:ℝ) = 1 + (1:ℝ)/(86836:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(86836:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(86836:ℝ))^(k+1) / (k+1)) = (22621342435:ℝ)/(1964358202335168:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (22621342435:ℝ)/(1964358202335168:ℝ) ≤ (11515894815:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((86837:ℝ)/(86836:ℝ))
      = Real.log (1 + (1:ℝ)/(86836:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(86836:ℝ))^(k+1) / (k+1) := hL
    _ = (22621342435:ℝ)/(1964358202335168:ℝ) := hV
    _ ≤ (11515894815:ℝ)/1000000000000000 := hle

example : Real.log ((89399:ℝ)/(89398:ℝ)) ≤ (11185870011:ℝ)/1000000000000000 := by
  have hq : (89399:ℝ)/(89398:ℝ) = 1 + (1:ℝ)/(89398:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(89398:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(89398:ℝ))^(k+1) / (k+1)) = (5993968279:ℝ)/(535851773184594:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5993968279:ℝ)/(535851773184594:ℝ) ≤ (11185870011:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((89399:ℝ)/(89398:ℝ))
      = Real.log (1 + (1:ℝ)/(89398:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(89398:ℝ))^(k+1) / (k+1) := hL
    _ = (5993968279:ℝ)/(535851773184594:ℝ) := hV
    _ ≤ (11185870011:ℝ)/1000000000000000 := hle

example : Real.log ((91753:ℝ)/(91752:ℝ)) ≤ (10898885591:ℝ)/1000000000000000 := by
  have hq : (91753:ℝ)/(91752:ℝ) = 1 + (1:ℝ)/(91752:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(91752:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(91752:ℝ))^(k+1) / (k+1)) = (25255150885:ℝ)/(2317223231553024:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (25255150885:ℝ)/(2317223231553024:ℝ) ≤ (10898885591:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((91753:ℝ)/(91752:ℝ))
      = Real.log (1 + (1:ℝ)/(91752:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(91752:ℝ))^(k+1) / (k+1) := hL
    _ = (25255150885:ℝ)/(2317223231553024:ℝ) := hV
    _ ≤ (10898885591:ℝ)/1000000000000000 := hle

example : Real.log ((94099:ℝ)/(94098:ℝ)) ≤ (10627161965:ℝ)/1000000000000000 := by
  have hq : (94099:ℝ)/(94098:ℝ) = 1 + (1:ℝ)/(94098:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(94098:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(94098:ℝ))^(k+1) / (k+1)) = (13281579833:ℝ)/(1249776739903788:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (13281579833:ℝ)/(1249776739903788:ℝ) ≤ (10627161965:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((94099:ℝ)/(94098:ℝ))
      = Real.log (1 + (1:ℝ)/(94098:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(94098:ℝ))^(k+1) / (k+1) := hL
    _ = (13281579833:ℝ)/(1249776739903788:ℝ) := hV
    _ ≤ (10627161965:ℝ)/1000000000000000 := hle

example : Real.log ((96527:ℝ)/(96526:ℝ)) ≤ (10359849369:ℝ)/1000000000000000 := by
  have hq : (96527:ℝ)/(96526:ℝ) = 1 + (1:ℝ)/(96526:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(96526:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(96526:ℝ))^(k+1) / (k+1)) = (3493957655:ℝ)/(337259503582341:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3493957655:ℝ)/(337259503582341:ℝ) ≤ (10359849369:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((96527:ℝ)/(96526:ℝ))
      = Real.log (1 + (1:ℝ)/(96526:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(96526:ℝ))^(k+1) / (k+1) := hL
    _ = (3493957655:ℝ)/(337259503582341:ℝ) := hV
    _ ≤ (10359849369:ℝ)/1000000000000000 := hle

example : Real.log ((99013:ℝ)/(99012:ℝ)) ≤ (10099734884:ℝ)/1000000000000000 := by
  have hq : (99013:ℝ)/(99012:ℝ) = 1 + (1:ℝ)/(99012:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(99012:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(99012:ℝ))^(k+1) / (k+1)) = (29409979915:ℝ)/(2911955636309184:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (29409979915:ℝ)/(2911955636309184:ℝ) ≤ (10099734884:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((99013:ℝ)/(99012:ℝ))
      = Real.log (1 + (1:ℝ)/(99012:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(99012:ℝ))^(k+1) / (k+1) := hL
    _ = (29409979915:ℝ)/(2911955636309184:ℝ) := hV
    _ ≤ (10099734884:ℝ)/1000000000000000 := hle

example : Real.log ((101449:ℝ)/(101448:ℝ)) ≤ (9857218196:ℝ)/1000000000000000 := by
  have hq : (101449:ℝ)/(101448:ℝ) = 1 + (1:ℝ)/(101448:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(101448:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(101448:ℝ))^(k+1) / (k+1)) = (30874937941:ℝ)/(3132216141682176:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (30874937941:ℝ)/(3132216141682176:ℝ) ≤ (9857218196:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((101449:ℝ)/(101448:ℝ))
      = Real.log (1 + (1:ℝ)/(101448:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(101448:ℝ))^(k+1) / (k+1) := hL
    _ = (30874937941:ℝ)/(3132216141682176:ℝ) := hV
    _ ≤ (9857218196:ℝ)/1000000000000000 := hle

example : Real.log ((104003:ℝ)/(104002:ℝ)) ≤ (9615153483:ℝ)/1000000000000000 := by
  have hq : (104003:ℝ)/(104002:ℝ) = 1 + (1:ℝ)/(104002:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(104002:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(104002:ℝ))^(k+1) / (k+1)) = (16224546005:ℝ)/(1687393345872012:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (16224546005:ℝ)/(1687393345872012:ℝ) ≤ (9615153483:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((104003:ℝ)/(104002:ℝ))
      = Real.log (1 + (1:ℝ)/(104002:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(104002:ℝ))^(k+1) / (k+1) := hL
    _ = (16224546005:ℝ)/(1687393345872012:ℝ) := hV
    _ ≤ (9615153483:ℝ)/1000000000000000 := hle

example : Real.log ((106367:ℝ)/(106366:ℝ)) ≤ (9401456287:ℝ)/1000000000000000 := by
  have hq : (106367:ℝ)/(106366:ℝ) = 1 + (1:ℝ)/(106366:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(106366:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(106366:ℝ))^(k+1) / (k+1)) = (4242627290:ℝ)/(451273415638461:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4242627290:ℝ)/(451273415638461:ℝ) ≤ (9401456287:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((106367:ℝ)/(106366:ℝ))
      = Real.log (1 + (1:ℝ)/(106366:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(106366:ℝ))^(k+1) / (k+1) := hL
    _ = (4242627290:ℝ)/(451273415638461:ℝ) := hV
    _ ≤ (9401456287:ℝ)/1000000000000000 := hle

example : Real.log ((108949:ℝ)/(108948:ℝ)) ≤ (9178648629:ℝ)/1000000000000000 := by
  have hq : (108949:ℝ)/(108948:ℝ) = 1 + (1:ℝ)/(108948:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(108948:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(108948:ℝ))^(k+1) / (k+1)) = (35608836691:ℝ)/(3879529344202176:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (35608836691:ℝ)/(3879529344202176:ℝ) ≤ (9178648629:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((108949:ℝ)/(108948:ℝ))
      = Real.log (1 + (1:ℝ)/(108948:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(108948:ℝ))^(k+1) / (k+1) := hL
    _ = (35608836691:ℝ)/(3879529344202176:ℝ) := hV
    _ ≤ (9178648629:ℝ)/1000000000000000 := hle

example : Real.log ((111599:ℝ)/(111598:ℝ)) ≤ (8960693918:ℝ)/1000000000000000 := by
  have hq : (111599:ℝ)/(111598:ℝ) = 1 + (1:ℝ)/(111598:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(111598:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(111598:ℝ))^(k+1) / (k+1)) = (4670271677:ℝ)/(521195313742197:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4670271677:ℝ)/(521195313742197:ℝ) ≤ (8960693918:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((111599:ℝ)/(111598:ℝ))
      = Real.log (1 + (1:ℝ)/(111598:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(111598:ℝ))^(k+1) / (k+1) := hL
    _ = (4670271677:ℝ)/(521195313742197:ℝ) := hV
    _ ≤ (8960693918:ℝ)/1000000000000000 := hle

example : Real.log ((114083:ℝ)/(114082:ℝ)) ≤ (8765586310:ℝ)/1000000000000000 := by
  have hq : (114083:ℝ)/(114082:ℝ) = 1 + (1:ℝ)/(114082:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(114082:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(114082:ℝ))^(k+1) / (k+1)) = (19521968525:ℝ)/(2227114974239052:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (19521968525:ℝ)/(2227114974239052:ℝ) ≤ (8765586310:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((114083:ℝ)/(114082:ℝ))
      = Real.log (1 + (1:ℝ)/(114082:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(114082:ℝ))^(k+1) / (k+1) := hL
    _ = (19521968525:ℝ)/(2227114974239052:ℝ) := hV
    _ ≤ (8765586310:ℝ)/1000000000000000 := hle

example : Real.log ((116689:ℝ)/(116688:ℝ)) ≤ (8569824791:ℝ)/1000000000000000 := by
  have hq : (116689:ℝ)/(116688:ℝ) = 1 + (1:ℝ)/(116688:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(116688:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(116688:ℝ))^(k+1) / (k+1)) = (40848093001:ℝ)/(4766502700118016:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (40848093001:ℝ)/(4766502700118016:ℝ) ≤ (8569824791:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((116689:ℝ)/(116688:ℝ))
      = Real.log (1 + (1:ℝ)/(116688:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(116688:ℝ))^(k+1) / (k+1) := hL
    _ = (40848093001:ℝ)/(4766502700118016:ℝ) := hV
    _ ≤ (8569824791:ℝ)/1000000000000000 := hle

example : Real.log ((119183:ℝ)/(119182:ℝ)) ≤ (8390493572:ℝ)/1000000000000000 := by
  have hq : (119183:ℝ)/(119182:ℝ) = 1 + (1:ℝ)/(119182:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(119182:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(119182:ℝ))^(k+1) / (k+1)) = (5326608575:ℝ)/(634838526486213:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5326608575:ℝ)/(634838526486213:ℝ) ≤ (8390493572:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((119183:ℝ)/(119182:ℝ))
      = Real.log (1 + (1:ℝ)/(119182:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(119182:ℝ))^(k+1) / (k+1) := hL
    _ = (5326608575:ℝ)/(634838526486213:ℝ) := hV
    _ ≤ (8390493572:ℝ)/1000000000000000 := hle

example : Real.log ((121633:ℝ)/(121632:ℝ)) ≤ (8221486857:ℝ)/1000000000000000 := by
  have hq : (121633:ℝ)/(121632:ℝ) = 1 + (1:ℝ)/(121632:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(121632:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(121632:ℝ))^(k+1) / (k+1)) = (44382847825:ℝ)/(5398396738043904:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (44382847825:ℝ)/(5398396738043904:ℝ) ≤ (8221486857:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((121633:ℝ)/(121632:ℝ))
      = Real.log (1 + (1:ℝ)/(121632:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(121632:ℝ))^(k+1) / (k+1) := hL
    _ = (44382847825:ℝ)/(5398396738043904:ℝ) := hV
    _ ≤ (8221486857:ℝ)/1000000000000000 := hle

example : Real.log ((124193:ℝ)/(124192:ℝ)) ≤ (8052016025:ℝ)/1000000000000000 := by
  have hq : (124193:ℝ)/(124192:ℝ) = 1 + (1:ℝ)/(124192:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(124192:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(124192:ℝ))^(k+1) / (k+1)) = (46270772305:ℝ)/(5746482889457664:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (46270772305:ℝ)/(5746482889457664:ℝ) ≤ (8052016025:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((124193:ℝ)/(124192:ℝ))
      = Real.log (1 + (1:ℝ)/(124192:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(124192:ℝ))^(k+1) / (k+1) := hL
    _ = (46270772305:ℝ)/(5746482889457664:ℝ) := hV
    _ ≤ (8052016025:ℝ)/1000000000000000 := hle

example : Real.log ((126757:ℝ)/(126756:ℝ)) ≤ (7889141781:ℝ)/1000000000000000 := by
  have hq : (126757:ℝ)/(126756:ℝ) = 1 + (1:ℝ)/(126756:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(126756:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(126756:ℝ))^(k+1) / (k+1)) = (48201060475:ℝ)/(6109797722067648:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (48201060475:ℝ)/(6109797722067648:ℝ) ≤ (7889141781:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((126757:ℝ)/(126756:ℝ))
      = Real.log (1 + (1:ℝ)/(126756:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(126756:ℝ))^(k+1) / (k+1) := hL
    _ = (48201060475:ℝ)/(6109797722067648:ℝ) := hV
    _ ≤ (7889141781:ℝ)/1000000000000000 := hle

example : Real.log ((129287:ℝ)/(129286:ℝ)) ≤ (7734759625:ℝ)/1000000000000000 := by
  have hq : (129287:ℝ)/(129286:ℝ) = 1 + (1:ℝ)/(129286:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(129286:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(129286:ℝ))^(k+1) / (k+1)) = (12536103865:ℝ)/(1620748992334242:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (12536103865:ℝ)/(1620748992334242:ℝ) ≤ (7734759625:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((129287:ℝ)/(129286:ℝ))
      = Real.log (1 + (1:ℝ)/(129286:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(129286:ℝ))^(k+1) / (k+1) := hL
    _ = (12536103865:ℝ)/(1620748992334242:ℝ) := hV
    _ ≤ (7734759625:ℝ)/1000000000000000 := hle

example : Real.log ((131899:ℝ)/(131898:ℝ)) ≤ (7581587358:ℝ)/1000000000000000 := by
  have hq : (131899:ℝ)/(131898:ℝ) = 1 + (1:ℝ)/(131898:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(131898:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(131898:ℝ))^(k+1) / (k+1)) = (26095524683:ℝ)/(3441960562384188:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (26095524683:ℝ)/(3441960562384188:ℝ) ≤ (7581587358:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((131899:ℝ)/(131898:ℝ))
      = Real.log (1 + (1:ℝ)/(131898:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(131898:ℝ))^(k+1) / (k+1) := hL
    _ = (26095524683:ℝ)/(3441960562384188:ℝ) := hV
    _ ≤ (7581587358:ℝ)/1000000000000000 := hle

example : Real.log ((134363:ℝ)/(134362:ℝ)) ≤ (7442552797:ℝ)/1000000000000000 := by
  have hq : (134363:ℝ)/(134362:ℝ) = 1 + (1:ℝ)/(134362:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(134362:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(134362:ℝ))^(k+1) / (k+1)) = (27079619795:ℝ)/(3638485414688892:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (27079619795:ℝ)/(3638485414688892:ℝ) ≤ (7442552797:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((134363:ℝ)/(134362:ℝ))
      = Real.log (1 + (1:ℝ)/(134362:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(134362:ℝ))^(k+1) / (k+1) := hL
    _ = (27079619795:ℝ)/(3638485414688892:ℝ) := hV
    _ ≤ (7442552797:ℝ)/1000000000000000 := hle

example : Real.log ((136879:ℝ)/(136878:ℝ)) ≤ (7305749261:ℝ)/1000000000000000 := by
  have hq : (136879:ℝ)/(136878:ℝ) = 1 + (1:ℝ)/(136878:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(136878:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(136878:ℝ))^(k+1) / (k+1)) = (7025819417:ℝ)/(961683623065557:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7025819417:ℝ)/(961683623065557:ℝ) ≤ (7305749261:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((136879:ℝ)/(136878:ℝ))
      = Real.log (1 + (1:ℝ)/(136878:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(136878:ℝ))^(k+1) / (k+1) := hL
    _ = (7025819417:ℝ)/(961683623065557:ℝ) := hV
    _ ≤ (7305749261:ℝ)/1000000000000000 := hle

example : Real.log ((139333:ℝ)/(139332:ℝ)) ≤ (7177076419:ℝ)/1000000000000000 := by
  have hq : (139333:ℝ)/(139332:ℝ) = 1 + (1:ℝ)/(139332:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(139332:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(139332:ℝ))^(k+1) / (k+1)) = (58240009675:ℝ)/(8114726148007104:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (58240009675:ℝ)/(8114726148007104:ℝ) ≤ (7177076419:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((139333:ℝ)/(139332:ℝ))
      = Real.log (1 + (1:ℝ)/(139332:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(139332:ℝ))^(k+1) / (k+1) := hL
    _ = (58240009675:ℝ)/(8114726148007104:ℝ) := hV
    _ ≤ (7177076419:ℝ)/1000000000000000 := hle

example : Real.log ((141803:ℝ)/(141802:ℝ)) ≤ (7052061848:ℝ)/1000000000000000 := by
  have hq : (141803:ℝ)/(141802:ℝ) = 1 + (1:ℝ)/(141802:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(141802:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(141802:ℝ))^(k+1) / (k+1)) = (30161604455:ℝ)/(4276990915712412:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (30161604455:ℝ)/(4276990915712412:ℝ) ≤ (7052061848:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((141803:ℝ)/(141802:ℝ))
      = Real.log (1 + (1:ℝ)/(141802:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(141802:ℝ))^(k+1) / (k+1) := hL
    _ = (30161604455:ℝ)/(4276990915712412:ℝ) := hV
    _ ≤ (7052061848:ℝ)/1000000000000000 := hle

example : Real.log ((144563:ℝ)/(144562:ℝ)) ≤ (6917423261:ℝ)/1000000000000000 := by
  have hq : (144563:ℝ)/(144562:ℝ) = 1 + (1:ℝ)/(144562:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(144562:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(144562:ℝ))^(k+1) / (k+1)) = (31347149345:ℝ)/(4531622277168492:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (31347149345:ℝ)/(4531622277168492:ℝ) ≤ (6917423261:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((144563:ℝ)/(144562:ℝ))
      = Real.log (1 + (1:ℝ)/(144562:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(144562:ℝ))^(k+1) / (k+1) := hL
    _ = (31347149345:ℝ)/(4531622277168492:ℝ) := hV
    _ ≤ (6917423261:ℝ)/1000000000000000 := hle

example : Real.log ((147073:ℝ)/(147072:ℝ)) ≤ (6799367660:ℝ)/1000000000000000 := by
  have hq : (147073:ℝ)/(147072:ℝ) = 1 + (1:ℝ)/(147072:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(147072:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(147072:ℝ))^(k+1) / (k+1)) = (64890298945:ℝ)/(9543578491551744:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (64890298945:ℝ)/(9543578491551744:ℝ) ≤ (6799367660:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((147073:ℝ)/(147072:ℝ))
      = Real.log (1 + (1:ℝ)/(147072:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(147072:ℝ))^(k+1) / (k+1) := hL
    _ = (64890298945:ℝ)/(9543578491551744:ℝ) := hV
    _ ≤ (6799367660:ℝ)/1000000000000000 := hle

example : Real.log ((149579:ℝ)/(149578:ℝ)) ≤ (6685452791:ℝ)/1000000000000000 := by
  have hq : (149579:ℝ)/(149578:ℝ) = 1 + (1:ℝ)/(149578:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(149578:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(149578:ℝ))^(k+1) / (k+1)) = (33560254943:ℝ)/(5019892593972828:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (33560254943:ℝ)/(5019892593972828:ℝ) ≤ (6685452791:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((149579:ℝ)/(149578:ℝ))
      = Real.log (1 + (1:ℝ)/(149578:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(149578:ℝ))^(k+1) / (k+1) := hL
    _ = (33560254943:ℝ)/(5019892593972828:ℝ) := hV
    _ ≤ (6685452791:ℝ)/1000000000000000 := hle

example : Real.log ((152027:ℝ)/(152026:ℝ)) ≤ (6577800582:ℝ)/1000000000000000 := by
  have hq : (152027:ℝ)/(152026:ℝ) = 1 + (1:ℝ)/(152026:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(152026:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(152026:ℝ))^(k+1) / (k+1)) = (34667742995:ℝ)/(5270415630410364:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (34667742995:ℝ)/(5270415630410364:ℝ) ≤ (6577800582:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((152027:ℝ)/(152026:ℝ))
      = Real.log (1 + (1:ℝ)/(152026:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(152026:ℝ))^(k+1) / (k+1) := hL
    _ = (34667742995:ℝ)/(5270415630410364:ℝ) := hV
    _ ≤ (6577800582:ℝ)/1000000000000000 := hle

example : Real.log ((154523:ℝ)/(154522:ℝ)) ≤ (6471549452:ℝ)/1000000000000000 := by
  have hq : (154523:ℝ)/(154522:ℝ) = 1 + (1:ℝ)/(154522:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(154522:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(154522:ℝ))^(k+1) / (k+1)) = (35815456835:ℝ)/(5534293928766972:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (35815456835:ℝ)/(5534293928766972:ℝ) ≤ (6471549452:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((154523:ℝ)/(154522:ℝ))
      = Real.log (1 + (1:ℝ)/(154522:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(154522:ℝ))^(k+1) / (k+1) := hL
    _ = (35815456835:ℝ)/(5534293928766972:ℝ) := hV
    _ ≤ (6471549452:ℝ)/1000000000000000 := hle

example : Real.log ((157229:ℝ)/(157228:ℝ)) ≤ (6360170072:ℝ)/1000000000000000 := by
  have hq : (157229:ℝ)/(157228:ℝ) = 1 + (1:ℝ)/(157228:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(157228:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(157228:ℝ))^(k+1) / (k+1)) = (74161696111:ℝ)/(11660332236949056:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (74161696111:ℝ)/(11660332236949056:ℝ) ≤ (6360170072:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((157229:ℝ)/(157228:ℝ))
      = Real.log (1 + (1:ℝ)/(157228:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(157228:ℝ))^(k+1) / (k+1) := hL
    _ = (74161696111:ℝ)/(11660332236949056:ℝ) := hV
    _ ≤ (6360170072:ℝ)/1000000000000000 := hle

example : Real.log ((159793:ℝ)/(159792:ℝ)) ≤ (6258115996:ℝ)/1000000000000000 := by
  have hq : (159793:ℝ)/(159792:ℝ) = 1 + (1:ℝ)/(159792:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(159792:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(159792:ℝ))^(k+1) / (k+1)) = (76600210105:ℝ)/(12240139073163264:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (76600210105:ℝ)/(12240139073163264:ℝ) ≤ (6258115996:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((159793:ℝ)/(159792:ℝ))
      = Real.log (1 + (1:ℝ)/(159792:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(159792:ℝ))^(k+1) / (k+1) := hL
    _ = (76600210105:ℝ)/(12240139073163264:ℝ) := hV
    _ ≤ (6258115996:ℝ)/1000000000000000 := hle

example : Real.log ((162493:ℝ)/(162492:ℝ)) ≤ (6154130192:ℝ)/1000000000000000 := by
  have hq : (162493:ℝ)/(162492:ℝ) = 1 + (1:ℝ)/(162492:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(162492:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(162492:ℝ))^(k+1) / (k+1)) = (79210706455:ℝ)/(12871145718598464:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (79210706455:ℝ)/(12871145718598464:ℝ) ≤ (6154130192:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((162493:ℝ)/(162492:ℝ))
      = Real.log (1 + (1:ℝ)/(162492:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(162492:ℝ))^(k+1) / (k+1) := hL
    _ = (79210706455:ℝ)/(12871145718598464:ℝ) := hV
    _ ≤ (6154130192:ℝ)/1000000000000000 := hle

example : Real.log ((165173:ℝ)/(165172:ℝ)) ≤ (6054276591:ℝ)/1000000000000000 := by
  have hq : (165173:ℝ)/(165172:ℝ) = 1 + (1:ℝ)/(165172:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(165172:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(165172:ℝ))^(k+1) / (k+1)) = (81845120995:ℝ)/(13518563247505344:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (81845120995:ℝ)/(13518563247505344:ℝ) ≤ (6054276591:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((165173:ℝ)/(165172:ℝ))
      = Real.log (1 + (1:ℝ)/(165172:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(165172:ℝ))^(k+1) / (k+1) := hL
    _ = (81845120995:ℝ)/(13518563247505344:ℝ) := hV
    _ ≤ (6054276591:ℝ)/1000000000000000 := hle

example : Real.log ((167759:ℝ)/(167758:ℝ)) ≤ (5960949819:ℝ)/1000000000000000 := by
  have hq : (167759:ℝ)/(167758:ℝ) = 1 + (1:ℝ)/(167758:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(167758:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(167758:ℝ))^(k+1) / (k+1)) = (10553498507:ℝ)/(1770439079281317:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (10553498507:ℝ)/(1770439079281317:ℝ) ≤ (5960949819:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((167759:ℝ)/(167758:ℝ))
      = Real.log (1 + (1:ℝ)/(167758:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(167758:ℝ))^(k+1) / (k+1) := hL
    _ = (10553498507:ℝ)/(1770439079281317:ℝ) := hV
    _ ≤ (5960949819:ℝ)/1000000000000000 := hle

example : Real.log ((170363:ℝ)/(170362:ℝ)) ≤ (5869836380:ℝ)/1000000000000000 := by
  have hq : (170363:ℝ)/(170362:ℝ) = 1 + (1:ℝ)/(170362:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(170362:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(170362:ℝ))^(k+1) / (k+1)) = (43534688795:ℝ)/(7416678419816892:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (43534688795:ℝ)/(7416678419816892:ℝ) ≤ (5869836380:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((170363:ℝ)/(170362:ℝ))
      = Real.log (1 + (1:ℝ)/(170362:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(170362:ℝ))^(k+1) / (k+1) := hL
    _ = (43534688795:ℝ)/(7416678419816892:ℝ) := hV
    _ ≤ (5869836380:ℝ)/1000000000000000 := hle

example : Real.log ((172829:ℝ)/(172828:ℝ)) ≤ (5786082737:ℝ)/1000000000000000 := by
  have hq : (172829:ℝ)/(172828:ℝ) = 1 + (1:ℝ)/(172828:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(172828:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(172828:ℝ))^(k+1) / (k+1)) = (89608293511:ℝ)/(15486866955022656:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (89608293511:ℝ)/(15486866955022656:ℝ) ≤ (5786082737:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((172829:ℝ)/(172828:ℝ))
      = Real.log (1 + (1:ℝ)/(172828:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(172828:ℝ))^(k+1) / (k+1) := hL
    _ = (89608293511:ℝ)/(15486866955022656:ℝ) := hV
    _ ≤ (5786082737:ℝ)/1000000000000000 := hle

example : Real.log ((175523:ℝ)/(175522:ℝ)) ≤ (5697275280:ℝ)/1000000000000000 := by
  have hq : (175523:ℝ)/(175522:ℝ) = 1 + (1:ℝ)/(175522:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(175522:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(175522:ℝ))^(k+1) / (k+1)) = (46211827085:ℝ)/(8111215419504972:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (46211827085:ℝ)/(8111215419504972:ℝ) ≤ (5697275280:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((175523:ℝ)/(175522:ℝ))
      = Real.log (1 + (1:ℝ)/(175522:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(175522:ℝ))^(k+1) / (k+1) := hL
    _ = (46211827085:ℝ)/(8111215419504972:ℝ) := hV
    _ ≤ (5697275280:ℝ)/1000000000000000 := hle

example : Real.log ((178069:ℝ)/(178068:ℝ)) ≤ (5615816387:ℝ)/1000000000000000 := by
  have hq : (178069:ℝ)/(178068:ℝ) = 1 + (1:ℝ)/(178068:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(178068:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(178068:ℝ))^(k+1) / (k+1)) = (95124370771:ℝ)/(16938654016591296:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (95124370771:ℝ)/(16938654016591296:ℝ) ≤ (5615816387:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((178069:ℝ)/(178068:ℝ))
      = Real.log (1 + (1:ℝ)/(178068:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(178068:ℝ))^(k+1) / (k+1) := hL
    _ = (95124370771:ℝ)/(16938654016591296:ℝ) := hV
    _ ≤ (5615816387:ℝ)/1000000000000000 := hle

example : Real.log ((180533:ℝ)/(180532:ℝ)) ≤ (5539168849:ℝ)/1000000000000000 := by
  have hq : (180533:ℝ)/(180532:ℝ) = 1 + (1:ℝ)/(180532:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(180532:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(180532:ℝ))^(k+1) / (k+1)) = (97775138275:ℝ)/(17651590150586304:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (97775138275:ℝ)/(17651590150586304:ℝ) ≤ (5539168849:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((180533:ℝ)/(180532:ℝ))
      = Real.log (1 + (1:ℝ)/(180532:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(180532:ℝ))^(k+1) / (k+1) := hL
    _ = (97775138275:ℝ)/(17651590150586304:ℝ) := hV
    _ ≤ (5539168849:ℝ)/1000000000000000 := hle

example : Real.log ((183167:ℝ)/(183166:ℝ)) ≤ (5459513613:ℝ)/1000000000000000 := by
  have hq : (183167:ℝ)/(183166:ℝ) = 1 + (1:ℝ)/(183166:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(183166:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(183166:ℝ))^(k+1) / (k+1)) = (12581134490:ℝ)/(2304442370556861:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (12581134490:ℝ)/(2304442370556861:ℝ) ≤ (5459513613:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((183167:ℝ)/(183166:ℝ))
      = Real.log (1 + (1:ℝ)/(183166:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(183166:ℝ))^(k+1) / (k+1) := hL
    _ = (12581134490:ℝ)/(2304442370556861:ℝ) := hV
    _ ≤ (5459513613:ℝ)/1000000000000000 := hle

example : Real.log ((185707:ℝ)/(185706:ℝ)) ≤ (5384841135:ℝ)/1000000000000000 := by
  have hq : (185707:ℝ)/(185706:ℝ) = 1 + (1:ℝ)/(185706:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(185706:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(185706:ℝ))^(k+1) / (k+1)) = (51729938375:ℝ)/(9606585800813724:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (51729938375:ℝ)/(9606585800813724:ℝ) ≤ (5384841135:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((185707:ℝ)/(185706:ℝ))
      = Real.log (1 + (1:ℝ)/(185706:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(185706:ℝ))^(k+1) / (k+1) := hL
    _ = (51729938375:ℝ)/(9606585800813724:ℝ) := hV
    _ ≤ (5384841135:ℝ)/1000000000000000 := hle

example : Real.log ((188273:ℝ)/(188272:ℝ)) ≤ (5311450160:ℝ)/1000000000000000 := by
  have hq : (188273:ℝ)/(188272:ℝ) = 1 + (1:ℝ)/(188272:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(188272:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(188272:ℝ))^(k+1) / (k+1)) = (106338755545:ℝ)/(20020663353298944:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (106338755545:ℝ)/(20020663353298944:ℝ) ≤ (5311450160:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((188273:ℝ)/(188272:ℝ))
      = Real.log (1 + (1:ℝ)/(188272:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(188272:ℝ))^(k+1) / (k+1) := hL
    _ = (106338755545:ℝ)/(20020663353298944:ℝ) := hV
    _ ≤ (5311450160:ℝ)/1000000000000000 := hle

example : Real.log ((190793:ℝ)/(190792:ℝ)) ≤ (5241296174:ℝ)/1000000000000000 := by
  have hq : (190793:ℝ)/(190792:ℝ) = 1 + (1:ℝ)/(190792:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(190792:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(190792:ℝ))^(k+1) / (k+1)) = (109204475605:ℝ)/(20835394911819264:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (109204475605:ℝ)/(20835394911819264:ℝ) ≤ (5241296174:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((190793:ℝ)/(190792:ℝ))
      = Real.log (1 + (1:ℝ)/(190792:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(190792:ℝ))^(k+1) / (k+1) := hL
    _ = (109204475605:ℝ)/(20835394911819264:ℝ) := hV
    _ ≤ (5241296174:ℝ)/1000000000000000 := hle

example : Real.log ((193387:ℝ)/(193386:ℝ)) ≤ (5170991772:ℝ)/1000000000000000 := by
  have hq : (193387:ℝ)/(193386:ℝ) = 1 + (1:ℝ)/(193386:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(193386:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(193386:ℝ))^(k+1) / (k+1)) = (56097072455:ℝ)/(10848416502294684:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (56097072455:ℝ)/(10848416502294684:ℝ) ≤ (5170991772:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((193387:ℝ)/(193386:ℝ))
      = Real.log (1 + (1:ℝ)/(193386:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(193386:ℝ))^(k+1) / (k+1) := hL
    _ = (56097072455:ℝ)/(10848416502294684:ℝ) := hV
    _ ≤ (5170991772:ℝ)/1000000000000000 := hle

example : Real.log ((195997:ℝ)/(195996:ℝ)) ≤ (5102131927:ℝ)/1000000000000000 := by
  have hq : (195997:ℝ)/(195996:ℝ) = 1 + (1:ℝ)/(195996:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(195996:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(195996:ℝ))^(k+1) / (k+1)) = (115243002055:ℝ)/(22587225052223808:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (115243002055:ℝ)/(22587225052223808:ℝ) ≤ (5102131927:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((195997:ℝ)/(195996:ℝ))
      = Real.log (1 + (1:ℝ)/(195996:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(195996:ℝ))^(k+1) / (k+1) := hL
    _ = (115243002055:ℝ)/(22587225052223808:ℝ) := hV
    _ ≤ (5102131927:ℝ)/1000000000000000 := hle

example : Real.log ((198593:ℝ)/(198592:ℝ)) ≤ (5035436889:ℝ)/1000000000000000 := by
  have hq : (198593:ℝ)/(198592:ℝ) = 1 + (1:ℝ)/(198592:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(198592:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(198592:ℝ))^(k+1) / (k+1)) = (118316049505:ℝ)/(23496680061272064:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (118316049505:ℝ)/(23496680061272064:ℝ) ≤ (5035436889:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((198593:ℝ)/(198592:ℝ))
      = Real.log (1 + (1:ℝ)/(198592:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(198592:ℝ))^(k+1) / (k+1) := hL
    _ = (118316049505:ℝ)/(23496680061272064:ℝ) := hV
    _ ≤ (5035436889:ℝ)/1000000000000000 := hle

example : Real.log ((201359:ℝ)/(201358:ℝ)) ≤ (4966266635:ℝ)/1000000000000000 := by
  have hq : (201359:ℝ)/(201358:ℝ) = 1 + (1:ℝ)/(201358:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(201358:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(201358:ℝ))^(k+1) / (k+1)) = (15204353807:ℝ)/(3061525876040517:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (15204353807:ℝ)/(3061525876040517:ℝ) ≤ (4966266635:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((201359:ℝ)/(201358:ℝ))
      = Real.log (1 + (1:ℝ)/(201358:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(201358:ℝ))^(k+1) / (k+1) := hL
    _ = (15204353807:ℝ)/(3061525876040517:ℝ) := hV
    _ ≤ (4966266635:ℝ)/1000000000000000 := hle

example : Real.log ((204007:ℝ)/(204006:ℝ)) ≤ (4901804601:ℝ)/1000000000000000 := by
  have hq : (204007:ℝ)/(204006:ℝ) = 1 + (1:ℝ)/(204006:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(204006:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(204006:ℝ))^(k+1) / (k+1)) = (31213759525:ℝ)/(6367809832524162:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (31213759525:ℝ)/(6367809832524162:ℝ) ≤ (4901804601:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((204007:ℝ)/(204006:ℝ))
      = Real.log (1 + (1:ℝ)/(204006:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(204006:ℝ))^(k+1) / (k+1) := hL
    _ = (31213759525:ℝ)/(6367809832524162:ℝ) := hV
    _ ≤ (4901804601:ℝ)/1000000000000000 := hle

example : Real.log ((206597:ℝ)/(206596:ℝ)) ≤ (4840353057:ℝ)/1000000000000000 := by
  have hq : (206597:ℝ)/(206596:ℝ) = 1 + (1:ℝ)/(206596:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(206596:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(206596:ℝ))^(k+1) / (k+1)) = (128045411755:ℝ)/(26453733909590208:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (128045411755:ℝ)/(26453733909590208:ℝ) ≤ (4840353057:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((206597:ℝ)/(206596:ℝ))
      = Real.log (1 + (1:ℝ)/(206596:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(206596:ℝ))^(k+1) / (k+1) := hL
    _ = (128045411755:ℝ)/(26453733909590208:ℝ) := hV
    _ ≤ (4840353057:ℝ)/1000000000000000 := hle

example : Real.log ((209173:ℝ)/(209172:ℝ)) ≤ (4780743168:ℝ)/1000000000000000 := by
  have hq : (209173:ℝ)/(209172:ℝ) = 1 + (1:ℝ)/(209172:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(209172:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(209172:ℝ))^(k+1) / (k+1)) = (131258462995:ℝ)/(27455660850769344:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (131258462995:ℝ)/(27455660850769344:ℝ) ≤ (4780743168:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((209173:ℝ)/(209172:ℝ))
      = Real.log (1 + (1:ℝ)/(209172:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(209172:ℝ))^(k+1) / (k+1) := hL
    _ = (131258462995:ℝ)/(27455660850769344:ℝ) := hV
    _ ≤ (4780743168:ℝ)/1000000000000000 := hle

example : Real.log ((211583:ℝ)/(211582:ℝ)) ≤ (4726288801:ℝ)/1000000000000000 := by
  have hq : (211583:ℝ)/(211582:ℝ) = 1 + (1:ℝ)/(211582:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(211582:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(211582:ℝ))^(k+1) / (k+1)) = (16787563850:ℝ)/(3551954728286013:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (16787563850:ℝ)/(3551954728286013:ℝ) ≤ (4726288801:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((211583:ℝ)/(211582:ℝ))
      = Real.log (1 + (1:ℝ)/(211582:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(211582:ℝ))^(k+1) / (k+1) := hL
    _ = (16787563850:ℝ)/(3551954728286013:ℝ) := hV
    _ ≤ (4726288801:ℝ)/1000000000000000 := hle

example : Real.log ((214259:ℝ)/(214258:ℝ)) ≤ (4667259410:ℝ)/1000000000000000 := by
  have hq : (214259:ℝ)/(214258:ℝ) = 1 + (1:ℝ)/(214258:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(214258:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(214258:ℝ))^(k+1) / (k+1)) = (68859575153:ℝ)/(14753749282892268:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (68859575153:ℝ)/(14753749282892268:ℝ) ≤ (4667259410:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((214259:ℝ)/(214258:ℝ))
      = Real.log (1 + (1:ℝ)/(214258:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(214258:ℝ))^(k+1) / (k+1) := hL
    _ = (68859575153:ℝ)/(14753749282892268:ℝ) := hV
    _ ≤ (4667259410:ℝ)/1000000000000000 := hle

example : Real.log ((217157:ℝ)/(217156:ℝ)) ≤ (4604973834:ℝ)/1000000000000000 := by
  have hq : (217157:ℝ)/(217156:ℝ) = 1 + (1:ℝ)/(217156:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(217156:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(217156:ℝ))^(k+1) / (k+1)) = (141469859275:ℝ)/(30721099495597248:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (141469859275:ℝ)/(30721099495597248:ℝ) ≤ (4604973834:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((217157:ℝ)/(217156:ℝ))
      = Real.log (1 + (1:ℝ)/(217156:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(217156:ℝ))^(k+1) / (k+1) := hL
    _ = (141469859275:ℝ)/(30721099495597248:ℝ) := hV
    _ ≤ (4604973834:ℝ)/1000000000000000 := hle

example : Real.log ((219689:ℝ)/(219688:ℝ)) ≤ (4551899623:ℝ)/1000000000000000 := by
  have hq : (219689:ℝ)/(219688:ℝ) = 1 + (1:ℝ)/(219688:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(219688:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(219688:ℝ))^(k+1) / (k+1)) = (144788122501:ℝ)/(31808285450006016:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (144788122501:ℝ)/(31808285450006016:ℝ) ≤ (4551899623:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((219689:ℝ)/(219688:ℝ))
      = Real.log (1 + (1:ℝ)/(219688:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(219688:ℝ))^(k+1) / (k+1) := hL
    _ = (144788122501:ℝ)/(31808285450006016:ℝ) := hV
    _ ≤ (4551899623:ℝ)/1000000000000000 := hle

example : Real.log ((222289:ℝ)/(222288:ℝ)) ≤ (4498658277:ℝ)/1000000000000000 := by
  have hq : (222289:ℝ)/(222288:ℝ) = 1 + (1:ℝ)/(222288:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(222288:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(222288:ℝ))^(k+1) / (k+1)) = (148235531401:ℝ)/(32951053921775616:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (148235531401:ℝ)/(32951053921775616:ℝ) ≤ (4498658277:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((222289:ℝ)/(222288:ℝ))
      = Real.log (1 + (1:ℝ)/(222288:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(222288:ℝ))^(k+1) / (k+1) := hL
    _ = (148235531401:ℝ)/(32951053921775616:ℝ) := hV
    _ ≤ (4498658277:ℝ)/1000000000000000 := hle

example : Real.log ((224929:ℝ)/(224928:ℝ)) ≤ (4445857241:ℝ)/1000000000000000 := by
  have hq : (224929:ℝ)/(224928:ℝ) = 1 + (1:ℝ)/(224928:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(224928:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(224928:ℝ))^(k+1) / (k+1)) = (151777478161:ℝ)/(34139080496480256:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (151777478161:ℝ)/(34139080496480256:ℝ) ≤ (4445857241:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((224929:ℝ)/(224928:ℝ))
      = Real.log (1 + (1:ℝ)/(224928:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(224928:ℝ))^(k+1) / (k+1) := hL
    _ = (151777478161:ℝ)/(34139080496480256:ℝ) := hV
    _ ≤ (4445857241:ℝ)/1000000000000000 := hle

example : Real.log ((227567:ℝ)/(227566:ℝ)) ≤ (4394319904:ℝ)/1000000000000000 := by
  have hq : (227567:ℝ)/(227566:ℝ) = 1 + (1:ℝ)/(227566:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(227566:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(227566:ℝ))^(k+1) / (k+1)) = (19419813965:ℝ)/(4419299094659061:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (19419813965:ℝ)/(4419299094659061:ℝ) ≤ (4394319904:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((227567:ℝ)/(227566:ℝ))
      = Real.log (1 + (1:ℝ)/(227566:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(227566:ℝ))^(k+1) / (k+1) := hL
    _ = (19419813965:ℝ)/(4419299094659061:ℝ) := hV
    _ ≤ (4394319904:ℝ)/1000000000000000 := hle

example : Real.log ((230003:ℝ)/(230002:ℝ)) ≤ (4347778830:ℝ)/1000000000000000 := by
  have hq : (230003:ℝ)/(230002:ℝ) = 1 + (1:ℝ)/(230002:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(230002:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(230002:ℝ))^(k+1) / (k+1)) = (79351207505:ℝ)/(18250976104140012:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (79351207505:ℝ)/(18250976104140012:ℝ) ≤ (4347778830:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((230003:ℝ)/(230002:ℝ))
      = Real.log (1 + (1:ℝ)/(230002:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(230002:ℝ))^(k+1) / (k+1) := hL
    _ = (79351207505:ℝ)/(18250976104140012:ℝ) := hV
    _ ≤ (4347778830:ℝ)/1000000000000000 := hle

example : Real.log ((232663:ℝ)/(232662:ℝ)) ≤ (4298071242:ℝ)/1000000000000000 := by
  have hq : (232663:ℝ)/(232662:ℝ) = 1 + (1:ℝ)/(232662:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(232662:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(232662:ℝ))^(k+1) / (k+1)) = (40598617435:ℝ)/(9445775828956146:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (40598617435:ℝ)/(9445775828956146:ℝ) ≤ (4298071242:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((232663:ℝ)/(232662:ℝ))
      = Real.log (1 + (1:ℝ)/(232662:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(232662:ℝ))^(k+1) / (k+1) := hL
    _ = (40598617435:ℝ)/(9445775828956146:ℝ) := hV
    _ ≤ (4298071242:ℝ)/1000000000000000 := hle

example : Real.log ((235553:ℝ)/(235552:ℝ)) ≤ (4245338090:ℝ)/1000000000000000 := by
  have hq : (235553:ℝ)/(235552:ℝ) = 1 + (1:ℝ)/(235552:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(235552:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(235552:ℝ))^(k+1) / (k+1)) = (166453880785:ℝ)/(39208627753549824:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (166453880785:ℝ)/(39208627753549824:ℝ) ≤ (4245338090:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((235553:ℝ)/(235552:ℝ))
      = Real.log (1 + (1:ℝ)/(235552:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(235552:ℝ))^(k+1) / (k+1) := hL
    _ = (166453880785:ℝ)/(39208627753549824:ℝ) := hV
    _ ≤ (4245338090:ℝ)/1000000000000000 := hle

example : Real.log ((238397:ℝ)/(238396:ℝ)) ≤ (4194692457:ℝ)/1000000000000000 := by
  have hq : (238397:ℝ)/(238396:ℝ) = 1 + (1:ℝ)/(238396:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(238396:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(238396:ℝ))^(k+1) / (k+1)) = (170497600855:ℝ)/(40646031302169408:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (170497600855:ℝ)/(40646031302169408:ℝ) ≤ (4194692457:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((238397:ℝ)/(238396:ℝ))
      = Real.log (1 + (1:ℝ)/(238396:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(238396:ℝ))^(k+1) / (k+1) := hL
    _ = (170497600855:ℝ)/(40646031302169408:ℝ) := hV
    _ ≤ (4194692457:ℝ)/1000000000000000 := hle

example : Real.log ((241013:ℝ)/(241012:ℝ)) ≤ (4149162389:ℝ)/1000000000000000 := by
  have hq : (241013:ℝ)/(241012:ℝ) = 1 + (1:ℝ)/(241012:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(241012:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(241012:ℝ))^(k+1) / (k+1)) = (174259990915:ℝ)/(41998836060341184:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (174259990915:ℝ)/(41998836060341184:ℝ) ≤ (4149162389:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((241013:ℝ)/(241012:ℝ))
      = Real.log (1 + (1:ℝ)/(241012:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(241012:ℝ))^(k+1) / (k+1) := hL
    _ = (174259990915:ℝ)/(41998836060341184:ℝ) := hV
    _ ≤ (4149162389:ℝ)/1000000000000000 := hle

example : Real.log ((243623:ℝ)/(243622:ℝ)) ≤ (4104711184:ℝ)/1000000000000000 := by
  have hq : (243623:ℝ)/(243622:ℝ) = 1 + (1:ℝ)/(243622:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(243622:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(243622:ℝ))^(k+1) / (k+1)) = (44513667805:ℝ)/(10844531034808386:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (44513667805:ℝ)/(10844531034808386:ℝ) ≤ (4104711184:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((243623:ℝ)/(243622:ℝ))
      = Real.log (1 + (1:ℝ)/(243622:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(243622:ℝ))^(k+1) / (k+1) := hL
    _ = (44513667805:ℝ)/(10844531034808386:ℝ) := hV
    _ ≤ (4104711184:ℝ)/1000000000000000 := hle

example : Real.log ((246329:ℝ)/(246328:ℝ)) ≤ (4059619575:ℝ)/1000000000000000 := by
  have hq : (246329:ℝ)/(246328:ℝ) = 1 + (1:ℝ)/(246328:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(246328:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(246328:ℝ))^(k+1) / (k+1)) = (182032081261:ℝ)/(44839689528838656:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (182032081261:ℝ)/(44839689528838656:ℝ) ≤ (4059619575:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((246329:ℝ)/(246328:ℝ))
      = Real.log (1 + (1:ℝ)/(246328:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(246328:ℝ))^(k+1) / (k+1) := hL
    _ = (182032081261:ℝ)/(44839689528838656:ℝ) := hV
    _ ≤ (4059619575:ℝ)/1000000000000000 := hle

example : Real.log ((248887:ℝ)/(248886:ℝ)) ≤ (4017895709:ℝ)/1000000000000000 := by
  have hq : (248887:ℝ)/(248886:ℝ) = 1 + (1:ℝ)/(248886:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(248886:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(248886:ℝ))^(k+1) / (k+1)) = (46458087415:ℝ)/(11562790773397842:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (46458087415:ℝ)/(11562790773397842:ℝ) ≤ (4017895709:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((248887:ℝ)/(248886:ℝ))
      = Real.log (1 + (1:ℝ)/(248886:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(248886:ℝ))^(k+1) / (k+1) := hL
    _ = (46458087415:ℝ)/(11562790773397842:ℝ) := hV
    _ ≤ (4017895709:ℝ)/1000000000000000 := hle

example : Real.log ((251513:ℝ)/(251512:ℝ)) ≤ (3975945531:ℝ)/1000000000000000 := by
  have hq : (251513:ℝ)/(251512:ℝ) = 1 + (1:ℝ)/(251512:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(251512:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(251512:ℝ))^(k+1) / (k+1)) = (189774481165:ℝ)/(47730654193949184:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (189774481165:ℝ)/(47730654193949184:ℝ) ≤ (3975945531:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((251513:ℝ)/(251512:ℝ))
      = Real.log (1 + (1:ℝ)/(251512:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(251512:ℝ))^(k+1) / (k+1) := hL
    _ = (189774481165:ℝ)/(47730654193949184:ℝ) := hV
    _ ≤ (3975945531:ℝ)/1000000000000000 := hle

example : Real.log ((254179:ℝ)/(254178:ℝ)) ≤ (3934243063:ℝ)/1000000000000000 := by
  have hq : (254179:ℝ)/(254178:ℝ) = 1 + (1:ℝ)/(254178:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(254178:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(254178:ℝ))^(k+1) / (k+1)) = (96909492893:ℝ)/(24632309539271628:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (96909492893:ℝ)/(24632309539271628:ℝ) ≤ (3934243063:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((254179:ℝ)/(254178:ℝ))
      = Real.log (1 + (1:ℝ)/(254178:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(254178:ℝ))^(k+1) / (k+1) := hL
    _ = (96909492893:ℝ)/(24632309539271628:ℝ) := hV
    _ ≤ (3934243063:ℝ)/1000000000000000 := hle

example : Real.log ((256639:ℝ)/(256638:ℝ)) ≤ (3896531504:ℝ)/1000000000000000 := by
  have hq : (256639:ℝ)/(256638:ℝ) = 1 + (1:ℝ)/(256638:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(256638:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(256638:ℝ))^(k+1) / (k+1)) = (24698600522:ℝ)/(6338611790057277:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (24698600522:ℝ)/(6338611790057277:ℝ) ≤ (3896531504:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((256639:ℝ)/(256638:ℝ))
      = Real.log (1 + (1:ℝ)/(256638:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(256638:ℝ))^(k+1) / (k+1) := hL
    _ = (24698600522:ℝ)/(6338611790057277:ℝ) := hV
    _ ≤ (3896531504:ℝ)/1000000000000000 := hle

example : Real.log ((259507:ℝ)/(259506:ℝ)) ≤ (3853468026:ℝ)/1000000000000000 := by
  have hq : (259507:ℝ)/(259506:ℝ) = 1 + (1:ℝ)/(259506:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(259506:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(259506:ℝ))^(k+1) / (k+1)) = (101014851425:ℝ)/(26214010541289324:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (101014851425:ℝ)/(26214010541289324:ℝ) ≤ (3853468026:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((259507:ℝ)/(259506:ℝ))
      = Real.log (1 + (1:ℝ)/(259506:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(259506:ℝ))^(k+1) / (k+1) := hL
    _ = (101014851425:ℝ)/(26214010541289324:ℝ) := hV
    _ ≤ (3853468026:ℝ)/1000000000000000 := hle

example : Real.log ((262387:ℝ)/(262386:ℝ)) ≤ (3811171689:ℝ)/1000000000000000 := by
  have hq : (262387:ℝ)/(262386:ℝ) = 1 + (1:ℝ)/(262386:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(262386:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(262386:ℝ))^(k+1) / (k+1)) = (103269422705:ℝ)/(27096502380552684:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (103269422705:ℝ)/(27096502380552684:ℝ) ≤ (3811171689:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((262387:ℝ)/(262386:ℝ))
      = Real.log (1 + (1:ℝ)/(262386:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(262386:ℝ))^(k+1) / (k+1) := hL
    _ = (103269422705:ℝ)/(27096502380552684:ℝ) := hV
    _ ≤ (3811171689:ℝ)/1000000000000000 := hle

example : Real.log ((265093:ℝ)/(265092:ℝ)) ≤ (3772268172:ℝ)/1000000000000000 := by
  have hq : (265093:ℝ)/(265092:ℝ) = 1 + (1:ℝ)/(265092:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(265092:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(265092:ℝ))^(k+1) / (k+1)) = (210820907755:ℝ)/(55887041488976064:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (210820907755:ℝ)/(55887041488976064:ℝ) ≤ (3772268172:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((265093:ℝ)/(265092:ℝ))
      = Real.log (1 + (1:ℝ)/(265092:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(265092:ℝ))^(k+1) / (k+1) := hL
    _ = (210820907755:ℝ)/(55887041488976064:ℝ) := hV
    _ ≤ (3772268172:ℝ)/1000000000000000 := hle

example : Real.log ((267713:ℝ)/(267712:ℝ)) ≤ (3735350424:ℝ)/1000000000000000 := by
  have hq : (267713:ℝ)/(267712:ℝ) = 1 + (1:ℝ)/(267712:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(267712:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(267712:ℝ))^(k+1) / (k+1)) = (215008743265:ℝ)/(57560528181264384:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (215008743265:ℝ)/(57560528181264384:ℝ) ≤ (3735350424:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((267713:ℝ)/(267712:ℝ))
      = Real.log (1 + (1:ℝ)/(267712:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(267712:ℝ))^(k+1) / (k+1) := hL
    _ = (215008743265:ℝ)/(57560528181264384:ℝ) := hV
    _ ≤ (3735350424:ℝ)/1000000000000000 := hle

example : Real.log ((270437:ℝ)/(270436:ℝ)) ≤ (3697725715:ℝ)/1000000000000000 := by
  have hq : (270437:ℝ)/(270436:ℝ) = 1 + (1:ℝ)/(270436:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(270436:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(270436:ℝ))^(k+1) / (k+1)) = (219406484635:ℝ)/(59335521781925568:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (219406484635:ℝ)/(59335521781925568:ℝ) ≤ (3697725715:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((270437:ℝ)/(270436:ℝ))
      = Real.log (1 + (1:ℝ)/(270436:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(270436:ℝ))^(k+1) / (k+1) := hL
    _ = (219406484635:ℝ)/(59335521781925568:ℝ) := hV
    _ ≤ (3697725715:ℝ)/1000000000000000 := hle

example : Real.log ((273029:ℝ)/(273028:ℝ)) ≤ (3662621303:ℝ)/1000000000000000 := by
  have hq : (273029:ℝ)/(273028:ℝ) = 1 + (1:ℝ)/(273028:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(273028:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(273028:ℝ))^(k+1) / (k+1)) = (223632456811:ℝ)/(61058034234353856:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (223632456811:ℝ)/(61058034234353856:ℝ) ≤ (3662621303:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((273029:ℝ)/(273028:ℝ))
      = Real.log (1 + (1:ℝ)/(273028:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(273028:ℝ))^(k+1) / (k+1) := hL
    _ = (223632456811:ℝ)/(61058034234353856:ℝ) := hV
    _ ≤ (3662621303:ℝ)/1000000000000000 := hle

example : Real.log ((275773:ℝ)/(275772:ℝ)) ≤ (3626177376:ℝ)/1000000000000000 := by
  have hq : (275773:ℝ)/(275772:ℝ) = 1 + (1:ℝ)/(275772:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(275772:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(275772:ℝ))^(k+1) / (k+1)) = (228150174295:ℝ)/(62917543940698944:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (228150174295:ℝ)/(62917543940698944:ℝ) ≤ (3626177376:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((275773:ℝ)/(275772:ℝ))
      = Real.log (1 + (1:ℝ)/(275772:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(275772:ℝ))^(k+1) / (k+1) := hL
    _ = (228150174295:ℝ)/(62917543940698944:ℝ) := hV
    _ ≤ (3626177376:ℝ)/1000000000000000 := hle

example : Real.log ((278387:ℝ)/(278386:ℝ)) ≤ (3592128212:ℝ)/1000000000000000 := by
  have hq : (278387:ℝ)/(278386:ℝ) = 1 + (1:ℝ)/(278386:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(278386:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(278386:ℝ))^(k+1) / (k+1)) = (116247938705:ℝ)/(32361856788264684:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (116247938705:ℝ)/(32361856788264684:ℝ) ≤ (3592128212:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((278387:ℝ)/(278386:ℝ))
      = Real.log (1 + (1:ℝ)/(278386:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(278386:ℝ))^(k+1) / (k+1) := hL
    _ = (116247938705:ℝ)/(32361856788264684:ℝ) := hV
    _ ≤ (3592128212:ℝ)/1000000000000000 := hle

example : Real.log ((281053:ℝ)/(281052:ℝ)) ≤ (3558054102:ℝ)/1000000000000000 := by
  have hq : (281053:ℝ)/(281052:ℝ) = 1 + (1:ℝ)/(281052:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(281052:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(281052:ℝ))^(k+1) / (k+1)) = (236970258535:ℝ)/(66601083586837824:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (236970258535:ℝ)/(66601083586837824:ℝ) ≤ (3558054102:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((281053:ℝ)/(281052:ℝ))
      = Real.log (1 + (1:ℝ)/(281052:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(281052:ℝ))^(k+1) / (k+1) := hL
    _ = (236970258535:ℝ)/(66601083586837824:ℝ) := hV
    _ ≤ (3558054102:ℝ)/1000000000000000 := hle

example : Real.log ((283769:ℝ)/(283768:ℝ)) ≤ (3523999318:ℝ)/1000000000000000 := by
  have hq : (283769:ℝ)/(283768:ℝ) = 1 + (1:ℝ)/(283768:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(283768:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(283768:ℝ))^(k+1) / (k+1)) = (241572407821:ℝ)/(68550639808682496:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (241572407821:ℝ)/(68550639808682496:ℝ) ≤ (3523999318:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((283769:ℝ)/(283768:ℝ))
      = Real.log (1 + (1:ℝ)/(283768:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(283768:ℝ))^(k+1) / (k+1) := hL
    _ = (241572407821:ℝ)/(68550639808682496:ℝ) := hV
    _ ≤ (3523999318:ℝ)/1000000000000000 := hle

example : Real.log ((286493:ℝ)/(286492:ℝ)) ≤ (3490492772:ℝ)/1000000000000000 := by
  have hq : (286493:ℝ)/(286492:ℝ) = 1 + (1:ℝ)/(286492:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(286492:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(286492:ℝ))^(k+1) / (k+1)) = (246232568455:ℝ)/(70543784118022464:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (246232568455:ℝ)/(70543784118022464:ℝ) ≤ (3490492772:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((286493:ℝ)/(286492:ℝ))
      = Real.log (1 + (1:ℝ)/(286492:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(286492:ℝ))^(k+1) / (k+1) := hL
    _ = (246232568455:ℝ)/(70543784118022464:ℝ) := hV
    _ ≤ (3490492772:ℝ)/1000000000000000 := hle

example : Real.log ((289253:ℝ)/(289252:ℝ)) ≤ (3457187061:ℝ)/1000000000000000 := by
  have hq : (289253:ℝ)/(289252:ℝ) = 1 + (1:ℝ)/(289252:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(289252:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(289252:ℝ))^(k+1) / (k+1)) = (250999724635:ℝ)/(72602297849913024:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (250999724635:ℝ)/(72602297849913024:ℝ) ≤ (3457187061:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((289253:ℝ)/(289252:ℝ))
      = Real.log (1 + (1:ℝ)/(289252:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(289252:ℝ))^(k+1) / (k+1) := hL
    _ = (250999724635:ℝ)/(72602297849913024:ℝ) := hV
    _ ≤ (3457187061:ℝ)/1000000000000000 := hle

example : Real.log ((291833:ℝ)/(291832:ℝ)) ≤ (3426623150:ℝ)/1000000000000000 := by
  have hq : (291833:ℝ)/(291832:ℝ) = 1 + (1:ℝ)/(291832:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(291832:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(291832:ℝ))^(k+1) / (k+1)) = (255497310925:ℝ)/(74562418990447104:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (255497310925:ℝ)/(74562418990447104:ℝ) ≤ (3426623150:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((291833:ℝ)/(291832:ℝ))
      = Real.log (1 + (1:ℝ)/(291832:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(291832:ℝ))^(k+1) / (k+1) := hL
    _ = (255497310925:ℝ)/(74562418990447104:ℝ) := hV
    _ ≤ (3426623150:ℝ)/1000000000000000 := hle

example : Real.log ((294703:ℝ)/(294702:ℝ)) ≤ (3393252519:ℝ)/1000000000000000 := by
  have hq : (294703:ℝ)/(294702:ℝ) = 1 + (1:ℝ)/(294702:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(294702:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(294702:ℝ))^(k+1) / (k+1)) = (32568420545:ℝ)/(9597994955653653:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (32568420545:ℝ)/(9597994955653653:ℝ) ≤ (3393252519:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((294703:ℝ)/(294702:ℝ))
      = Real.log (1 + (1:ℝ)/(294702:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(294702:ℝ))^(k+1) / (k+1) := hL
    _ = (32568420545:ℝ)/(9597994955653653:ℝ) := hV
    _ ≤ (3393252519:ℝ)/1000000000000000 := hle

example : Real.log ((297469:ℝ)/(297468:ℝ)) ≤ (3361700484:ℝ)/1000000000000000 := by
  have hq : (297469:ℝ)/(297468:ℝ) = 1 + (1:ℝ)/(297468:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(297468:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(297468:ℝ))^(k+1) / (k+1)) = (265461186871:ℝ)/(78966341066661696:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (265461186871:ℝ)/(78966341066661696:ℝ) ≤ (3361700484:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((297469:ℝ)/(297468:ℝ))
      = Real.log (1 + (1:ℝ)/(297468:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(297468:ℝ))^(k+1) / (k+1) := hL
    _ = (265461186871:ℝ)/(78966341066661696:ℝ) := hV
    _ ≤ (3361700484:ℝ)/1000000000000000 := hle

example : Real.log ((300317:ℝ)/(300316:ℝ)) ≤ (3329820374:ℝ)/1000000000000000 := by
  have hq : (300317:ℝ)/(300316:ℝ) = 1 + (1:ℝ)/(300316:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(300316:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(300316:ℝ))^(k+1) / (k+1)) = (270568649095:ℝ)/(81256229705863488:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (270568649095:ℝ)/(81256229705863488:ℝ) ≤ (3329820374:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((300317:ℝ)/(300316:ℝ))
      = Real.log (1 + (1:ℝ)/(300316:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(300316:ℝ))^(k+1) / (k+1) := hL
    _ = (270568649095:ℝ)/(81256229705863488:ℝ) := hV
    _ ≤ (3329820374:ℝ)/1000000000000000 := hle

example : Real.log ((302983:ℝ)/(302982:ℝ)) ≤ (3300520659:ℝ)/1000000000000000 := by
  have hq : (302983:ℝ)/(302982:ℝ) = 1 + (1:ℝ)/(302982:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(302982:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(302982:ℝ))^(k+1) / (k+1)) = (68848455625:ℝ)/(20859877206382626:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (68848455625:ℝ)/(20859877206382626:ℝ) ≤ (3300520659:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((302983:ℝ)/(302982:ℝ))
      = Real.log (1 + (1:ℝ)/(302982:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(302982:ℝ))^(k+1) / (k+1) := hL
    _ = (68848455625:ℝ)/(20859877206382626:ℝ) := hV
    _ ≤ (3300520659:ℝ)/1000000000000000 := hle

example : Real.log ((305449:ℝ)/(305448:ℝ)) ≤ (3273874321:ℝ)/1000000000000000 := by
  have hq : (305449:ℝ)/(305448:ℝ) = 1 + (1:ℝ)/(305448:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(305448:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(305448:ℝ))^(k+1) / (k+1)) = (279894983941:ℝ)/(85493503002226176:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (279894983941:ℝ)/(85493503002226176:ℝ) ≤ (3273874321:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((305449:ℝ)/(305448:ℝ))
      = Real.log (1 + (1:ℝ)/(305448:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(305448:ℝ))^(k+1) / (k+1) := hL
    _ = (279894983941:ℝ)/(85493503002226176:ℝ) := hV
    _ ≤ (3273874321:ℝ)/1000000000000000 := hle

example : Real.log ((308293:ℝ)/(308292:ℝ)) ≤ (3243672812:ℝ)/1000000000000000 := by
  have hq : (308293:ℝ)/(308292:ℝ) = 1 + (1:ℝ)/(308292:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(308292:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(308292:ℝ))^(k+1) / (k+1)) = (285131409355:ℝ)/(87903875018499264:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (285131409355:ℝ)/(87903875018499264:ℝ) ≤ (3243672812:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((308293:ℝ)/(308292:ℝ))
      = Real.log (1 + (1:ℝ)/(308292:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(308292:ℝ))^(k+1) / (k+1) := hL
    _ = (285131409355:ℝ)/(87903875018499264:ℝ) := hV
    _ ≤ (3243672812:ℝ)/1000000000000000 := hle

example : Real.log ((311137:ℝ)/(311136:ℝ)) ≤ (3214023429:ℝ)/1000000000000000 := by
  have hq : (311137:ℝ)/(311136:ℝ) = 1 + (1:ℝ)/(311136:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(311136:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(311136:ℝ))^(k+1) / (k+1)) = (290416364785:ℝ)/(90359131281850368:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (290416364785:ℝ)/(90359131281850368:ℝ) ≤ (3214023429:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((311137:ℝ)/(311136:ℝ))
      = Real.log (1 + (1:ℝ)/(311136:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(311136:ℝ))^(k+1) / (k+1) := hL
    _ = (290416364785:ℝ)/(90359131281850368:ℝ) := hV
    _ ≤ (3214023429:ℝ)/1000000000000000 := hle

example : Real.log ((313783:ℝ)/(313782:ℝ)) ≤ (3186920878:ℝ)/1000000000000000 := by
  have hq : (313783:ℝ)/(313782:ℝ) = 1 + (1:ℝ)/(313782:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(313782:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(313782:ℝ))^(k+1) / (k+1)) = (73844239975:ℝ)/(23171030229935826:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (73844239975:ℝ)/(23171030229935826:ℝ) ≤ (3186920878:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((313783:ℝ)/(313782:ℝ))
      = Real.log (1 + (1:ℝ)/(313782:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(313782:ℝ))^(k+1) / (k+1) := hL
    _ = (73844239975:ℝ)/(23171030229935826:ℝ) := hV
    _ ≤ (3186920878:ℝ)/1000000000000000 := hle

example : Real.log ((316439:ℝ)/(316438:ℝ)) ≤ (3160171725:ℝ)/1000000000000000 := by
  have hq : (316439:ℝ)/(316438:ℝ) = 1 + (1:ℝ)/(316438:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(316438:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(316438:ℝ))^(k+1) / (k+1)) = (75099637219:ℝ)/(23764416552104754:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (75099637219:ℝ)/(23764416552104754:ℝ) ≤ (3160171725:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((316439:ℝ)/(316438:ℝ))
      = Real.log (1 + (1:ℝ)/(316438:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(316438:ℝ))^(k+1) / (k+1) := hL
    _ = (75099637219:ℝ)/(23764416552104754:ℝ) := hV
    _ ≤ (3160171725:ℝ)/1000000000000000 := hle

example : Real.log ((319093:ℝ)/(319092:ℝ)) ≤ (3133887511:ℝ)/1000000000000000 := by
  have hq : (319093:ℝ)/(319092:ℝ) = 1 + (1:ℝ)/(319092:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(319092:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(319092:ℝ))^(k+1) / (k+1)) = (305458634755:ℝ)/(97469559410480064:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (305458634755:ℝ)/(97469559410480064:ℝ) ≤ (3133887511:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((319093:ℝ)/(319092:ℝ))
      = Real.log (1 + (1:ℝ)/(319092:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(319092:ℝ))^(k+1) / (k+1) := hL
    _ = (305458634755:ℝ)/(97469559410480064:ℝ) := hV
    _ ≤ (3133887511:ℝ)/1000000000000000 := hle

example : Real.log ((321647:ℝ)/(321646:ℝ)) ≤ (3109003208:ℝ)/1000000000000000 := by
  have hq : (321647:ℝ)/(321646:ℝ) = 1 + (1:ℝ)/(321646:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(321646:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(321646:ℝ))^(k+1) / (k+1)) = (38795995685:ℝ)/(12478596226085301:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (38795995685:ℝ)/(12478596226085301:ℝ) ≤ (3109003208:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((321647:ℝ)/(321646:ℝ))
      = Real.log (1 + (1:ℝ)/(321646:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(321646:ℝ))^(k+1) / (k+1) := hL
    _ = (38795995685:ℝ)/(12478596226085301:ℝ) := hV
    _ ≤ (3109003208:ℝ)/1000000000000000 := hle

example : Real.log ((324469:ℝ)/(324468:ℝ)) ≤ (3081963274:ℝ)/1000000000000000 := by
  have hq : (324469:ℝ)/(324468:ℝ) = 1 + (1:ℝ)/(324468:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(324468:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(324468:ℝ))^(k+1) / (k+1)) = (315837962371:ℝ)/(102479469893493696:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (315837962371:ℝ)/(102479469893493696:ℝ) ≤ (3081963274:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((324469:ℝ)/(324468:ℝ))
      = Real.log (1 + (1:ℝ)/(324468:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(324468:ℝ))^(k+1) / (k+1) := hL
    _ = (315837962371:ℝ)/(102479469893493696:ℝ) := hV
    _ ≤ (3081963274:ℝ)/1000000000000000 := hle

example : Real.log ((327127:ℝ)/(327126:ℝ)) ≤ (3056921407:ℝ)/1000000000000000 := by
  have hq : (327127:ℝ)/(327126:ℝ) = 1 + (1:ℝ)/(327126:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(327126:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(327126:ℝ))^(k+1) / (k+1)) = (80258442235:ℝ)/(26254663303767282:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (80258442235:ℝ)/(26254663303767282:ℝ) ≤ (3056921407:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((327127:ℝ)/(327126:ℝ))
      = Real.log (1 + (1:ℝ)/(327126:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(327126:ℝ))^(k+1) / (k+1) := hL
    _ = (80258442235:ℝ)/(26254663303767282:ℝ) := hV
    _ ≤ (3056921407:ℝ)/1000000000000000 := hle

example : Real.log ((329779:ℝ)/(329778:ℝ)) ≤ (3032338374:ℝ)/1000000000000000 := by
  have hq : (329779:ℝ)/(329778:ℝ) = 1 + (1:ℝ)/(329778:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(329778:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(329778:ℝ))^(k+1) / (k+1)) = (163130046593:ℝ)/(53796782070328428:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (163130046593:ℝ)/(53796782070328428:ℝ) ≤ (3032338374:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((329779:ℝ)/(329778:ℝ))
      = Real.log (1 + (1:ℝ)/(329778:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(329778:ℝ))^(k+1) / (k+1) := hL
    _ = (163130046593:ℝ)/(53796782070328428:ℝ) := hV
    _ ≤ (3032338374:ℝ)/1000000000000000 := hle

example : Real.log ((332393:ℝ)/(332392:ℝ)) ≤ (3008491469:ℝ)/1000000000000000 := by
  have hq : (332393:ℝ)/(332392:ℝ) = 1 + (1:ℝ)/(332392:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(332392:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(332392:ℝ))^(k+1) / (k+1)) = (331452826405:ℝ)/(110172433600740864:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (331452826405:ℝ)/(110172433600740864:ℝ) ≤ (3008491469:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((332393:ℝ)/(332392:ℝ))
      = Real.log (1 + (1:ℝ)/(332392:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(332392:ℝ))^(k+1) / (k+1) := hL
    _ = (331452826405:ℝ)/(110172433600740864:ℝ) := hV
    _ ≤ (3008491469:ℝ)/1000000000000000 := hle

example : Real.log ((335173:ℝ)/(335172:ℝ)) ≤ (2983538329:ℝ)/1000000000000000 := by
  have hq : (335173:ℝ)/(335172:ℝ) = 1 + (1:ℝ)/(335172:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(335172:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(335172:ℝ))^(k+1) / (k+1)) = (337020305995:ℝ)/(112959938511025344:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (337020305995:ℝ)/(112959938511025344:ℝ) ≤ (2983538329:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((335173:ℝ)/(335172:ℝ))
      = Real.log (1 + (1:ℝ)/(335172:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(335172:ℝ))^(k+1) / (k+1) := hL
    _ = (337020305995:ℝ)/(112959938511025344:ℝ) := hV
    _ ≤ (2983538329:ℝ)/1000000000000000 := hle

example : Real.log ((337957:ℝ)/(337956:ℝ)) ≤ (2958960696:ℝ)/1000000000000000 := by
  have hq : (337957:ℝ)/(337956:ℝ) = 1 + (1:ℝ)/(337956:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(337956:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(337956:ℝ))^(k+1) / (k+1)) = (342642266875:ℝ)/(115798181265056448:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (342642266875:ℝ)/(115798181265056448:ℝ) ≤ (2958960696:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((337957:ℝ)/(337956:ℝ))
      = Real.log (1 + (1:ℝ)/(337956:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(337956:ℝ))^(k+1) / (k+1) := hL
    _ = (342642266875:ℝ)/(115798181265056448:ℝ) := hV
    _ ≤ (2958960696:ℝ)/1000000000000000 := hle

example : Real.log ((340787:ℝ)/(340786:ℝ)) ≤ (2934388541:ℝ)/1000000000000000 := by
  have hq : (340787:ℝ)/(340786:ℝ) = 1 + (1:ℝ)/(340786:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(340786:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(340786:ℝ))^(k+1) / (k+1)) = (174202391105:ℝ)/(59365823156261484:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (174202391105:ℝ)/(59365823156261484:ℝ) ≤ (2934388541:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((340787:ℝ)/(340786:ℝ))
      = Real.log (1 + (1:ℝ)/(340786:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(340786:ℝ))^(k+1) / (k+1) := hL
    _ = (174202391105:ℝ)/(59365823156261484:ℝ) := hV
    _ ≤ (2934388541:ℝ)/1000000000000000 := hle

example : Real.log ((343423:ℝ)/(343422:ℝ)) ≤ (2911865124:ℝ)/1000000000000000 := by
  have hq : (343423:ℝ)/(343422:ℝ) = 1 + (1:ℝ)/(343422:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(343422:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(343422:ℝ))^(k+1) / (k+1)) = (44226936890:ℝ)/(15188525234095293:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (44226936890:ℝ)/(15188525234095293:ℝ) ≤ (2911865124:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((343423:ℝ)/(343422:ℝ))
      = Real.log (1 + (1:ℝ)/(343422:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(343422:ℝ))^(k+1) / (k+1) := hL
    _ = (44226936890:ℝ)/(15188525234095293:ℝ) := hV
    _ ≤ (2911865124:ℝ)/1000000000000000 := hle

example : Real.log ((346217:ℝ)/(346216:ℝ)) ≤ (2888366096:ℝ)/1000000000000000 := by
  have hq : (346217:ℝ)/(346216:ℝ) = 1 + (1:ℝ)/(346216:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(346216:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(346216:ℝ))^(k+1) / (k+1)) = (359596036645:ℝ)/(124498081221017088:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (359596036645:ℝ)/(124498081221017088:ℝ) ≤ (2888366096:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((346217:ℝ)/(346216:ℝ))
      = Real.log (1 + (1:ℝ)/(346216:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(346216:ℝ))^(k+1) / (k+1) := hL
    _ = (359596036645:ℝ)/(124498081221017088:ℝ) := hV
    _ ≤ (2888366096:ℝ)/1000000000000000 := hle

example : Real.log ((348989:ℝ)/(348988:ℝ)) ≤ (2865423934:ℝ)/1000000000000000 := by
  have hq : (348989:ℝ)/(348988:ℝ) = 1 + (1:ℝ)/(348988:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(348988:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(348988:ℝ))^(k+1) / (k+1)) = (365377348951:ℝ)/(127512492944298816:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (365377348951:ℝ)/(127512492944298816:ℝ) ≤ (2865423934:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((348989:ℝ)/(348988:ℝ))
      = Real.log (1 + (1:ℝ)/(348988:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(348988:ℝ))^(k+1) / (k+1) := hL
    _ = (365377348951:ℝ)/(127512492944298816:ℝ) := hV
    _ ≤ (2865423934:ℝ)/1000000000000000 := hle

example : Real.log ((351707:ℝ)/(351706:ℝ)) ≤ (2843279839:ℝ)/1000000000000000 := by
  have hq : (351707:ℝ)/(351706:ℝ) = 1 + (1:ℝ)/(351706:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(351706:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(351706:ℝ))^(k+1) / (k+1)) = (185545401875:ℝ)/(65257523884505724:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (185545401875:ℝ)/(65257523884505724:ℝ) ≤ (2843279839:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((351707:ℝ)/(351706:ℝ))
      = Real.log (1 + (1:ℝ)/(351706:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(351706:ℝ))^(k+1) / (k+1) := hL
    _ = (185545401875:ℝ)/(65257523884505724:ℝ) := hV
    _ ≤ (2843279839:ℝ)/1000000000000000 := hle

example : Real.log ((354463:ℝ)/(354462:ℝ)) ≤ (2821172904:ℝ)/1000000000000000 := by
  have hq : (354463:ℝ)/(354462:ℝ) = 1 + (1:ℝ)/(354462:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(354462:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(354462:ℝ))^(k+1) / (k+1)) = (47116174580:ℝ)/(16700917032052173:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (47116174580:ℝ)/(16700917032052173:ℝ) ≤ (2821172904:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((354463:ℝ)/(354462:ℝ))
      = Real.log (1 + (1:ℝ)/(354462:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(354462:ℝ))^(k+1) / (k+1) := hL
    _ = (47116174580:ℝ)/(16700917032052173:ℝ) := hV
    _ ≤ (2821172904:ℝ)/1000000000000000 := hle

example : Real.log ((357349:ℝ)/(357348:ℝ)) ≤ (2798388689:ℝ)/1000000000000000 := by
  have hq : (357349:ℝ)/(357348:ℝ) = 1 + (1:ℝ)/(357348:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(357348:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(357348:ℝ))^(k+1) / (k+1)) = (383092243291:ℝ)/(136897438501584576:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (383092243291:ℝ)/(136897438501584576:ℝ) ≤ (2798388689:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((357349:ℝ)/(357348:ℝ))
      = Real.log (1 + (1:ℝ)/(357348:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(357348:ℝ))^(k+1) / (k+1) := hL
    _ = (383092243291:ℝ)/(136897438501584576:ℝ) := hV
    _ ≤ (2798388689:ℝ)/1000000000000000 := hle

example : Real.log ((360023:ℝ)/(360022:ℝ)) ≤ (2777604179:ℝ)/1000000000000000 := by
  have hq : (360023:ℝ)/(360022:ℝ) = 1 + (1:ℝ)/(360022:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(360022:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(360022:ℝ))^(k+1) / (k+1)) = (97211745355:ℝ)/(34998415592047986:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (97211745355:ℝ)/(34998415592047986:ℝ) ≤ (2777604179:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((360023:ℝ)/(360022:ℝ))
      = Real.log (1 + (1:ℝ)/(360022:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(360022:ℝ))^(k+1) / (k+1) := hL
    _ = (97211745355:ℝ)/(34998415592047986:ℝ) := hV
    _ ≤ (2777604179:ℝ)/1000000000000000 := hle

example : Real.log ((362927:ℝ)/(362926:ℝ)) ≤ (2755378845:ℝ)/1000000000000000 := by
  have hq : (362927:ℝ)/(362926:ℝ) = 1 + (1:ℝ)/(362926:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(362926:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(362926:ℝ))^(k+1) / (k+1)) = (49393162505:ℝ)/(17926087591859541:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (49393162505:ℝ)/(17926087591859541:ℝ) ≤ (2755378845:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((362927:ℝ)/(362926:ℝ))
      = Real.log (1 + (1:ℝ)/(362926:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(362926:ℝ))^(k+1) / (k+1) := hL
    _ = (49393162505:ℝ)/(17926087591859541:ℝ) := hV
    _ ≤ (2755378845:ℝ)/1000000000000000 := hle

example : Real.log ((365567:ℝ)/(365566:ℝ)) ≤ (2735480413:ℝ)/1000000000000000 := by
  have hq : (365567:ℝ)/(365566:ℝ) = 1 + (1:ℝ)/(365566:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(365566:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(365566:ℝ))^(k+1) / (k+1)) = (50114369090:ℝ)/(18320134507928061:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (50114369090:ℝ)/(18320134507928061:ℝ) ≤ (2735480413:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((365567:ℝ)/(365566:ℝ))
      = Real.log (1 + (1:ℝ)/(365566:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(365566:ℝ))^(k+1) / (k+1) := hL
    _ = (50114369090:ℝ)/(18320134507928061:ℝ) := hV
    _ ≤ (2735480413:ℝ)/1000000000000000 := hle

example : Real.log ((368243:ℝ)/(368242:ℝ)) ≤ (2715601813:ℝ)/1000000000000000 := by
  have hq : (368243:ℝ)/(368242:ℝ) = 1 + (1:ℝ)/(368242:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(368242:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(368242:ℝ))^(k+1) / (k+1)) = (203402979665:ℝ)/(74901621739242732:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (203402979665:ℝ)/(74901621739242732:ℝ) ≤ (2715601813:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((368243:ℝ)/(368242:ℝ))
      = Real.log (1 + (1:ℝ)/(368242:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(368242:ℝ))^(k+1) / (k+1) := hL
    _ = (203402979665:ℝ)/(74901621739242732:ℝ) := hV
    _ ≤ (2715601813:ℝ)/1000000000000000 := hle

example : Real.log ((371353:ℝ)/(371352:ℝ)) ≤ (2692859212:ℝ)/1000000000000000 := by
  have hq : (371353:ℝ)/(371352:ℝ) = 1 + (1:ℝ)/(371352:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(371352:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(371352:ℝ))^(k+1) / (k+1)) = (413706366685:ℝ)/(153630893534298624:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (413706366685:ℝ)/(153630893534298624:ℝ) ≤ (2692859212:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((371353:ℝ)/(371352:ℝ))
      = Real.log (1 + (1:ℝ)/(371352:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(371352:ℝ))^(k+1) / (k+1) := hL
    _ = (413706366685:ℝ)/(153630893534298624:ℝ) := hV
    _ ≤ (2692859212:ℝ)/1000000000000000 := hle

example : Real.log ((374117:ℝ)/(374116:ℝ)) ≤ (2672964172:ℝ)/1000000000000000 := by
  have hq : (374117:ℝ)/(374116:ℝ) = 1 + (1:ℝ)/(374116:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(374116:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(374116:ℝ))^(k+1) / (k+1)) = (419887783195:ℝ)/(157086947841578688:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (419887783195:ℝ)/(157086947841578688:ℝ) ≤ (2672964172:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((374117:ℝ)/(374116:ℝ))
      = Real.log (1 + (1:ℝ)/(374116:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(374116:ℝ))^(k+1) / (k+1) := hL
    _ = (419887783195:ℝ)/(157086947841578688:ℝ) := hV
    _ ≤ (2672964172:ℝ)/1000000000000000 := hle

example : Real.log ((376679:ℝ)/(376678:ℝ)) ≤ (2654783856:ℝ)/1000000000000000 := by
  have hq : (376679:ℝ)/(376678:ℝ) = 1 + (1:ℝ)/(376678:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(376678:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(376678:ℝ))^(k+1) / (k+1)) = (106414595509:ℝ)/(40084090214413314:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (106414595509:ℝ)/(40084090214413314:ℝ) ≤ (2654783856:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((376679:ℝ)/(376678:ℝ))
      = Real.log (1 + (1:ℝ)/(376678:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(376678:ℝ))^(k+1) / (k+1) := hL
    _ = (106414595509:ℝ)/(40084090214413314:ℝ) := hV
    _ ≤ (2654783856:ℝ)/1000000000000000 := hle

example : Real.log ((379399:ℝ)/(379398:ℝ)) ≤ (2635751065:ℝ)/1000000000000000 := by
  have hq : (379399:ℝ)/(379398:ℝ) = 1 + (1:ℝ)/(379398:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(379398:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(379398:ℝ))^(k+1) / (k+1)) = (107956989529:ℝ)/(40958719891794594:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (107956989529:ℝ)/(40958719891794594:ℝ) ≤ (2635751065:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((379399:ℝ)/(379398:ℝ))
      = Real.log (1 + (1:ℝ)/(379398:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(379398:ℝ))^(k+1) / (k+1) := hL
    _ = (107956989529:ℝ)/(40958719891794594:ℝ) := hV
    _ ≤ (2635751065:ℝ)/1000000000000000 := hle

example : Real.log ((382229:ℝ)/(382228:ℝ)) ≤ (2616236101:ℝ)/1000000000000000 := by
  have hq : (382229:ℝ)/(382228:ℝ) = 1 + (1:ℝ)/(382228:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(382228:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(382228:ℝ))^(k+1) / (k+1)) = (438294158611:ℝ)/(167528518804549056:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (438294158611:ℝ)/(167528518804549056:ℝ) ≤ (2616236101:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((382229:ℝ)/(382228:ℝ))
      = Real.log (1 + (1:ℝ)/(382228:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(382228:ℝ))^(k+1) / (k+1) := hL
    _ = (438294158611:ℝ)/(167528518804549056:ℝ) := hV
    _ ≤ (2616236101:ℝ)/1000000000000000 := hle

example : Real.log ((384907:ℝ)/(384906:ℝ)) ≤ (2598033550:ℝ)/1000000000000000 := by
  have hq : (384907:ℝ)/(384906:ℝ) = 1 + (1:ℝ)/(384906:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(384906:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(384906:ℝ))^(k+1) / (k+1)) = (222228654575:ℝ)/(85537253632124124:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (222228654575:ℝ)/(85537253632124124:ℝ) ≤ (2598033550:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((384907:ℝ)/(384906:ℝ))
      = Real.log (1 + (1:ℝ)/(384906:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(384906:ℝ))^(k+1) / (k+1) := hL
    _ = (222228654575:ℝ)/(85537253632124124:ℝ) := hV
    _ ≤ (2598033550:ℝ)/1000000000000000 := hle

example : Real.log ((387799:ℝ)/(387798:ℝ)) ≤ (2578658764:ℝ)/1000000000000000 := by
  have hq : (387799:ℝ)/(387798:ℝ) = 1 + (1:ℝ)/(387798:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(387798:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(387798:ℝ))^(k+1) / (k+1)) = (112790321179:ℝ)/(43739917367710194:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (112790321179:ℝ)/(43739917367710194:ℝ) ≤ (2578658764:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((387799:ℝ)/(387798:ℝ))
      = Real.log (1 + (1:ℝ)/(387798:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(387798:ℝ))^(k+1) / (k+1) := hL
    _ = (112790321179:ℝ)/(43739917367710194:ℝ) := hV
    _ ≤ (2578658764:ℝ)/1000000000000000 := hle

example : Real.log ((390499:ℝ)/(390498:ℝ)) ≤ (2560829300:ℝ)/1000000000000000 := by
  have hq : (390499:ℝ)/(390498:ℝ) = 1 + (1:ℝ)/(390498:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(390498:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(390498:ℝ))^(k+1) / (k+1)) = (228732739133:ℝ)/(89319791532278988:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (228732739133:ℝ)/(89319791532278988:ℝ) ≤ (2560829300:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((390499:ℝ)/(390498:ℝ))
      = Real.log (1 + (1:ℝ)/(390498:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(390498:ℝ))^(k+1) / (k+1) := hL
    _ = (228732739133:ℝ)/(89319791532278988:ℝ) := hV
    _ ≤ (2560829300:ℝ)/1000000000000000 := hle

example : Real.log ((393103:ℝ)/(393102:ℝ)) ≤ (2543865787:ℝ)/1000000000000000 := by
  have hq : (393103:ℝ)/(393102:ℝ) = 1 + (1:ℝ)/(393102:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(393102:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(393102:ℝ))^(k+1) / (k+1)) = (57948369695:ℝ)/(22779648998016453:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (57948369695:ℝ)/(22779648998016453:ℝ) ≤ (2543865787:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((393103:ℝ)/(393102:ℝ))
      = Real.log (1 + (1:ℝ)/(393102:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(393102:ℝ))^(k+1) / (k+1) := hL
    _ = (57948369695:ℝ)/(22779648998016453:ℝ) := hV
    _ ≤ (2543865787:ℝ)/1000000000000000 := hle

example : Real.log ((395953:ℝ)/(395952:ℝ)) ≤ (2525555466:ℝ)/1000000000000000 := by
  have hq : (395953:ℝ)/(395952:ℝ) = 1 + (1:ℝ)/(395952:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(395952:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(395952:ℝ))^(k+1) / (k+1)) = (470333364985:ℝ)/(186229671699124224:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (470333364985:ℝ)/(186229671699124224:ℝ) ≤ (2525555466:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((395953:ℝ)/(395952:ℝ))
      = Real.log (1 + (1:ℝ)/(395952:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(395952:ℝ))^(k+1) / (k+1) := hL
    _ = (470333364985:ℝ)/(186229671699124224:ℝ) := hV
    _ ≤ (2525555466:ℝ)/1000000000000000 := hle

example : Real.log ((398543:ℝ)/(398542:ℝ)) ≤ (2509142690:ℝ)/1000000000000000 := by
  have hq : (398543:ℝ)/(398542:ℝ) = 1 + (1:ℝ)/(398542:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(398542:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(398542:ℝ))^(k+1) / (k+1)) = (59563322435:ℝ)/(23738515431538533:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (59563322435:ℝ)/(23738515431538533:ℝ) ≤ (2509142690:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((398543:ℝ)/(398542:ℝ))
      = Real.log (1 + (1:ℝ)/(398542:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(398542:ℝ))^(k+1) / (k+1) := hL
    _ = (59563322435:ℝ)/(23738515431538533:ℝ) := hV
    _ ≤ (2509142690:ℝ)/1000000000000000 := hle

example : Real.log ((401593:ℝ)/(401592:ℝ)) ≤ (2490086345:ℝ)/1000000000000000 := by
  have hq : (401593:ℝ)/(401592:ℝ) = 1 + (1:ℝ)/(401592:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(401592:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(401592:ℝ))^(k+1) / (k+1)) = (483827801005:ℝ)/(194301616175000064:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (483827801005:ℝ)/(194301616175000064:ℝ) ≤ (2490086345:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((401593:ℝ)/(401592:ℝ))
      = Real.log (1 + (1:ℝ)/(401592:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(401592:ℝ))^(k+1) / (k+1) := hL
    _ = (483827801005:ℝ)/(194301616175000064:ℝ) := hV
    _ ≤ (2490086345:ℝ)/1000000000000000 := hle

example : Real.log ((404489:ℝ)/(404488:ℝ)) ≤ (2472258174:ℝ)/1000000000000000 := by
  have hq : (404489:ℝ)/(404488:ℝ) = 1 + (1:ℝ)/(404488:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(404488:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(404488:ℝ))^(k+1) / (k+1)) = (490831019701:ℝ)/(198535502912226816:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (490831019701:ℝ)/(198535502912226816:ℝ) ≤ (2472258174:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((404489:ℝ)/(404488:ℝ))
      = Real.log (1 + (1:ℝ)/(404488:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(404488:ℝ))^(k+1) / (k+1) := hL
    _ = (490831019701:ℝ)/(198535502912226816:ℝ) := hV
    _ ≤ (2472258174:ℝ)/1000000000000000 := hle

example : Real.log ((407357:ℝ)/(407356:ℝ)) ≤ (2454852201:ℝ)/1000000000000000 := by
  have hq : (407357:ℝ)/(407356:ℝ) = 1 + (1:ℝ)/(407356:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(407356:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(407356:ℝ))^(k+1) / (k+1)) = (497816121175:ℝ)/(202788632765322048:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (497816121175:ℝ)/(202788632765322048:ℝ) ≤ (2454852201:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((407357:ℝ)/(407356:ℝ))
      = Real.log (1 + (1:ℝ)/(407356:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(407356:ℝ))^(k+1) / (k+1) := hL
    _ = (497816121175:ℝ)/(202788632765322048:ℝ) := hV
    _ ≤ (2454852201:ℝ)/1000000000000000 := hle

example : Real.log ((409999:ℝ)/(409998:ℝ)) ≤ (2439033315:ℝ)/1000000000000000 := by
  have hq : (409999:ℝ)/(409998:ℝ) = 1 + (1:ℝ)/(409998:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(409998:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(409998:ℝ))^(k+1) / (k+1)) = (63036808127:ℝ)/(25844996776844997:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (63036808127:ℝ)/(25844996776844997:ℝ) ≤ (2439033315:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((409999:ℝ)/(409998:ℝ))
      = Real.log (1 + (1:ℝ)/(409998:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(409998:ℝ))^(k+1) / (k+1) := hL
    _ = (63036808127:ℝ)/(25844996776844997:ℝ) := hV
    _ ≤ (2439033315:ℝ)/1000000000000000 := hle

example : Real.log ((412739:ℝ)/(412738:ℝ)) ≤ (2422841583:ℝ)/1000000000000000 := by
  have hq : (412739:ℝ)/(412738:ℝ) = 1 + (1:ℝ)/(412738:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(412738:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(412738:ℝ))^(k+1) / (k+1)) = (255528675413:ℝ)/(105466522196896908:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (255528675413:ℝ)/(105466522196896908:ℝ) ≤ (2422841583:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((412739:ℝ)/(412738:ℝ))
      = Real.log (1 + (1:ℝ)/(412738:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(412738:ℝ))^(k+1) / (k+1) := hL
    _ = (255528675413:ℝ)/(105466522196896908:ℝ) := hV
    _ ≤ (2422841583:ℝ)/1000000000000000 := hle

example : Real.log ((415543:ℝ)/(415542:ℝ)) ≤ (2406492719:ℝ)/1000000000000000 := by
  have hq : (415543:ℝ)/(415542:ℝ) = 1 + (1:ℝ)/(415542:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(415542:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(415542:ℝ))^(k+1) / (k+1)) = (129506209495:ℝ)/(53815334059050066:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (129506209495:ℝ)/(53815334059050066:ℝ) ≤ (2406492719:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((415543:ℝ)/(415542:ℝ))
      = Real.log (1 + (1:ℝ)/(415542:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(415542:ℝ))^(k+1) / (k+1) := hL
    _ = (129506209495:ℝ)/(53815334059050066:ℝ) := hV
    _ ≤ (2406492719:ℝ)/1000000000000000 := hle

example : Real.log ((418289:ℝ)/(418288:ℝ)) ≤ (2390694462:ℝ)/1000000000000000 := by
  have hq : (418289:ℝ)/(418288:ℝ) = 1 + (1:ℝ)/(418288:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(418288:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(418288:ℝ))^(k+1) / (k+1)) = (524893925401:ℝ)/(219557092714991616:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (524893925401:ℝ)/(219557092714991616:ℝ) ≤ (2390694462:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((418289:ℝ)/(418288:ℝ))
      = Real.log (1 + (1:ℝ)/(418288:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(418288:ℝ))^(k+1) / (k+1) := hL
    _ = (524893925401:ℝ)/(219557092714991616:ℝ) := hV
    _ ≤ (2390694462:ℝ)/1000000000000000 := hle

example : Real.log ((421159:ℝ)/(421158:ℝ)) ≤ (2374402988:ℝ)/1000000000000000 := by
  have hq : (421159:ℝ)/(421158:ℝ) = 1 + (1:ℝ)/(421158:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(421158:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(421158:ℝ))^(k+1) / (k+1)) = (133030387789:ℝ)/(56026878575607234:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (133030387789:ℝ)/(56026878575607234:ℝ) ≤ (2374402988:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((421159:ℝ)/(421158:ℝ))
      = Real.log (1 + (1:ℝ)/(421158:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(421158:ℝ))^(k+1) / (k+1) := hL
    _ = (133030387789:ℝ)/(56026878575607234:ℝ) := hV
    _ ≤ (2374402988:ℝ)/1000000000000000 := hle

example : Real.log ((423883:ℝ)/(423882:ℝ)) ≤ (2359144340:ℝ)/1000000000000000 := by
  have hq : (423883:ℝ)/(423882:ℝ) = 1 + (1:ℝ)/(423882:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(423882:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(423882:ℝ))^(k+1) / (k+1)) = (269513606975:ℝ)/(114242101508527452:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (269513606975:ℝ)/(114242101508527452:ℝ) ≤ (2359144340:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((423883:ℝ)/(423882:ℝ))
      = Real.log (1 + (1:ℝ)/(423882:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(423882:ℝ))^(k+1) / (k+1) := hL
    _ = (269513606975:ℝ)/(114242101508527452:ℝ) := hV
    _ ≤ (2359144340:ℝ)/1000000000000000 := hle

example : Real.log ((426863:ℝ)/(426862:ℝ)) ≤ (2342674750:ℝ)/1000000000000000 := by
  have hq : (426863:ℝ)/(426862:ℝ) = 1 + (1:ℝ)/(426862:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(426862:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(426862:ℝ))^(k+1) / (k+1)) = (68329107605:ℝ)/(29167133695025973:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (68329107605:ℝ)/(29167133695025973:ℝ) ≤ (2342674750:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((426863:ℝ)/(426862:ℝ))
      = Real.log (1 + (1:ℝ)/(426862:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(426862:ℝ))^(k+1) / (k+1) := hL
    _ = (68329107605:ℝ)/(29167133695025973:ℝ) := hV
    _ ≤ (2342674750:ℝ)/1000000000000000 := hle

example : Real.log ((429599:ℝ)/(429598:ℝ)) ≤ (2327754870:ℝ)/1000000000000000 := by
  have hq : (429599:ℝ)/(429598:ℝ) = 1 + (1:ℝ)/(429598:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(429598:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(429598:ℝ))^(k+1) / (k+1)) = (69207835052:ℝ)/(29731582126573197:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (69207835052:ℝ)/(29731582126573197:ℝ) ≤ (2327754870:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((429599:ℝ)/(429598:ℝ))
      = Real.log (1 + (1:ℝ)/(429598:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(429598:ℝ))^(k+1) / (k+1) := hL
    _ = (69207835052:ℝ)/(29731582126573197:ℝ) := hV
    _ ≤ (2327754870:ℝ)/1000000000000000 := hle

example : Real.log ((432203:ℝ)/(432202:ℝ)) ≤ (2313730255:ℝ)/1000000000000000 := by
  have hq : (432203:ℝ)/(432202:ℝ) = 1 + (1:ℝ)/(432202:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(432202:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(432202:ℝ))^(k+1) / (k+1)) = (280197529055:ℝ)/(121102072551339612:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (280197529055:ℝ)/(121102072551339612:ℝ) ≤ (2313730255:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((432203:ℝ)/(432202:ℝ))
      = Real.log (1 + (1:ℝ)/(432202:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(432202:ℝ))^(k+1) / (k+1) := hL
    _ = (280197529055:ℝ)/(121102072551339612:ℝ) := hV
    _ ≤ (2313730255:ℝ)/1000000000000000 := hle

example : Real.log ((434923:ℝ)/(434922:ℝ)) ≤ (2299260215:ℝ)/1000000000000000 := by
  have hq : (434923:ℝ)/(434922:ℝ) = 1 + (1:ℝ)/(434922:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(434922:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(434922:ℝ))^(k+1) / (k+1)) = (283735392935:ℝ)/(123402906433718172:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (283735392935:ℝ)/(123402906433718172:ℝ) ≤ (2299260215:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((434923:ℝ)/(434922:ℝ))
      = Real.log (1 + (1:ℝ)/(434922:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(434922:ℝ))^(k+1) / (k+1) := hL
    _ = (283735392935:ℝ)/(123402906433718172:ℝ) := hV
    _ ≤ (2299260215:ℝ)/1000000000000000 := hle

example : Real.log ((437677:ℝ)/(437676:ℝ)) ≤ (2284792537:ℝ)/1000000000000000 := by
  have hq : (437677:ℝ)/(437676:ℝ) = 1 + (1:ℝ)/(437676:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(437676:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(437676:ℝ))^(k+1) / (k+1)) = (574680186415:ℝ)/(251524012609355328:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (574680186415:ℝ)/(251524012609355328:ℝ) ≤ (2284792537:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((437677:ℝ)/(437676:ℝ))
      = Real.log (1 + (1:ℝ)/(437676:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(437676:ℝ))^(k+1) / (k+1) := hL
    _ = (574680186415:ℝ)/(251524012609355328:ℝ) := hV
    _ ≤ (2284792537:ℝ)/1000000000000000 := hle

example : Real.log ((440669:ℝ)/(440668:ℝ)) ≤ (2269279517:ℝ)/1000000000000000 := by
  have hq : (440669:ℝ)/(440668:ℝ) = 1 + (1:ℝ)/(440668:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(440668:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(440668:ℝ))^(k+1) / (k+1)) = (582564197671:ℝ)/(256717691141272896:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (582564197671:ℝ)/(256717691141272896:ℝ) ≤ (2269279517:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((440669:ℝ)/(440668:ℝ))
      = Real.log (1 + (1:ℝ)/(440668:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(440668:ℝ))^(k+1) / (k+1) := hL
    _ = (582564197671:ℝ)/(256717691141272896:ℝ) := hV
    _ ≤ (2269279517:ℝ)/1000000000000000 := hle

example : Real.log ((443263:ℝ)/(443262:ℝ)) ≤ (2255999550:ℝ)/1000000000000000 := by
  have hq : (443263:ℝ)/(443262:ℝ) = 1 + (1:ℝ)/(443262:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(443262:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(443262:ℝ))^(k+1) / (k+1)) = (73680367130:ℝ)/(32659743734947773:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (73680367130:ℝ)/(32659743734947773:ℝ) ≤ (2255999550:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((443263:ℝ)/(443262:ℝ))
      = Real.log (1 + (1:ℝ)/(443262:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(443262:ℝ))^(k+1) / (k+1) := hL
    _ = (73680367130:ℝ)/(32659743734947773:ℝ) := hV
    _ ≤ (2255999550:ℝ)/1000000000000000 := hle

example : Real.log ((446009:ℝ)/(446008:ℝ)) ≤ (2242109737:ℝ)/1000000000000000 := by
  have hq : (446009:ℝ)/(446008:ℝ) = 1 + (1:ℝ)/(446008:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(446008:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(446008:ℝ))^(k+1) / (k+1)) = (596768739181:ℝ)/(266163930208897536:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (596768739181:ℝ)/(266163930208897536:ℝ) ≤ (2242109737:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((446009:ℝ)/(446008:ℝ))
      = Real.log (1 + (1:ℝ)/(446008:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(446008:ℝ))^(k+1) / (k+1) := hL
    _ = (596768739181:ℝ)/(266163930208897536:ℝ) := hV
    _ ≤ (2242109737:ℝ)/1000000000000000 := hle

example : Real.log ((449117:ℝ)/(449116:ℝ)) ≤ (2226593769:ℝ)/1000000000000000 := by
  have hq : (449117:ℝ)/(449116:ℝ) = 1 + (1:ℝ)/(449116:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(449116:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(449116:ℝ))^(k+1) / (k+1)) = (605114870695:ℝ)/(271767072824378688:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (605114870695:ℝ)/(271767072824378688:ℝ) ≤ (2226593769:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((449117:ℝ)/(449116:ℝ))
      = Real.log (1 + (1:ℝ)/(449116:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(449116:ℝ))^(k+1) / (k+1) := hL
    _ = (605114870695:ℝ)/(271767072824378688:ℝ) := hV
    _ ≤ (2226593769:ℝ)/1000000000000000 := hle

example : Real.log ((451753:ℝ)/(451752:ℝ)) ≤ (2213601476:ℝ)/1000000000000000 := by
  have hq : (451753:ℝ)/(451752:ℝ) = 1 + (1:ℝ)/(451752:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(451752:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(451752:ℝ))^(k+1) / (k+1)) = (612238930885:ℝ)/(276580467624513024:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (612238930885:ℝ)/(276580467624513024:ℝ) ≤ (2213601476:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((451753:ℝ)/(451752:ℝ))
      = Real.log (1 + (1:ℝ)/(451752:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(451752:ℝ))^(k+1) / (k+1) := hL
    _ = (612238930885:ℝ)/(276580467624513024:ℝ) := hV
    _ ≤ (2213601476:ℝ)/1000000000000000 := hle

example : Real.log ((454777:ℝ)/(454776:ℝ)) ≤ (2198882310:ℝ)/1000000000000000 := by
  have hq : (454777:ℝ)/(454776:ℝ) = 1 + (1:ℝ)/(454776:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(454776:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(454776:ℝ))^(k+1) / (k+1)) = (620462948365:ℝ)/(282171968037001728:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (620462948365:ℝ)/(282171968037001728:ℝ) ≤ (2198882310:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((454777:ℝ)/(454776:ℝ))
      = Real.log (1 + (1:ℝ)/(454776:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(454776:ℝ))^(k+1) / (k+1) := hL
    _ = (620462948365:ℝ)/(282171968037001728:ℝ) := hV
    _ ≤ (2198882310:ℝ)/1000000000000000 := hle

example : Real.log ((457469:ℝ)/(457468:ℝ)) ≤ (2185942859:ℝ)/1000000000000000 := by
  have hq : (457469:ℝ)/(457468:ℝ) = 1 + (1:ℝ)/(457468:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(457468:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(457468:ℝ))^(k+1) / (k+1)) = (627830226871:ℝ)/(287212552141221696:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (627830226871:ℝ)/(287212552141221696:ℝ) ≤ (2185942859:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((457469:ℝ)/(457468:ℝ))
      = Real.log (1 + (1:ℝ)/(457468:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(457468:ℝ))^(k+1) / (k+1) := hL
    _ = (627830226871:ℝ)/(287212552141221696:ℝ) := hV
    _ ≤ (2185942859:ℝ)/1000000000000000 := hle

example : Real.log ((460373:ℝ)/(460372:ℝ)) ≤ (2172154072:ℝ)/1000000000000000 := by
  have hq : (460373:ℝ)/(460372:ℝ) = 1 + (1:ℝ)/(460372:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(460372:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(460372:ℝ))^(k+1) / (k+1)) = (635826444595:ℝ)/(292717009864196544:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (635826444595:ℝ)/(292717009864196544:ℝ) ≤ (2172154072:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((460373:ℝ)/(460372:ℝ))
      = Real.log (1 + (1:ℝ)/(460372:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(460372:ℝ))^(k+1) / (k+1) := hL
    _ = (635826444595:ℝ)/(292717009864196544:ℝ) := hV
    _ ≤ (2172154072:ℝ)/1000000000000000 := hle

example : Real.log ((463363:ℝ)/(463362:ℝ)) ≤ (2158137529:ℝ)/1000000000000000 := by
  have hq : (463363:ℝ)/(463362:ℝ) = 1 + (1:ℝ)/(463362:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(463362:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(463362:ℝ))^(k+1) / (k+1)) = (322056167045:ℝ)/(149228750702330892:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (322056167045:ℝ)/(149228750702330892:ℝ) ≤ (2158137529:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((463363:ℝ)/(463362:ℝ))
      = Real.log (1 + (1:ℝ)/(463362:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(463362:ℝ))^(k+1) / (k+1) := hL
    _ = (322056167045:ℝ)/(149228750702330892:ℝ) := hV
    _ ≤ (2158137529:ℝ)/1000000000000000 := hle

example : Real.log ((466079:ℝ)/(466078:ℝ)) ≤ (2145561318:ℝ)/1000000000000000 := by
  have hq : (466079:ℝ)/(466078:ℝ) = 1 + (1:ℝ)/(466078:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(466078:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(466078:ℝ))^(k+1) / (k+1)) = (81460675892:ℝ)/(37967069628714957:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (81460675892:ℝ)/(37967069628714957:ℝ) ≤ (2145561318:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((466079:ℝ)/(466078:ℝ))
      = Real.log (1 + (1:ℝ)/(466078:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(466078:ℝ))^(k+1) / (k+1) := hL
    _ = (81460675892:ℝ)/(37967069628714957:ℝ) := hV
    _ ≤ (2145561318:ℝ)/1000000000000000 := hle

example : Real.log ((468859:ℝ)/(468858:ℝ)) ≤ (2132839654:ℝ)/1000000000000000 := by
  have hq : (468859:ℝ)/(468858:ℝ) = 1 + (1:ℝ)/(468858:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(468858:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(468858:ℝ))^(k+1) / (k+1)) = (329741384603:ℝ)/(154602050972827068:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (329741384603:ℝ)/(154602050972827068:ℝ) ≤ (2132839654:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((468859:ℝ)/(468858:ℝ))
      = Real.log (1 + (1:ℝ)/(468858:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(468858:ℝ))^(k+1) / (k+1) := hL
    _ = (329741384603:ℝ)/(154602050972827068:ℝ) := hV
    _ ≤ (2132839654:ℝ)/1000000000000000 := hle

example : Real.log ((471589:ℝ)/(471588:ℝ)) ≤ (2120492762:ℝ)/1000000000000000 := by
  have hq : (471589:ℝ)/(471588:ℝ) = 1 + (1:ℝ)/(471588:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(471588:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(471588:ℝ))^(k+1) / (k+1)) = (667185017851:ℝ)/(314636781790708416:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (667185017851:ℝ)/(314636781790708416:ℝ) ≤ (2120492762:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((471589:ℝ)/(471588:ℝ))
      = Real.log (1 + (1:ℝ)/(471588:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(471588:ℝ))^(k+1) / (k+1) := hL
    _ = (667185017851:ℝ)/(314636781790708416:ℝ) := hV
    _ ≤ (2120492762:ℝ)/1000000000000000 := hle

example : Real.log ((474359:ℝ)/(474358:ℝ)) ≤ (2108110218:ℝ)/1000000000000000 := by
  have hq : (474359:ℝ)/(474358:ℝ) = 1 + (1:ℝ)/(474358:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(474358:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(474358:ℝ))^(k+1) / (k+1)) = (168761456239:ℝ)/(80053431239318034:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (168761456239:ℝ)/(80053431239318034:ℝ) ≤ (2108110218:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((474359:ℝ)/(474358:ℝ))
      = Real.log (1 + (1:ℝ)/(474358:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(474358:ℝ))^(k+1) / (k+1) := hL
    _ = (168761456239:ℝ)/(80053431239318034:ℝ) := hV
    _ ≤ (2108110218:ℝ)/1000000000000000 := hle

example : Real.log ((476977:ℝ)/(476976:ℝ)) ≤ (2096539349:ℝ)/1000000000000000 := by
  have hq : (476977:ℝ)/(476976:ℝ) = 1 + (1:ℝ)/(476976:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(476976:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(476976:ℝ))^(k+1) / (k+1)) = (682517598265:ℝ)/(325544855208726528:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (682517598265:ℝ)/(325544855208726528:ℝ) ≤ (2096539349:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((476977:ℝ)/(476976:ℝ))
      = Real.log (1 + (1:ℝ)/(476976:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(476976:ℝ))^(k+1) / (k+1) := hL
    _ = (682517598265:ℝ)/(325544855208726528:ℝ) := hV
    _ ≤ (2096539349:ℝ)/1000000000000000 := hle

example : Real.log ((480023:ℝ)/(480022:ℝ)) ≤ (2083235683:ℝ)/1000000000000000 := by
  have hq : (480023:ℝ)/(480022:ℝ) = 1 + (1:ℝ)/(480022:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(480022:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(480022:ℝ))^(k+1) / (k+1)) = (172815660355:ℝ)/(82955405322727986:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (172815660355:ℝ)/(82955405322727986:ℝ) ≤ (2083235683:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((480023:ℝ)/(480022:ℝ))
      = Real.log (1 + (1:ℝ)/(480022:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(480022:ℝ))^(k+1) / (k+1) := hL
    _ = (172815660355:ℝ)/(82955405322727986:ℝ) := hV
    _ ≤ (2083235683:ℝ)/1000000000000000 := hle

example : Real.log ((482689:ℝ)/(482688:ℝ)) ≤ (2071729492:ℝ)/1000000000000000 := by
  have hq : (482689:ℝ)/(482688:ℝ) = 1 + (1:ℝ)/(482688:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(482688:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(482688:ℝ))^(k+1) / (k+1)) = (698962392001:ℝ)/(337381108551254016:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (698962392001:ℝ)/(337381108551254016:ℝ) ≤ (2071729492:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((482689:ℝ)/(482688:ℝ))
      = Real.log (1 + (1:ℝ)/(482688:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(482688:ℝ))^(k+1) / (k+1) := hL
    _ = (698962392001:ℝ)/(337381108551254016:ℝ) := hV
    _ ≤ (2071729492:ℝ)/1000000000000000 := hle

example : Real.log ((485729:ℝ)/(485728:ℝ)) ≤ (2058763282:ℝ)/1000000000000000 := by
  have hq : (485729:ℝ)/(485728:ℝ) = 1 + (1:ℝ)/(485728:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(485728:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(485728:ℝ))^(k+1) / (k+1)) = (707794341361:ℝ)/(343795883737645056:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (707794341361:ℝ)/(343795883737645056:ℝ) ≤ (2058763282:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((485729:ℝ)/(485728:ℝ))
      = Real.log (1 + (1:ℝ)/(485728:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(485728:ℝ))^(k+1) / (k+1) := hL
    _ = (707794341361:ℝ)/(343795883737645056:ℝ) := hV
    _ ≤ (2058763282:ℝ)/1000000000000000 := hle

example : Real.log ((488407:ℝ)/(488406:ℝ)) ≤ (2047474800:ℝ)/1000000000000000 := by
  have hq : (488407:ℝ)/(488406:ℝ) = 1 + (1:ℝ)/(488406:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(488406:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(488406:ℝ))^(k+1) / (k+1)) = (178905132475:ℝ)/(87378429584120562:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (178905132475:ℝ)/(87378429584120562:ℝ) ≤ (2047474800:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((488407:ℝ)/(488406:ℝ))
      = Real.log (1 + (1:ℝ)/(488406:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(488406:ℝ))^(k+1) / (k+1) := hL
    _ = (178905132475:ℝ)/(87378429584120562:ℝ) := hV
    _ ≤ (2047474800:ℝ)/1000000000000000 := hle

example : Real.log ((491297:ℝ)/(491296:ℝ)) ≤ (2035430744:ℝ)/1000000000000000 := by
  have hq : (491297:ℝ)/(491296:ℝ) = 1 + (1:ℝ)/(491296:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(491296:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(491296:ℝ))^(k+1) / (k+1)) = (724114541905:ℝ)/(355754940036907008:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (724114541905:ℝ)/(355754940036907008:ℝ) ≤ (2035430744:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((491297:ℝ)/(491296:ℝ))
      = Real.log (1 + (1:ℝ)/(491296:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(491296:ℝ))^(k+1) / (k+1) := hL
    _ = (724114541905:ℝ)/(355754940036907008:ℝ) := hV
    _ ≤ (2035430744:ℝ)/1000000000000000 := hle

example : Real.log ((494083:ℝ)/(494082:ℝ)) ≤ (2023953491:ℝ)/1000000000000000 := by
  have hq : (494083:ℝ)/(494082:ℝ) = 1 + (1:ℝ)/(494082:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(494082:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(494082:ℝ))^(k+1) / (k+1)) = (366175163525:ℝ)/(180920740232279052:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (366175163525:ℝ)/(180920740232279052:ℝ) ≤ (2023953491:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((494083:ℝ)/(494082:ℝ))
      = Real.log (1 + (1:ℝ)/(494082:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(494082:ℝ))^(k+1) / (k+1) := hL
    _ = (366175163525:ℝ)/(180920740232279052:ℝ) := hV
    _ ≤ (2023953491:ℝ)/1000000000000000 := hle

example : Real.log ((496813:ℝ)/(496812:ℝ)) ≤ (2012831804:ℝ)/1000000000000000 := by
  have hq : (496813:ℝ)/(496812:ℝ) = 1 + (1:ℝ)/(496812:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(496812:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(496812:ℝ))^(k+1) / (k+1)) = (740465744815:ℝ)/(367872637845777984:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (740465744815:ℝ)/(367872637845777984:ℝ) ≤ (2012831804:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((496813:ℝ)/(496812:ℝ))
      = Real.log (1 + (1:ℝ)/(496812:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(496812:ℝ))^(k+1) / (k+1) := hL
    _ = (740465744815:ℝ)/(367872637845777984:ℝ) := hV
    _ ≤ (2012831804:ℝ)/1000000000000000 := hle

example : Real.log ((499669:ℝ)/(499668:ℝ)) ≤ (2001326881:ℝ)/1000000000000000 := by
  have hq : (499669:ℝ)/(499668:ℝ) = 1 + (1:ℝ)/(499668:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(499668:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(499668:ℝ))^(k+1) / (k+1)) = (749003581171:ℝ)/(374253495898216896:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (749003581171:ℝ)/(374253495898216896:ℝ) ≤ (2001326881:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((499669:ℝ)/(499668:ℝ))
      = Real.log (1 + (1:ℝ)/(499668:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(499668:ℝ))^(k+1) / (k+1) := hL
    _ = (749003581171:ℝ)/(374253495898216896:ℝ) := hV
    _ ≤ (2001326881:ℝ)/1000000000000000 := hle

example : Real.log ((502543:ℝ)/(502542:ℝ)) ≤ (1989881454:ℝ)/1000000000000000 := by
  have hq : (502543:ℝ)/(502542:ℝ) = 1 + (1:ℝ)/(502542:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(502542:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(502542:ℝ))^(k+1) / (k+1)) = (94705578935:ℝ)/(47593578401926533:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (94705578935:ℝ)/(47593578401926533:ℝ) ≤ (1989881454:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((502543:ℝ)/(502542:ℝ))
      = Real.log (1 + (1:ℝ)/(502542:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(502542:ℝ))^(k+1) / (k+1) := hL
    _ = (94705578935:ℝ)/(47593578401926533:ℝ) := hV
    _ ≤ (1989881454:ℝ)/1000000000000000 := hle

example : Real.log ((505319:ℝ)/(505318:ℝ)) ≤ (1978949911:ℝ)/1000000000000000 := by
  have hq : (505319:ℝ)/(505318:ℝ) = 1 + (1:ℝ)/(505318:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(505318:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(505318:ℝ))^(k+1) / (k+1)) = (191509521349:ℝ)/(96773304063763074:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (191509521349:ℝ)/(96773304063763074:ℝ) ≤ (1978949911:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((505319:ℝ)/(505318:ℝ))
      = Real.log (1 + (1:ℝ)/(505318:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(505318:ℝ))^(k+1) / (k+1) := hL
    _ = (191509521349:ℝ)/(96773304063763074:ℝ) := hV
    _ ≤ (1978949911:ℝ)/1000000000000000 := hle

example : Real.log ((508213:ℝ)/(508212:ℝ)) ≤ (1967680844:ℝ)/1000000000000000 := by
  have hq : (508213:ℝ)/(508212:ℝ) = 1 + (1:ℝ)/(508212:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(508212:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(508212:ℝ))^(k+1) / (k+1)) = (774837548515:ℝ)/(393782127624552384:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (774837548515:ℝ)/(393782127624552384:ℝ) ≤ (1967680844:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((508213:ℝ)/(508212:ℝ))
      = Real.log (1 + (1:ℝ)/(508212:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(508212:ℝ))^(k+1) / (k+1) := hL
    _ = (774837548515:ℝ)/(393782127624552384:ℝ) := hV
    _ ≤ (1967680844:ℝ)/1000000000000000 := hle

example : Real.log ((511013:ℝ)/(511012:ℝ)) ≤ (1956899295:ℝ)/1000000000000000 := by
  have hq : (511013:ℝ)/(511012:ℝ) = 1 + (1:ℝ)/(511012:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(511012:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(511012:ℝ))^(k+1) / (k+1)) = (783399025915:ℝ)/(400326694730261184:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (783399025915:ℝ)/(400326694730261184:ℝ) ≤ (1956899295:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((511013:ℝ)/(511012:ℝ))
      = Real.log (1 + (1:ℝ)/(511012:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(511012:ℝ))^(k+1) / (k+1) := hL
    _ = (783399025915:ℝ)/(400326694730261184:ℝ) := hV
    _ ≤ (1956899295:ℝ)/1000000000000000 := hle

example : Real.log ((513899:ℝ)/(513898:ℝ)) ≤ (1945909554:ℝ)/1000000000000000 := by
  have hq : (513899:ℝ)/(513898:ℝ) = 1 + (1:ℝ)/(513898:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(513898:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(513898:ℝ))^(k+1) / (k+1)) = (396136346183:ℝ)/(203573874098860188:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (396136346183:ℝ)/(203573874098860188:ℝ) ≤ (1945909554:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((513899:ℝ)/(513898:ℝ))
      = Real.log (1 + (1:ℝ)/(513898:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(513898:ℝ))^(k+1) / (k+1) := hL
    _ = (396136346183:ℝ)/(203573874098860188:ℝ) := hV
    _ ≤ (1945909554:ℝ)/1000000000000000 := hle

example : Real.log ((516689:ℝ)/(516688:ℝ)) ≤ (1935402086:ℝ)/1000000000000000 := by
  have hq : (516689:ℝ)/(516688:ℝ) = 1 + (1:ℝ)/(516688:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(516688:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(516688:ℝ))^(k+1) / (k+1)) = (800898693001:ℝ)/(413815144338518016:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (800898693001:ℝ)/(413815144338518016:ℝ) ≤ (1935402086:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((516689:ℝ)/(516688:ℝ))
      = Real.log (1 + (1:ℝ)/(516688:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(516688:ℝ))^(k+1) / (k+1) := hL
    _ = (800898693001:ℝ)/(413815144338518016:ℝ) := hV
    _ ≤ (1935402086:ℝ)/1000000000000000 := hle

example : Real.log ((519487:ℝ)/(519486:ℝ)) ≤ (1924977840:ℝ)/1000000000000000 := by
  have hq : (519487:ℝ)/(519486:ℝ) = 1 + (1:ℝ)/(519486:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(519486:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(519486:ℝ))^(k+1) / (k+1)) = (101199541670:ℝ)/(52571795703736221:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (101199541670:ℝ)/(52571795703736221:ℝ) ≤ (1924977840:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((519487:ℝ)/(519486:ℝ))
      = Real.log (1 + (1:ℝ)/(519486:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(519486:ℝ))^(k+1) / (k+1) := hL
    _ = (101199541670:ℝ)/(52571795703736221:ℝ) := hV
    _ ≤ (1924977840:ℝ)/1000000000000000 := hle

example : Real.log ((522157:ℝ)/(522156:ℝ)) ≤ (1915134640:ℝ)/1000000000000000 := by
  have hq : (522157:ℝ)/(522156:ℝ) = 1 + (1:ℝ)/(522156:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(522156:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(522156:ℝ))^(k+1) / (k+1)) = (817939881775:ℝ)/(427092625877917248:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (817939881775:ℝ)/(427092625877917248:ℝ) ≤ (1915134640:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((522157:ℝ)/(522156:ℝ))
      = Real.log (1 + (1:ℝ)/(522156:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(522156:ℝ))^(k+1) / (k+1) := hL
    _ = (817939881775:ℝ)/(427092625877917248:ℝ) := hV
    _ ≤ (1915134640:ℝ)/1000000000000000 := hle

example : Real.log ((524959:ℝ)/(524958:ℝ)) ≤ (1904912485:ℝ)/1000000000000000 := by
  have hq : (524959:ℝ)/(524958:ℝ) = 1 + (1:ℝ)/(524958:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(524958:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(524958:ℝ))^(k+1) / (k+1)) = (103342739732:ℝ)/(54250649635584717:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (103342739732:ℝ)/(54250649635584717:ℝ) ≤ (1904912485:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((524959:ℝ)/(524958:ℝ))
      = Real.log (1 + (1:ℝ)/(524958:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(524958:ℝ))^(k+1) / (k+1) := hL
    _ = (103342739732:ℝ)/(54250649635584717:ℝ) := hV
    _ ≤ (1904912485:ℝ)/1000000000000000 := hle

example : Real.log ((527599:ℝ)/(527598:ℝ)) ≤ (1895380674:ℝ)/1000000000000000 := by
  have hq : (527599:ℝ)/(527598:ℝ) = 1 + (1:ℝ)/(527598:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(527598:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(527598:ℝ))^(k+1) / (k+1)) = (104384769677:ℝ)/(55073247904414197:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (104384769677:ℝ)/(55073247904414197:ℝ) ≤ (1895380674:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((527599:ℝ)/(527598:ℝ))
      = Real.log (1 + (1:ℝ)/(527598:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(527598:ℝ))^(k+1) / (k+1) := hL
    _ = (104384769677:ℝ)/(55073247904414197:ℝ) := hV
    _ ≤ (1895380674:ℝ)/1000000000000000 := hle

example : Real.log ((530447:ℝ)/(530446:ℝ)) ≤ (1885204259:ℝ)/1000000000000000 := by
  have hq : (530447:ℝ)/(530446:ℝ) = 1 + (1:ℝ)/(530446:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(530446:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(530446:ℝ))^(k+1) / (k+1)) = (105514760135:ℝ)/(55969935211933701:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (105514760135:ℝ)/(55969935211933701:ℝ) ≤ (1885204259:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((530447:ℝ)/(530446:ℝ))
      = Real.log (1 + (1:ℝ)/(530446:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(530446:ℝ))^(k+1) / (k+1) := hL
    _ = (105514760135:ℝ)/(55969935211933701:ℝ) := hV
    _ ≤ (1885204259:ℝ)/1000000000000000 := hle

example : Real.log ((533317:ℝ)/(533316:ℝ)) ≤ (1875059183:ℝ)/1000000000000000 := by
  have hq : (533317:ℝ)/(533316:ℝ) = 1 + (1:ℝ)/(533316:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(533316:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(533316:ℝ))^(k+1) / (k+1)) = (853277067595:ℝ)/(455066739219895488:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (853277067595:ℝ)/(455066739219895488:ℝ) ≤ (1875059183:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((533317:ℝ)/(533316:ℝ))
      = Real.log (1 + (1:ℝ)/(533316:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(533316:ℝ))^(k+1) / (k+1) := hL
    _ = (853277067595:ℝ)/(455066739219895488:ℝ) := hV
    _ ≤ (1875059183:ℝ)/1000000000000000 := hle

example : Real.log ((536279:ℝ)/(536278:ℝ)) ≤ (1864702763:ℝ)/1000000000000000 := by
  have hq : (536279:ℝ)/(536278:ℝ) = 1 + (1:ℝ)/(536278:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(536278:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(536278:ℝ))^(k+1) / (k+1)) = (215695368859:ℝ)/(115672788868617714:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (215695368859:ℝ)/(115672788868617714:ℝ) ≤ (1864702763:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((536279:ℝ)/(536278:ℝ))
      = Real.log (1 + (1:ℝ)/(536278:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(536278:ℝ))^(k+1) / (k+1) := hL
    _ = (215695368859:ℝ)/(115672788868617714:ℝ) := hV
    _ ≤ (1864702763:ℝ)/1000000000000000 := hle

example : Real.log ((539153:ℝ)/(539152:ℝ)) ≤ (1854762801:ℝ)/1000000000000000 := by
  have hq : (539153:ℝ)/(539152:ℝ) = 1 + (1:ℝ)/(539152:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(539152:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(539152:ℝ))^(k+1) / (k+1)) = (872053828585:ℝ)/(470170001816039424:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (872053828585:ℝ)/(470170001816039424:ℝ) ≤ (1854762801:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((539153:ℝ)/(539152:ℝ))
      = Real.log (1 + (1:ℝ)/(539152:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(539152:ℝ))^(k+1) / (k+1) := hL
    _ = (872053828585:ℝ)/(470170001816039424:ℝ) := hV
    _ ≤ (1854762801:ℝ)/1000000000000000 := hle

example : Real.log ((542149:ℝ)/(542148:ℝ)) ≤ (1844513082:ℝ)/1000000000000000 := by
  have hq : (542149:ℝ)/(542148:ℝ) = 1 + (1:ℝ)/(542148:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(542148:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(542148:ℝ))^(k+1) / (k+1)) = (881772548491:ℝ)/(478051664505437376:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (881772548491:ℝ)/(478051664505437376:ℝ) ≤ (1844513082:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((542149:ℝ)/(542148:ℝ))
      = Real.log (1 + (1:ℝ)/(542148:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(542148:ℝ))^(k+1) / (k+1) := hL
    _ = (881772548491:ℝ)/(478051664505437376:ℝ) := hV
    _ ≤ (1844513082:ℝ)/1000000000000000 := hle

example : Real.log ((545029:ℝ)/(545028:ℝ)) ≤ (1834766440:ℝ)/1000000000000000 := by
  have hq : (545029:ℝ)/(545028:ℝ) = 1 + (1:ℝ)/(545028:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(545028:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(545028:ℝ))^(k+1) / (k+1)) = (891165744811:ℝ)/(485710729145585856:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (891165744811:ℝ)/(485710729145585856:ℝ) ≤ (1834766440:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((545029:ℝ)/(545028:ℝ))
      = Real.log (1 + (1:ℝ)/(545028:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(545028:ℝ))^(k+1) / (k+1) := hL
    _ = (891165744811:ℝ)/(485710729145585856:ℝ) := hV
    _ ≤ (1834766440:ℝ)/1000000000000000 := hle

example : Real.log ((548039:ℝ)/(548038:ℝ)) ≤ (1824689325:ℝ)/1000000000000000 := by
  have hq : (548039:ℝ)/(548038:ℝ) = 1 + (1:ℝ)/(548038:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(548038:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(548038:ℝ))^(k+1) / (k+1)) = (225259031569:ℝ)/(123450621772493154:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (225259031569:ℝ)/(123450621772493154:ℝ) ≤ (1824689325:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((548039:ℝ)/(548038:ℝ))
      = Real.log (1 + (1:ℝ)/(548038:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(548038:ℝ))^(k+1) / (k+1) := hL
    _ = (225259031569:ℝ)/(123450621772493154:ℝ) := hV
    _ ≤ (1824689325:ℝ)/1000000000000000 := hle

example : Real.log ((550789:ℝ)/(550788:ℝ)) ≤ (1815578940:ℝ)/1000000000000000 := by
  have hq : (550789:ℝ)/(550788:ℝ) = 1 + (1:ℝ)/(550788:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(550788:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(550788:ℝ))^(k+1) / (k+1)) = (910101436651:ℝ)/(501273405140711616:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (910101436651:ℝ)/(501273405140711616:ℝ) ≤ (1815578940:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((550789:ℝ)/(550788:ℝ))
      = Real.log (1 + (1:ℝ)/(550788:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(550788:ℝ))^(k+1) / (k+1) := hL
    _ = (910101436651:ℝ)/(501273405140711616:ℝ) := hV
    _ ≤ (1815578940:ℝ)/1000000000000000 := hle

example : Real.log ((553627:ℝ)/(553626:ℝ)) ≤ (1806271919:ℝ)/1000000000000000 := by
  have hq : (553627:ℝ)/(553626:ℝ) = 1 + (1:ℝ)/(553626:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(553626:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(553626:ℝ))^(k+1) / (k+1)) = (459752206595:ℝ)/(254531005004397564:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (459752206595:ℝ)/(254531005004397564:ℝ) ≤ (1806271919:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((553627:ℝ)/(553626:ℝ))
      = Real.log (1 + (1:ℝ)/(553626:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(553626:ℝ))^(k+1) / (k+1) := hL
    _ = (459752206595:ℝ)/(254531005004397564:ℝ) := hV
    _ ≤ (1806271919:ℝ)/1000000000000000 := hle

example : Real.log ((556559:ℝ)/(556558:ℝ)) ≤ (1796756317:ℝ)/1000000000000000 := by
  have hq : (556559:ℝ)/(556558:ℝ) = 1 + (1:ℝ)/(556558:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(556558:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(556558:ℝ))^(k+1) / (k+1)) = (116158698407:ℝ)/(64649110947334917:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (116158698407:ℝ)/(64649110947334917:ℝ) ≤ (1796756317:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((556559:ℝ)/(556558:ℝ))
      = Real.log (1 + (1:ℝ)/(556558:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(556558:ℝ))^(k+1) / (k+1) := hL
    _ = (116158698407:ℝ)/(64649110947334917:ℝ) := hV
    _ ≤ (1796756317:ℝ)/1000000000000000 := hle

example : Real.log ((559459:ℝ)/(559458:ℝ)) ≤ (1787442680:ℝ)/1000000000000000 := by
  have hq : (559459:ℝ)/(559458:ℝ) = 1 + (1:ℝ)/(559458:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(559458:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(559458:ℝ))^(k+1) / (k+1)) = (469489461053:ℝ)/(262659869646449868:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (469489461053:ℝ)/(262659869646449868:ℝ) ≤ (1787442680:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((559459:ℝ)/(559458:ℝ))
      = Real.log (1 + (1:ℝ)/(559458:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(559458:ℝ))^(k+1) / (k+1) := hL
    _ = (469489461053:ℝ)/(262659869646449868:ℝ) := hV
    _ ≤ (1787442680:ℝ)/1000000000000000 := hle

example : Real.log ((562313:ℝ)/(562312:ℝ)) ≤ (1778370569:ℝ)/1000000000000000 := by
  have hq : (562313:ℝ)/(562312:ℝ) = 1 + (1:ℝ)/(562312:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(562312:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(562312:ℝ))^(k+1) / (k+1)) = (948583512565:ℝ)/(533400366409065984:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (948583512565:ℝ)/(533400366409065984:ℝ) ≤ (1778370569:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((562313:ℝ)/(562312:ℝ))
      = Real.log (1 + (1:ℝ)/(562312:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(562312:ℝ))^(k+1) / (k+1) := hL
    _ = (948583512565:ℝ)/(533400366409065984:ℝ) := hV
    _ ≤ (1778370569:ℝ)/1000000000000000 := hle

example : Real.log ((565069:ℝ)/(565068:ℝ)) ≤ (1769696950:ℝ)/1000000000000000 := by
  have hq : (565069:ℝ)/(565068:ℝ) = 1 + (1:ℝ)/(565068:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(565068:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(565068:ℝ))^(k+1) / (k+1)) = (957904686271:ℝ)/(541281764213983296:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (957904686271:ℝ)/(541281764213983296:ℝ) ≤ (1769696950:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((565069:ℝ)/(565068:ℝ))
      = Real.log (1 + (1:ℝ)/(565068:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(565068:ℝ))^(k+1) / (k+1) := hL
    _ = (957904686271:ℝ)/(541281764213983296:ℝ) := hV
    _ ≤ (1769696950:ℝ)/1000000000000000 := hle

example : Real.log ((567943:ℝ)/(567942:ℝ)) ≤ (1760741626:ℝ)/1000000000000000 := by
  have hq : (567943:ℝ)/(567942:ℝ) = 1 + (1:ℝ)/(567942:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(567942:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(567942:ℝ))^(k+1) / (k+1)) = (241918373545:ℝ)/(137395725867045666:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (241918373545:ℝ)/(137395725867045666:ℝ) ≤ (1760741626:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((567943:ℝ)/(567942:ℝ))
      = Real.log (1 + (1:ℝ)/(567942:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(567942:ℝ))^(k+1) / (k+1) := hL
    _ = (241918373545:ℝ)/(137395725867045666:ℝ) := hV
    _ ≤ (1760741626:ℝ)/1000000000000000 := hle

example : Real.log ((570659:ℝ)/(570658:ℝ)) ≤ (1752361528:ℝ)/1000000000000000 := by
  have hq : (570659:ℝ)/(570658:ℝ) = 1 + (1:ℝ)/(570658:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(570658:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(570658:ℝ))^(k+1) / (k+1)) = (488475401453:ℝ)/(278752639879995468:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (488475401453:ℝ)/(278752639879995468:ℝ) ≤ (1752361528:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((570659:ℝ)/(570658:ℝ))
      = Real.log (1 + (1:ℝ)/(570658:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(570658:ℝ))^(k+1) / (k+1) := hL
    _ = (488475401453:ℝ)/(278752639879995468:ℝ) := hV
    _ ≤ (1752361528:ℝ)/1000000000000000 := hle

example : Real.log ((573493:ℝ)/(573492:ℝ)) ≤ (1743701968:ℝ)/1000000000000000 := by
  have hq : (573493:ℝ)/(573492:ℝ) = 1 + (1:ℝ)/(573492:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(573492:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(573492:ℝ))^(k+1) / (k+1)) = (986678361955:ℝ)/(565852640493334464:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (986678361955:ℝ)/(565852640493334464:ℝ) ≤ (1743701968:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((573493:ℝ)/(573492:ℝ))
      = Real.log (1 + (1:ℝ)/(573492:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(573492:ℝ))^(k+1) / (k+1) := hL
    _ = (986678361955:ℝ)/(565852640493334464:ℝ) := hV
    _ ≤ (1743701968:ℝ)/1000000000000000 := hle

example : Real.log ((576299:ℝ)/(576298:ℝ)) ≤ (1735211875:ℝ)/1000000000000000 := by
  have hq : (576299:ℝ)/(576298:ℝ) = 1 + (1:ℝ)/(576298:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(576298:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(576298:ℝ))^(k+1) / (k+1)) = (498178644983:ℝ)/(287099605835663388:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (498178644983:ℝ)/(287099605835663388:ℝ) ≤ (1735211875:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((576299:ℝ)/(576298:ℝ))
      = Real.log (1 + (1:ℝ)/(576298:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(576298:ℝ))^(k+1) / (k+1) := hL
    _ = (498178644983:ℝ)/(287099605835663388:ℝ) := hV
    _ ≤ (1735211875:ℝ)/1000000000000000 := hle

example : Real.log ((579017:ℝ)/(579016:ℝ)) ≤ (1727066501:ℝ)/1000000000000000 := by
  have hq : (579017:ℝ)/(579016:ℝ) = 1 + (1:ℝ)/(579016:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(579016:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(579016:ℝ))^(k+1) / (k+1)) = (1005777716245:ℝ)/(582361893038028288:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1005777716245:ℝ)/(582361893038028288:ℝ) ≤ (1727066501:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((579017:ℝ)/(579016:ℝ))
      = Real.log (1 + (1:ℝ)/(579016:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(579016:ℝ))^(k+1) / (k+1) := hL
    _ = (1005777716245:ℝ)/(582361893038028288:ℝ) := hV
    _ ≤ (1727066501:ℝ)/1000000000000000 := hle

example : Real.log ((581767:ℝ)/(581766:ℝ)) ≤ (1718902688:ℝ)/1000000000000000 := by
  have hq : (581767:ℝ)/(581766:ℝ) = 1 + (1:ℝ)/(581766:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(581766:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(581766:ℝ))^(k+1) / (k+1)) = (253838540905:ℝ)/(147674759507372322:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (253838540905:ℝ)/(147674759507372322:ℝ) ≤ (1718902688:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((581767:ℝ)/(581766:ℝ))
      = Real.log (1 + (1:ℝ)/(581766:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(581766:ℝ))^(k+1) / (k+1) := hL
    _ = (253838540905:ℝ)/(147674759507372322:ℝ) := hV
    _ ≤ (1718902688:ℝ)/1000000000000000 := hle

example : Real.log ((584723:ℝ)/(584722:ℝ)) ≤ (1710212966:ℝ)/1000000000000000 := by
  have hq : (584723:ℝ)/(584722:ℝ) = 1 + (1:ℝ)/(584722:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(584722:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(584722:ℝ))^(k+1) / (k+1)) = (512849287385:ℝ)/(299874517442902572:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (512849287385:ℝ)/(299874517442902572:ℝ) ≤ (1710212966:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((584723:ℝ)/(584722:ℝ))
      = Real.log (1 + (1:ℝ)/(584722:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(584722:ℝ))^(k+1) / (k+1) := hL
    _ = (512849287385:ℝ)/(299874517442902572:ℝ) := hV
    _ ≤ (1710212966:ℝ)/1000000000000000 := hle

example : Real.log ((587437:ℝ)/(587436:ℝ)) ≤ (1702311656:ℝ)/1000000000000000 := by
  have hq : (587437:ℝ)/(587436:ℝ) = 1 + (1:ℝ)/(587436:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(587436:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(587436:ℝ))^(k+1) / (k+1)) = (1035242281135:ℝ)/(608139102281813568:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1035242281135:ℝ)/(608139102281813568:ℝ) ≤ (1702311656:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((587437:ℝ)/(587436:ℝ))
      = Real.log (1 + (1:ℝ)/(587436:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(587436:ℝ))^(k+1) / (k+1) := hL
    _ = (1035242281135:ℝ)/(608139102281813568:ℝ) := hV
    _ ≤ (1702311656:ℝ)/1000000000000000 := hle

example : Real.log ((590279:ℝ)/(590278:ℝ)) ≤ (1694115576:ℝ)/1000000000000000 := by
  have hq : (590279:ℝ)/(590278:ℝ) = 1 + (1:ℝ)/(590278:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(590278:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(590278:ℝ))^(k+1) / (k+1)) = (261320866609:ℝ)/(154252089160623714:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (261320866609:ℝ)/(154252089160623714:ℝ) ≤ (1694115576:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((590279:ℝ)/(590278:ℝ))
      = Real.log (1 + (1:ℝ)/(590278:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(590278:ℝ))^(k+1) / (k+1) := hL
    _ = (261320866609:ℝ)/(154252089160623714:ℝ) := hV
    _ ≤ (1694115576:ℝ)/1000000000000000 := hle

example : Real.log ((593179:ℝ)/(593178:ℝ)) ≤ (1685833187:ℝ)/1000000000000000 := by
  have hq : (593179:ℝ)/(593178:ℝ) = 1 + (1:ℝ)/(593178:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(593178:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(593178:ℝ))^(k+1) / (k+1)) = (527789764643:ℝ)/(313073540906213628:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (527789764643:ℝ)/(313073540906213628:ℝ) ≤ (1685833187:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((593179:ℝ)/(593178:ℝ))
      = Real.log (1 + (1:ℝ)/(593178:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(593178:ℝ))^(k+1) / (k+1) := hL
    _ = (527789764643:ℝ)/(313073540906213628:ℝ) := hV
    _ ≤ (1685833187:ℝ)/1000000000000000 := hle

example : Real.log ((595963:ℝ)/(595962:ℝ)) ≤ (1677957927:ℝ)/1000000000000000 := by
  have hq : (595963:ℝ)/(595962:ℝ) = 1 + (1:ℝ)/(595962:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(595962:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(595962:ℝ))^(k+1) / (k+1)) = (532755611195:ℝ)/(317502365936725692:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (532755611195:ℝ)/(317502365936725692:ℝ) ≤ (1677957927:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((595963:ℝ)/(595962:ℝ))
      = Real.log (1 + (1:ℝ)/(595962:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(595962:ℝ))^(k+1) / (k+1) := hL
    _ = (532755611195:ℝ)/(317502365936725692:ℝ) := hV
    _ ≤ (1677957927:ℝ)/1000000000000000 := hle

example : Real.log ((598729:ℝ)/(598728:ℝ)) ≤ (1670206113:ℝ)/1000000000000000 := by
  have hq : (598729:ℝ)/(598728:ℝ) = 1 + (1:ℝ)/(598728:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(598728:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(598728:ℝ))^(k+1) / (k+1)) = (1075424755861:ℝ)/(643887450939373056:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1075424755861:ℝ)/(643887450939373056:ℝ) ≤ (1670206113:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((598729:ℝ)/(598728:ℝ))
      = Real.log (1 + (1:ℝ)/(598728:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(598728:ℝ))^(k+1) / (k+1) := hL
    _ = (1075424755861:ℝ)/(643887450939373056:ℝ) := hV
    _ ≤ (1670206113:ℝ)/1000000000000000 := hle

example : Real.log ((601697:ℝ)/(601696:ℝ)) ≤ (1661967455:ℝ)/1000000000000000 := by
  have hq : (601697:ℝ)/(601696:ℝ) = 1 + (1:ℝ)/(601696:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(601696:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(601696:ℝ))^(k+1) / (k+1)) = (1086113326705:ℝ)/(653510587281604608:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1086113326705:ℝ)/(653510587281604608:ℝ) ≤ (1661967455:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((601697:ℝ)/(601696:ℝ))
      = Real.log (1 + (1:ℝ)/(601696:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(601696:ℝ))^(k+1) / (k+1) := hL
    _ = (1086113326705:ℝ)/(653510587281604608:ℝ) := hV
    _ ≤ (1661967455:ℝ)/1000000000000000 := hle

example : Real.log ((604579:ℝ)/(604578:ℝ)) ≤ (1654044927:ℝ)/1000000000000000 := by
  have hq : (604579:ℝ)/(604578:ℝ) = 1 + (1:ℝ)/(604578:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(604578:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(604578:ℝ))^(k+1) / (k+1)) = (548271383693:ℝ)/(331473090745962828:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (548271383693:ℝ)/(331473090745962828:ℝ) ≤ (1654044927:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((604579:ℝ)/(604578:ℝ))
      = Real.log (1 + (1:ℝ)/(604578:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(604578:ℝ))^(k+1) / (k+1) := hL
    _ = (548271383693:ℝ)/(331473090745962828:ℝ) := hV
    _ ≤ (1654044927:ℝ)/1000000000000000 := hle

example : Real.log ((607253:ℝ)/(607252:ℝ)) ≤ (1646761439:ℝ)/1000000000000000 := by
  have hq : (607253:ℝ)/(607252:ℝ) = 1 + (1:ℝ)/(607252:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(607252:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(607252:ℝ))^(k+1) / (k+1)) = (1106264063635:ℝ)/(671781618302361024:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1106264063635:ℝ)/(671781618302361024:ℝ) ≤ (1646761439:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((607253:ℝ)/(607252:ℝ))
      = Real.log (1 + (1:ℝ)/(607252:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(607252:ℝ))^(k+1) / (k+1) := hL
    _ = (1106264063635:ℝ)/(671781618302361024:ℝ) := hV
    _ ≤ (1646761439:ℝ)/1000000000000000 := hle

example : Real.log ((610063:ℝ)/(610062:ℝ)) ≤ (1639176315:ℝ)/1000000000000000 := by
  have hq : (610063:ℝ)/(610062:ℝ) = 1 + (1:ℝ)/(610062:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(610062:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(610062:ℝ))^(k+1) / (k+1)) = (139565752055:ℝ)/(85143831613034373:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (139565752055:ℝ)/(85143831613034373:ℝ) ≤ (1639176315:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((610063:ℝ)/(610062:ℝ))
      = Real.log (1 + (1:ℝ)/(610062:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(610062:ℝ))^(k+1) / (k+1) := hL
    _ = (139565752055:ℝ)/(85143831613034373:ℝ) := hV
    _ ≤ (1639176315:ℝ)/1000000000000000 := hle

example : Real.log ((612923:ℝ)/(612922:ℝ)) ≤ (1631527642:ℝ)/1000000000000000 := by
  have hq : (612923:ℝ)/(612922:ℝ) = 1 + (1:ℝ)/(612922:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(612922:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(612922:ℝ))^(k+1) / (k+1)) = (563509607435:ℝ)/(345387717363002172:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (563509607435:ℝ)/(345387717363002172:ℝ) ≤ (1631527642:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((612923:ℝ)/(612922:ℝ))
      = Real.log (1 + (1:ℝ)/(612922:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(612922:ℝ))^(k+1) / (k+1) := hL
    _ = (563509607435:ℝ)/(345387717363002172:ℝ) := hV
    _ ≤ (1631527642:ℝ)/1000000000000000 := hle

example : Real.log ((615617:ℝ)/(615616:ℝ)) ≤ (1624387912:ℝ)/1000000000000000 := by
  have hq : (615617:ℝ)/(615616:ℝ) = 1 + (1:ℝ)/(615616:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(615616:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(615616:ℝ))^(k+1) / (k+1)) = (1136948254945:ℝ)/(699924105390194688:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1136948254945:ℝ)/(699924105390194688:ℝ) ≤ (1624387912:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((615617:ℝ)/(615616:ℝ))
      = Real.log (1 + (1:ℝ)/(615616:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(615616:ℝ))^(k+1) / (k+1) := hL
    _ = (1136948254945:ℝ)/(699924105390194688:ℝ) := hV
    _ ≤ (1624387912:ℝ)/1000000000000000 := hle

example : Real.log ((618323:ℝ)/(618322:ℝ)) ≤ (1617279010:ℝ)/1000000000000000 := by
  have hq : (618323:ℝ)/(618322:ℝ) = 1 + (1:ℝ)/(618322:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(618322:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(618322:ℝ))^(k+1) / (k+1)) = (573482679785:ℝ)/(354597244271283372:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (573482679785:ℝ)/(354597244271283372:ℝ) ≤ (1617279010:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((618323:ℝ)/(618322:ℝ))
      = Real.log (1 + (1:ℝ)/(618322:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(618322:ℝ))^(k+1) / (k+1) := hL
    _ = (573482679785:ℝ)/(354597244271283372:ℝ) := hV
    _ ≤ (1617279010:ℝ)/1000000000000000 := hle

example : Real.log ((621239:ℝ)/(621238:ℝ)) ≤ (1609687746:ℝ)/1000000000000000 := by
  have hq : (621239:ℝ)/(621238:ℝ) = 1 + (1:ℝ)/(621238:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(621238:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(621238:ℝ))^(k+1) / (k+1)) = (289452256519:ℝ)/(179818885661439954:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (289452256519:ℝ)/(179818885661439954:ℝ) ≤ (1609687746:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((621239:ℝ)/(621238:ℝ))
      = Real.log (1 + (1:ℝ)/(621238:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(621238:ℝ))^(k+1) / (k+1) := hL
    _ = (289452256519:ℝ)/(179818885661439954:ℝ) := hV
    _ ≤ (1609687746:ℝ)/1000000000000000 := hle

example : Real.log ((624199:ℝ)/(624198:ℝ)) ≤ (1602054476:ℝ)/1000000000000000 := by
  have hq : (624199:ℝ)/(624198:ℝ) = 1 + (1:ℝ)/(624198:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(624198:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(624198:ℝ))^(k+1) / (k+1)) = (292217123329:ℝ)/(182401490056237794:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (292217123329:ℝ)/(182401490056237794:ℝ) ≤ (1602054476:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((624199:ℝ)/(624198:ℝ))
      = Real.log (1 + (1:ℝ)/(624198:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(624198:ℝ))^(k+1) / (k+1) := hL
    _ = (292217123329:ℝ)/(182401490056237794:ℝ) := hV
    _ ≤ (1602054476:ℝ)/1000000000000000 := hle

example : Real.log ((627119:ℝ)/(627118:ℝ)) ≤ (1594594962:ℝ)/1000000000000000 := by
  have hq : (627119:ℝ)/(627118:ℝ) = 1 + (1:ℝ)/(627118:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(627118:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(627118:ℝ))^(k+1) / (k+1)) = (147478752137:ℝ)/(92486653822007637:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (147478752137:ℝ)/(92486653822007637:ℝ) ≤ (1594594962:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((627119:ℝ)/(627118:ℝ))
      = Real.log (1 + (1:ℝ)/(627118:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(627118:ℝ))^(k+1) / (k+1) := hL
    _ = (147478752137:ℝ)/(92486653822007637:ℝ) := hV
    _ ≤ (1594594962:ℝ)/1000000000000000 := hle

example : Real.log ((630193:ℝ)/(630192:ℝ)) ≤ (1586816728:ℝ)/1000000000000000 := by
  have hq : (630193:ℝ)/(630192:ℝ) = 1 + (1:ℝ)/(630192:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(630192:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(630192:ℝ))^(k+1) / (k+1)) = (1191424925305:ℝ)/(750827052240113664:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1191424925305:ℝ)/(750827052240113664:ℝ) ≤ (1586816728:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((630193:ℝ)/(630192:ℝ))
      = Real.log (1 + (1:ℝ)/(630192:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(630192:ℝ))^(k+1) / (k+1) := hL
    _ = (1191424925305:ℝ)/(750827052240113664:ℝ) := hV
    _ ≤ (1586816728:ℝ)/1000000000000000 := hle

example : Real.log ((632987:ℝ)/(632986:ℝ)) ≤ (1579812525:ℝ)/1000000000000000 := by
  have hq : (632987:ℝ)/(632986:ℝ) = 1 + (1:ℝ)/(632986:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(632986:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(632986:ℝ))^(k+1) / (k+1)) = (601006439555:ℝ)/(380428962651301884:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (601006439555:ℝ)/(380428962651301884:ℝ) ≤ (1579812525:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((632987:ℝ)/(632986:ℝ))
      = Real.log (1 + (1:ℝ)/(632986:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(632986:ℝ))^(k+1) / (k+1) := hL
    _ = (601006439555:ℝ)/(380428962651301884:ℝ) := hV
    _ ≤ (1579812525:ℝ)/1000000000000000 := hle

example : Real.log ((635777:ℝ)/(635776:ℝ)) ≤ (1572879779:ℝ)/1000000000000000 := by
  have hq : (635777:ℝ)/(635776:ℝ) = 1 + (1:ℝ)/(635776:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(635776:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(635776:ℝ))^(k+1) / (k+1)) = (1212632412865:ℝ)/(770963191237705728:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1212632412865:ℝ)/(770963191237705728:ℝ) ≤ (1572879779:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((635777:ℝ)/(635776:ℝ))
      = Real.log (1 + (1:ℝ)/(635776:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(635776:ℝ))^(k+1) / (k+1) := hL
    _ = (1212632412865:ℝ)/(770963191237705728:ℝ) := hV
    _ ≤ (1572879779:ℝ)/1000000000000000 := hle

example : Real.log ((638669:ℝ)/(638668:ℝ)) ≤ (1565757511:ℝ)/1000000000000000 := by
  have hq : (638669:ℝ)/(638668:ℝ) = 1 + (1:ℝ)/(638668:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(638668:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(638668:ℝ))^(k+1) / (k+1)) = (1223689484671:ℝ)/(781531927640440896:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1223689484671:ℝ)/(781531927640440896:ℝ) ≤ (1565757511:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((638669:ℝ)/(638668:ℝ))
      = Real.log (1 + (1:ℝ)/(638668:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(638668:ℝ))^(k+1) / (k+1) := hL
    _ = (1223689484671:ℝ)/(781531927640440896:ℝ) := hV
    _ ≤ (1565757511:ℝ)/1000000000000000 := hle

example : Real.log ((641713:ℝ)/(641712:ℝ)) ≤ (1558330251:ℝ)/1000000000000000 := by
  have hq : (641713:ℝ)/(641712:ℝ) = 1 + (1:ℝ)/(641712:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(641712:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(641712:ℝ))^(k+1) / (k+1)) = (1235381910265:ℝ)/(792760014090768384:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1235381910265:ℝ)/(792760014090768384:ℝ) ≤ (1558330251:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((641713:ℝ)/(641712:ℝ))
      = Real.log (1 + (1:ℝ)/(641712:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(641712:ℝ))^(k+1) / (k+1) := hL
    _ = (1235381910265:ℝ)/(792760014090768384:ℝ) := hV
    _ ≤ (1558330251:ℝ)/1000000000000000 := hle

example : Real.log ((644593:ℝ)/(644592:ℝ)) ≤ (1551367726:ℝ)/1000000000000000 := by
  have hq : (644593:ℝ)/(644592:ℝ) = 1 + (1:ℝ)/(644592:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(644592:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(644592:ℝ))^(k+1) / (k+1)) = (1246495572505:ℝ)/(803481697319768064:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1246495572505:ℝ)/(803481697319768064:ℝ) ≤ (1551367726:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((644593:ℝ)/(644592:ℝ))
      = Real.log (1 + (1:ℝ)/(644592:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(644592:ℝ))^(k+1) / (k+1) := hL
    _ = (1246495572505:ℝ)/(803481697319768064:ℝ) := hV
    _ ≤ (1551367726:ℝ)/1000000000000000 := hle

example : Real.log ((647303:ℝ)/(647302:ℝ)) ≤ (1544872762:ℝ)/1000000000000000 := by
  have hq : (647303:ℝ)/(647302:ℝ) = 1 + (1:ℝ)/(647302:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(647302:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(647302:ℝ))^(k+1) / (k+1)) = (314249666665:ℝ)/(203414594856380706:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (314249666665:ℝ)/(203414594856380706:ℝ) ≤ (1544872762:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((647303:ℝ)/(647302:ℝ))
      = Real.log (1 + (1:ℝ)/(647302:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(647302:ℝ))^(k+1) / (k+1) := hL
    _ = (314249666665:ℝ)/(203414594856380706:ℝ) := hV
    _ ≤ (1544872762:ℝ)/1000000000000000 := hle

example : Real.log ((650189:ℝ)/(650188:ℝ)) ≤ (1538015515:ℝ)/1000000000000000 := by
  have hq : (650189:ℝ)/(650188:ℝ) = 1 + (1:ℝ)/(650188:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(650188:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(650188:ℝ))^(k+1) / (k+1)) = (1268232330751:ℝ)/(824590076782334016:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1268232330751:ℝ)/(824590076782334016:ℝ) ≤ (1538015515:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((650189:ℝ)/(650188:ℝ))
      = Real.log (1 + (1:ℝ)/(650188:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(650188:ℝ))^(k+1) / (k+1) := hL
    _ = (1268232330751:ℝ)/(824590076782334016:ℝ) := hV
    _ ≤ (1538015515:ℝ)/1000000000000000 := hle

example : Real.log ((653153:ℝ)/(653152:ℝ)) ≤ (1531036015:ℝ)/1000000000000000 := by
  have hq : (653153:ℝ)/(653152:ℝ) = 1 + (1:ℝ)/(653152:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(653152:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(653152:ℝ))^(k+1) / (k+1)) = (1279821625585:ℝ)/(835918694304743424:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1279821625585:ℝ)/(835918694304743424:ℝ) ≤ (1531036015:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((653153:ℝ)/(653152:ℝ))
      = Real.log (1 + (1:ℝ)/(653152:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(653152:ℝ))^(k+1) / (k+1) := hL
    _ = (1279821625585:ℝ)/(835918694304743424:ℝ) := hV
    _ ≤ (1531036015:ℝ)/1000000000000000 := hle

example : Real.log ((656119:ℝ)/(656118:ℝ)) ≤ (1524114929:ℝ)/1000000000000000 := by
  have hq : (656119:ℝ)/(656118:ℝ) = 1 + (1:ℝ)/(656118:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(656118:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(656118:ℝ))^(k+1) / (k+1)) = (322867876399:ℝ)/(211839586761056274:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (322867876399:ℝ)/(211839586761056274:ℝ) ≤ (1524114929:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((656119:ℝ)/(656118:ℝ))
      = Real.log (1 + (1:ℝ)/(656118:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(656118:ℝ))^(k+1) / (k+1) := hL
    _ = (322867876399:ℝ)/(211839586761056274:ℝ) := hV
    _ ≤ (1524114929:ℝ)/1000000000000000 := hle

example : Real.log ((658969:ℝ)/(658968:ℝ)) ≤ (1517523222:ℝ)/1000000000000000 := by
  have hq : (658969:ℝ)/(658968:ℝ) = 1 + (1:ℝ)/(658968:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(658968:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(658968:ℝ))^(k+1) / (k+1)) = (1302715486621:ℝ)/(858448470145245696:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1302715486621:ℝ)/(858448470145245696:ℝ) ≤ (1517523222:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((658969:ℝ)/(658968:ℝ))
      = Real.log (1 + (1:ℝ)/(658968:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(658968:ℝ))^(k+1) / (k+1) := hL
    _ = (1302715486621:ℝ)/(858448470145245696:ℝ) := hV
    _ ≤ (1517523222:ℝ)/1000000000000000 := hle

example : Real.log ((661823:ℝ)/(661822:ℝ)) ≤ (1510979154:ℝ)/1000000000000000 := by
  have hq : (661823:ℝ)/(661822:ℝ) = 1 + (1:ℝ)/(661822:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(661822:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(661822:ℝ))^(k+1) / (k+1)) = (164253010790:ℝ)/(108706338233544093:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (164253010790:ℝ)/(108706338233544093:ℝ) ≤ (1510979154:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((661823:ℝ)/(661822:ℝ))
      = Real.log (1 + (1:ℝ)/(661822:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(661822:ℝ))^(k+1) / (k+1) := hL
    _ = (164253010790:ℝ)/(108706338233544093:ℝ) := hV
    _ ≤ (1510979154:ℝ)/1000000000000000 := hle

example : Real.log ((664663:ℝ)/(664662:ℝ)) ≤ (1504522974:ℝ)/1000000000000000 := by
  have hq : (664663:ℝ)/(664662:ℝ) = 1 + (1:ℝ)/(664662:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(664662:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(664662:ℝ))^(k+1) / (k+1)) = (331331431435:ℝ)/(220223577546124146:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (331331431435:ℝ)/(220223577546124146:ℝ) ≤ (1504522974:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((664663:ℝ)/(664662:ℝ))
      = Real.log (1 + (1:ℝ)/(664662:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(664662:ℝ))^(k+1) / (k+1) := hL
    _ = (331331431435:ℝ)/(220223577546124146:ℝ) := hV
    _ ≤ (1504522974:ℝ)/1000000000000000 := hle

example : Real.log ((667519:ℝ)/(667518:ℝ)) ≤ (1498085822:ℝ)/1000000000000000 := by
  have hq : (667519:ℝ)/(667518:ℝ) = 1 + (1:ℝ)/(667518:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(667518:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(667518:ℝ))^(k+1) / (k+1)) = (167092479962:ℝ)/(111537321585493437:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (167092479962:ℝ)/(111537321585493437:ℝ) ≤ (1498085822:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((667519:ℝ)/(667518:ℝ))
      = Real.log (1 + (1:ℝ)/(667518:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(667518:ℝ))^(k+1) / (k+1) := hL
    _ = (167092479962:ℝ)/(111537321585493437:ℝ) := hV
    _ ≤ (1498085822:ℝ)/1000000000000000 := hle

example : Real.log ((670489:ℝ)/(670488:ℝ)) ≤ (1491449892:ℝ)/1000000000000000 := by
  have hq : (670489:ℝ)/(670488:ℝ) = 1 + (1:ℝ)/(670488:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(670488:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(670488:ℝ))^(k+1) / (k+1)) = (1348661468701:ℝ)/(904262005156962816:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1348661468701:ℝ)/(904262005156962816:ℝ) ≤ (1491449892:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((670489:ℝ)/(670488:ℝ))
      = Real.log (1 + (1:ℝ)/(670488:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(670488:ℝ))^(k+1) / (k+1) := hL
    _ = (1348661468701:ℝ)/(904262005156962816:ℝ) := hV
    _ ≤ (1491449892:ℝ)/1000000000000000 := hle

example : Real.log ((673273:ℝ)/(673272:ℝ)) ≤ (1485282706:ℝ)/1000000000000000 := by
  have hq : (673273:ℝ)/(673272:ℝ) = 1 + (1:ℝ)/(673272:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(673272:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(673272:ℝ))^(k+1) / (k+1)) = (1359884548045:ℝ)/(915572869373458944:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1359884548045:ℝ)/(915572869373458944:ℝ) ≤ (1485282706:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((673273:ℝ)/(673272:ℝ))
      = Real.log (1 + (1:ℝ)/(673272:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(673272:ℝ))^(k+1) / (k+1) := hL
    _ = (1359884548045:ℝ)/(915572869373458944:ℝ) := hV
    _ ≤ (1485282706:ℝ)/1000000000000000 := hle

example : Real.log ((676219:ℝ)/(676218:ℝ)) ≤ (1478811954:ℝ)/1000000000000000 := by
  have hq : (676219:ℝ)/(676218:ℝ) = 1 + (1:ℝ)/(676218:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(676218:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(676218:ℝ))^(k+1) / (k+1)) = (685905668123:ℝ)/(463822102039548348:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (685905668123:ℝ)/(463822102039548348:ℝ) ≤ (1478811954:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((676219:ℝ)/(676218:ℝ))
      = Real.log (1 + (1:ℝ)/(676218:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(676218:ℝ))^(k+1) / (k+1) := hL
    _ = (685905668123:ℝ)/(463822102039548348:ℝ) := hV
    _ ≤ (1478811954:ℝ)/1000000000000000 := hle

example : Real.log ((679223:ℝ)/(679222:ℝ)) ≤ (1472271606:ℝ)/1000000000000000 := by
  have hq : (679223:ℝ)/(679222:ℝ) = 1 + (1:ℝ)/(679222:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(679222:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(679222:ℝ))^(k+1) / (k+1)) = (346006639255:ℝ)/(235015494531336786:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (346006639255:ℝ)/(235015494531336786:ℝ) ≤ (1472271606:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((679223:ℝ)/(679222:ℝ))
      = Real.log (1 + (1:ℝ)/(679222:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(679222:ℝ))^(k+1) / (k+1) := hL
    _ = (346006639255:ℝ)/(235015494531336786:ℝ) := hV
    _ ≤ (1472271606:ℝ)/1000000000000000 := hle

example : Real.log ((681949:ℝ)/(681948:ℝ)) ≤ (1466386393:ℝ)/1000000000000000 := by
  have hq : (681949:ℝ)/(681948:ℝ) = 1 + (1:ℝ)/(681948:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(681948:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(681948:ℝ))^(k+1) / (k+1)) = (1395158201191:ℝ)/(951426042564730176:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1395158201191:ℝ)/(951426042564730176:ℝ) ≤ (1466386393:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((681949:ℝ)/(681948:ℝ))
      = Real.log (1 + (1:ℝ)/(681948:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(681948:ℝ))^(k+1) / (k+1) := hL
    _ = (1395158201191:ℝ)/(951426042564730176:ℝ) := hV
    _ ≤ (1466386393:ℝ)/1000000000000000 := hle

example : Real.log ((684793:ℝ)/(684792:ℝ)) ≤ (1460296369:ℝ)/1000000000000000 := by
  have hq : (684793:ℝ)/(684792:ℝ) = 1 + (1:ℝ)/(684792:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(684792:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(684792:ℝ))^(k+1) / (k+1)) = (1406819222605:ℝ)/(963379252495563264:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1406819222605:ℝ)/(963379252495563264:ℝ) ≤ (1460296369:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((684793:ℝ)/(684792:ℝ))
      = Real.log (1 + (1:ℝ)/(684792:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(684792:ℝ))^(k+1) / (k+1) := hL
    _ = (1406819222605:ℝ)/(963379252495563264:ℝ) := hV
    _ ≤ (1460296369:ℝ)/1000000000000000 := hle

example : Real.log ((687593:ℝ)/(687592:ℝ)) ≤ (1454349780:ℝ)/1000000000000000 := by
  have hq : (687593:ℝ)/(687592:ℝ) = 1 + (1:ℝ)/(687592:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(687592:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(687592:ℝ))^(k+1) / (k+1)) = (1418347244005:ℝ)/(975244927373336064:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1418347244005:ℝ)/(975244927373336064:ℝ) ≤ (1454349780:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((687593:ℝ)/(687592:ℝ))
      = Real.log (1 + (1:ℝ)/(687592:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(687592:ℝ))^(k+1) / (k+1) := hL
    _ = (1418347244005:ℝ)/(975244927373336064:ℝ) := hV
    _ ≤ (1454349780:ℝ)/1000000000000000 := hle

example : Real.log ((690553:ℝ)/(690552:ℝ)) ≤ (1448115822:ℝ)/1000000000000000 := by
  have hq : (690553:ℝ)/(690552:ℝ) = 1 + (1:ℝ)/(690552:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(690552:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(690552:ℝ))^(k+1) / (k+1)) = (1430585158285:ℝ)/(987894157516429824:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1430585158285:ℝ)/(987894157516429824:ℝ) ≤ (1448115822:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((690553:ℝ)/(690552:ℝ))
      = Real.log (1 + (1:ℝ)/(690552:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(690552:ℝ))^(k+1) / (k+1) := hL
    _ = (1430585158285:ℝ)/(987894157516429824:ℝ) := hV
    _ ≤ (1448115822:ℝ)/1000000000000000 := hle

example : Real.log ((693527:ℝ)/(693526:ℝ)) ≤ (1441905970:ℝ)/1000000000000000 := by
  have hq : (693527:ℝ)/(693526:ℝ) = 1 + (1:ℝ)/(693526:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(693526:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(693526:ℝ))^(k+1) / (k+1)) = (360733474435:ℝ)/(250178223957701682:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (360733474435:ℝ)/(250178223957701682:ℝ) ≤ (1441905970:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((693527:ℝ)/(693526:ℝ))
      = Real.log (1 + (1:ℝ)/(693526:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(693526:ℝ))^(k+1) / (k+1) := hL
    _ = (360733474435:ℝ)/(250178223957701682:ℝ) := hV
    _ ≤ (1441905970:ℝ)/1000000000000000 := hle

example : Real.log ((696403:ℝ)/(696402:ℝ)) ≤ (1435951194:ℝ)/1000000000000000 := by
  have hq : (696403:ℝ)/(696402:ℝ) = 1 + (1:ℝ)/(696402:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(696402:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(696402:ℝ))^(k+1) / (k+1)) = (727463096105:ℝ)/(506607118785175212:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (727463096105:ℝ)/(506607118785175212:ℝ) ≤ (1435951194:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((696403:ℝ)/(696402:ℝ))
      = Real.log (1 + (1:ℝ)/(696402:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(696402:ℝ))^(k+1) / (k+1) := hL
    _ = (727463096105:ℝ)/(506607118785175212:ℝ) := hV
    _ ≤ (1435951194:ℝ)/1000000000000000 := hle

example : Real.log ((699323:ℝ)/(699322:ℝ)) ≤ (1429955423:ℝ)/1000000000000000 := by
  have hq : (699323:ℝ)/(699322:ℝ) = 1 + (1:ℝ)/(699322:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(699322:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(699322:ℝ))^(k+1) / (k+1)) = (733576365035:ℝ)/(513006457537101372:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (733576365035:ℝ)/(513006457537101372:ℝ) ≤ (1429955423:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((699323:ℝ)/(699322:ℝ))
      = Real.log (1 + (1:ℝ)/(699322:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(699322:ℝ))^(k+1) / (k+1) := hL
    _ = (733576365035:ℝ)/(513006457537101372:ℝ) := hV
    _ ≤ (1429955423:ℝ)/1000000000000000 := hle

example : Real.log ((702337:ℝ)/(702336:ℝ)) ≤ (1423818926:ℝ)/1000000000000000 := by
  have hq : (702337:ℝ)/(702336:ℝ) = 1 + (1:ℝ)/(702336:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(702336:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(702336:ℝ))^(k+1) / (k+1)) = (1479826517185:ℝ)/(1039336176686727168:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1479826517185:ℝ)/(1039336176686727168:ℝ) ≤ (1423818926:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((702337:ℝ)/(702336:ℝ))
      = Real.log (1 + (1:ℝ)/(702336:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(702336:ℝ))^(k+1) / (k+1) := hL
    _ = (1479826517185:ℝ)/(1039336176686727168:ℝ) := hV
    _ ≤ (1423818926:ℝ)/1000000000000000 := hle

example : Real.log ((705013:ℝ)/(705012:ℝ)) ≤ (1418414569:ℝ)/1000000000000000 := by
  have hq : (705013:ℝ)/(705012:ℝ) = 1 + (1:ℝ)/(705012:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(705012:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(705012:ℝ))^(k+1) / (k+1)) = (1491124702915:ℝ)/(1051261554613685184:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1491124702915:ℝ)/(1051261554613685184:ℝ) ≤ (1418414569:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((705013:ℝ)/(705012:ℝ))
      = Real.log (1 + (1:ℝ)/(705012:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(705012:ℝ))^(k+1) / (k+1) := hL
    _ = (1491124702915:ℝ)/(1051261554613685184:ℝ) := hV
    _ ≤ (1418414569:ℝ)/1000000000000000 := hle

example : Real.log ((707849:ℝ)/(707848:ℝ)) ≤ (1412731681:ℝ)/1000000000000000 := by
  have hq : (707849:ℝ)/(707848:ℝ) = 1 + (1:ℝ)/(707848:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(707848:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(707848:ℝ))^(k+1) / (k+1)) = (1503145311541:ℝ)/(1063999154056152576:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1503145311541:ℝ)/(1063999154056152576:ℝ) ≤ (1412731681:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((707849:ℝ)/(707848:ℝ))
      = Real.log (1 + (1:ℝ)/(707848:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(707848:ℝ))^(k+1) / (k+1) := hL
    _ = (1503145311541:ℝ)/(1063999154056152576:ℝ) := hV
    _ ≤ (1412731681:ℝ)/1000000000000000 := hle

example : Real.log ((710623:ℝ)/(710622:ℝ)) ≤ (1407216913:ℝ)/1000000000000000 := by
  have hq : (710623:ℝ)/(710622:ℝ) = 1 + (1:ℝ)/(710622:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(710622:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(710622:ℝ))^(k+1) / (k+1)) = (189368726840:ℝ)/(134569678088835693:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (189368726840:ℝ)/(134569678088835693:ℝ) ≤ (1407216913:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((710623:ℝ)/(710622:ℝ))
      = Real.log (1 + (1:ℝ)/(710622:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(710622:ℝ))^(k+1) / (k+1) := hL
    _ = (189368726840:ℝ)/(134569678088835693:ℝ) := hV
    _ ≤ (1407216913:ℝ)/1000000000000000 := hle

example : Real.log ((713353:ℝ)/(713352:ℝ)) ≤ (1401831494:ℝ)/1000000000000000 := by
  have hq : (713353:ℝ)/(713352:ℝ) = 1 + (1:ℝ)/(713352:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(713352:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(713352:ℝ))^(k+1) / (k+1)) = (1526612157685:ℝ)/(1089012599214810624:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1526612157685:ℝ)/(1089012599214810624:ℝ) ≤ (1401831494:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((713353:ℝ)/(713352:ℝ))
      = Real.log (1 + (1:ℝ)/(713352:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(713352:ℝ))^(k+1) / (k+1) := hL
    _ = (1526612157685:ℝ)/(1089012599214810624:ℝ) := hV
    _ ≤ (1401831494:ℝ)/1000000000000000 := hle

example : Real.log ((716257:ℝ)/(716256:ℝ)) ≤ (1396147890:ℝ)/1000000000000000 := by
  have hq : (716257:ℝ)/(716256:ℝ) = 1 + (1:ℝ)/(716256:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(716256:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(716256:ℝ))^(k+1) / (k+1)) = (1539066898225:ℝ)/(1102366669788315648:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1539066898225:ℝ)/(1102366669788315648:ℝ) ≤ (1396147890:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((716257:ℝ)/(716256:ℝ))
      = Real.log (1 + (1:ℝ)/(716256:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(716256:ℝ))^(k+1) / (k+1) := hL
    _ = (1539066898225:ℝ)/(1102366669788315648:ℝ) := hV
    _ ≤ (1396147890:ℝ)/1000000000000000 := hle

example : Real.log ((719483:ℝ)/(719482:ℝ)) ≤ (1389887872:ℝ)/1000000000000000 := by
  have hq : (719483:ℝ)/(719482:ℝ) = 1 + (1:ℝ)/(719482:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(719482:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(719482:ℝ))^(k+1) / (k+1)) = (776480982875:ℝ)/(558664478761272252:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (776480982875:ℝ)/(558664478761272252:ℝ) ≤ (1389887872:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((719483:ℝ)/(719482:ℝ))
      = Real.log (1 + (1:ℝ)/(719482:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(719482:ℝ))^(k+1) / (k+1) := hL
    _ = (776480982875:ℝ)/(558664478761272252:ℝ) := hV
    _ ≤ (1389887872:ℝ)/1000000000000000 := hle

example : Real.log ((722257:ℝ)/(722256:ℝ)) ≤ (1384549673:ℝ)/1000000000000000 := by
  have hq : (722257:ℝ)/(722256:ℝ) = 1 + (1:ℝ)/(722256:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(722256:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(722256:ℝ))^(k+1) / (k+1)) = (1564960105225:ℝ)/(1130302608239259648:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1564960105225:ℝ)/(1130302608239259648:ℝ) ≤ (1384549673:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((722257:ℝ)/(722256:ℝ))
      = Real.log (1 + (1:ℝ)/(722256:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(722256:ℝ))^(k+1) / (k+1) := hL
    _ = (1564960105225:ℝ)/(1130302608239259648:ℝ) := hV
    _ ≤ (1384549673:ℝ)/1000000000000000 := hle

example : Real.log ((724993:ℝ)/(724992:ℝ)) ≤ (1379324615:ℝ)/1000000000000000 := by
  have hq : (724993:ℝ)/(724992:ℝ) = 1 + (1:ℝ)/(724992:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(724992:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(724992:ℝ))^(k+1) / (k+1)) = (1576839112705:ℝ)/(1143196530417598464:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1576839112705:ℝ)/(1143196530417598464:ℝ) ≤ (1379324615:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((724993:ℝ)/(724992:ℝ))
      = Real.log (1 + (1:ℝ)/(724992:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(724992:ℝ))^(k+1) / (k+1) := hL
    _ = (1576839112705:ℝ)/(1143196530417598464:ℝ) := hV
    _ ≤ (1379324615:ℝ)/1000000000000000 := hle

example : Real.log ((727949:ℝ)/(727948:ℝ)) ≤ (1373723555:ℝ)/1000000000000000 := by
  have hq : (727949:ℝ)/(727948:ℝ) = 1 + (1:ℝ)/(727948:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(727948:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(727948:ℝ))^(k+1) / (k+1)) = (1589723780191:ℝ)/(1157237041204186176:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1589723780191:ℝ)/(1157237041204186176:ℝ) ≤ (1373723555:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((727949:ℝ)/(727948:ℝ))
      = Real.log (1 + (1:ℝ)/(727948:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(727948:ℝ))^(k+1) / (k+1) := hL
    _ = (1589723780191:ℝ)/(1157237041204186176:ℝ) := hV
    _ ≤ (1373723555:ℝ)/1000000000000000 := hle

example : Real.log ((730889:ℝ)/(730888:ℝ)) ≤ (1368197750:ℝ)/1000000000000000 := by
  have hq : (730889:ℝ)/(730888:ℝ) = 1 + (1:ℝ)/(730888:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(730888:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(730888:ℝ))^(k+1) / (k+1)) = (1602590709301:ℝ)/(1171315119634761216:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1602590709301:ℝ)/(1171315119634761216:ℝ) ≤ (1368197750:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((730889:ℝ)/(730888:ℝ))
      = Real.log (1 + (1:ℝ)/(730888:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(730888:ℝ))^(k+1) / (k+1) := hL
    _ = (1602590709301:ℝ)/(1171315119634761216:ℝ) := hV
    _ ≤ (1368197750:ℝ)/1000000000000000 := hle

example : Real.log ((733849:ℝ)/(733848:ℝ)) ≤ (1362679083:ℝ)/1000000000000000 := by
  have hq : (733849:ℝ)/(733848:ℝ) = 1 + (1:ℝ)/(733848:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(733848:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(733848:ℝ))^(k+1) / (k+1)) = (1615597560541:ℝ)/(1185603846406488576:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1615597560541:ℝ)/(1185603846406488576:ℝ) ≤ (1362679083:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((733849:ℝ)/(733848:ℝ))
      = Real.log (1 + (1:ℝ)/(733848:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(733848:ℝ))^(k+1) / (k+1) := hL
    _ = (1615597560541:ℝ)/(1185603846406488576:ℝ) := hV
    _ ≤ (1362679083:ℝ)/1000000000000000 := hle

example : Real.log ((736679:ℝ)/(736678:ℝ)) ≤ (1357444260:ℝ)/1000000000000000 := by
  have hq : (736679:ℝ)/(736678:ℝ) = 1 + (1:ℝ)/(736678:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(736678:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(736678:ℝ))^(k+1) / (k+1)) = (407020580509:ℝ)/(299843310718453314:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (407020580509:ℝ)/(299843310718453314:ℝ) ≤ (1357444260:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((736679:ℝ)/(736678:ℝ))
      = Real.log (1 + (1:ℝ)/(736678:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(736678:ℝ))^(k+1) / (k+1) := hL
    _ = (407020580509:ℝ)/(299843310718453314:ℝ) := hV
    _ ≤ (1357444260:ℝ)/1000000000000000 := hle

example : Real.log ((739469:ℝ)/(739468:ℝ)) ≤ (1352322649:ℝ)/1000000000000000 := by
  have hq : (739469:ℝ)/(739468:ℝ) = 1 + (1:ℝ)/(739468:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(739468:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(739468:ℝ))^(k+1) / (k+1)) = (1640437659871:ℝ)/(1213051975688133696:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1640437659871:ℝ)/(1213051975688133696:ℝ) ≤ (1352322649:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((739469:ℝ)/(739468:ℝ))
      = Real.log (1 + (1:ℝ)/(739468:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(739468:ℝ))^(k+1) / (k+1) := hL
    _ = (1640437659871:ℝ)/(1213051975688133696:ℝ) := hV
    _ ≤ (1352322649:ℝ)/1000000000000000 := hle

example : Real.log ((742579:ℝ)/(742578:ℝ)) ≤ (1346658974:ℝ)/1000000000000000 := by
  have hq : (742579:ℝ)/(742578:ℝ) = 1 + (1:ℝ)/(742578:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(742578:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(742578:ℝ))^(k+1) / (k+1)) = (827132572193:ℝ)/(614210864760126828:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (827132572193:ℝ)/(614210864760126828:ℝ) ≤ (1346658974:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((742579:ℝ)/(742578:ℝ))
      = Real.log (1 + (1:ℝ)/(742578:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(742578:ℝ))^(k+1) / (k+1) := hL
    _ = (827132572193:ℝ)/(614210864760126828:ℝ) := hV
    _ ≤ (1346658974:ℝ)/1000000000000000 := hle

example : Real.log ((745903:ℝ)/(745902:ℝ)) ≤ (1340657795:ℝ)/1000000000000000 := by
  have hq : (745903:ℝ)/(745902:ℝ) = 1 + (1:ℝ)/(745902:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(745902:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(745902:ℝ))^(k+1) / (k+1)) = (208638532745:ℝ)/(155624003170804053:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (208638532745:ℝ)/(155624003170804053:ℝ) ≤ (1340657795:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((745903:ℝ)/(745902:ℝ))
      = Real.log (1 + (1:ℝ)/(745902:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(745902:ℝ))^(k+1) / (k+1) := hL
    _ = (208638532745:ℝ)/(155624003170804053:ℝ) := hV
    _ ≤ (1340657795:ℝ)/1000000000000000 := hle

example : Real.log ((748703:ℝ)/(748702:ℝ)) ≤ (1335643999:ℝ)/1000000000000000 := by
  have hq : (748703:ℝ)/(748702:ℝ) = 1 + (1:ℝ)/(748702:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(748702:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(748702:ℝ))^(k+1) / (k+1)) = (210207866420:ℝ)/(157383155108296653:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (210207866420:ℝ)/(157383155108296653:ℝ) ≤ (1335643999:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((748703:ℝ)/(748702:ℝ))
      = Real.log (1 + (1:ℝ)/(748702:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(748702:ℝ))^(k+1) / (k+1) := hL
    _ = (210207866420:ℝ)/(157383155108296653:ℝ) := hV
    _ ≤ (1335643999:ℝ)/1000000000000000 := hle

example : Real.log ((751529:ℝ)/(751528:ℝ)) ≤ (1330621528:ℝ)/1000000000000000 := by
  have hq : (751529:ℝ)/(751528:ℝ) = 1 + (1:ℝ)/(751528:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(751528:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(751528:ℝ))^(k+1) / (k+1)) = (1694381877061:ℝ)/(1273376270494649856:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1694381877061:ℝ)/(1273376270494649856:ℝ) ≤ (1330621528:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((751529:ℝ)/(751528:ℝ))
      = Real.log (1 + (1:ℝ)/(751528:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(751528:ℝ))^(k+1) / (k+1) := hL
    _ = (1694381877061:ℝ)/(1273376270494649856:ℝ) := hV
    _ ≤ (1330621528:ℝ)/1000000000000000 := hle

example : Real.log ((754279:ℝ)/(754278:ℝ)) ≤ (1325770257:ℝ)/1000000000000000 := by
  have hq : (754279:ℝ)/(754278:ℝ) = 1 + (1:ℝ)/(754278:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(754278:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(754278:ℝ))^(k+1) / (k+1)) = (426701193109:ℝ)/(321851535886419714:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (426701193109:ℝ)/(321851535886419714:ℝ) ≤ (1325770257:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((754279:ℝ)/(754278:ℝ))
      = Real.log (1 + (1:ℝ)/(754278:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(754278:ℝ))^(k+1) / (k+1) := hL
    _ = (426701193109:ℝ)/(321851535886419714:ℝ) := hV
    _ ≤ (1325770257:ℝ)/1000000000000000 := hle

example : Real.log ((757387:ℝ)/(757386:ℝ)) ≤ (1320329846:ℝ)/1000000000000000 := by
  have hq : (757387:ℝ)/(757386:ℝ) = 1 + (1:ℝ)/(757386:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(757386:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(757386:ℝ))^(k+1) / (k+1)) = (860449761455:ℝ)/(651693033254142684:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (860449761455:ℝ)/(651693033254142684:ℝ) ≤ (1320329846:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((757387:ℝ)/(757386:ℝ))
      = Real.log (1 + (1:ℝ)/(757386:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(757386:ℝ))^(k+1) / (k+1) := hL
    _ = (860449761455:ℝ)/(651693033254142684:ℝ) := hV
    _ ≤ (1320329846:ℝ)/1000000000000000 := hle

example : Real.log ((760163:ℝ)/(760162:ℝ)) ≤ (1315508199:ℝ)/1000000000000000 := by
  have hq : (760163:ℝ)/(760162:ℝ) = 1 + (1:ℝ)/(760162:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(760162:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(760162:ℝ))^(k+1) / (k+1)) = (866768829245:ℝ)/(658885160160857292:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (866768829245:ℝ)/(658885160160857292:ℝ) ≤ (1315508199:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((760163:ℝ)/(760162:ℝ))
      = Real.log (1 + (1:ℝ)/(760162:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(760162:ℝ))^(k+1) / (k+1) := hL
    _ = (866768829245:ℝ)/(658885160160857292:ℝ) := hV
    _ ≤ (1315508199:ℝ)/1000000000000000 := hle

example : Real.log ((763013:ℝ)/(763012:ℝ)) ≤ (1310594520:ℝ)/1000000000000000 := by
  have hq : (763013:ℝ)/(763012:ℝ) = 1 + (1:ℝ)/(763012:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(763012:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(763012:ℝ))^(k+1) / (k+1)) = (1746560791915:ℝ)/(1332647716240853184:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1746560791915:ℝ)/(1332647716240853184:ℝ) ≤ (1310594520:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((763013:ℝ)/(763012:ℝ))
      = Real.log (1 + (1:ℝ)/(763012:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(763012:ℝ))^(k+1) / (k+1) := hL
    _ = (1746560791915:ℝ)/(1332647716240853184:ℝ) := hV
    _ ≤ (1310594520:ℝ)/1000000000000000 := hle

example : Real.log ((765823:ℝ)/(765822:ℝ)) ≤ (1305785611:ℝ)/1000000000000000 := by
  have hq : (765823:ℝ)/(765822:ℝ) = 1 + (1:ℝ)/(765822:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(765822:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(765822:ℝ))^(k+1) / (k+1)) = (219931107290:ℝ)/(168428190412572093:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (219931107290:ℝ)/(168428190412572093:ℝ) ≤ (1305785611:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((765823:ℝ)/(765822:ℝ))
      = Real.log (1 + (1:ℝ)/(765822:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(765822:ℝ))^(k+1) / (k+1) := hL
    _ = (219931107290:ℝ)/(168428190412572093:ℝ) := hV
    _ ≤ (1305785611:ℝ)/1000000000000000 := hle

example : Real.log ((768653:ℝ)/(768652:ℝ)) ≤ (1300978012:ℝ)/1000000000000000 := by
  have hq : (768653:ℝ)/(768652:ℝ) = 1 + (1:ℝ)/(768652:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(768652:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(768652:ℝ))^(k+1) / (k+1)) = (1772476538335:ℝ)/(1362418522382351424:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1772476538335:ℝ)/(1362418522382351424:ℝ) ≤ (1300978012:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((768653:ℝ)/(768652:ℝ))
      = Real.log (1 + (1:ℝ)/(768652:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(768652:ℝ))^(k+1) / (k+1) := hL
    _ = (1772476538335:ℝ)/(1362418522382351424:ℝ) := hV
    _ ≤ (1300978012:ℝ)/1000000000000000 := hle

example : Real.log ((771517:ℝ)/(771516:ℝ)) ≤ (1296148561:ℝ)/1000000000000000 := by
  have hq : (771517:ℝ)/(771516:ℝ) = 1 + (1:ℝ)/(771516:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(771516:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(771516:ℝ))^(k+1) / (k+1)) = (1785709657495:ℝ)/(1377704464966548288:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1785709657495:ℝ)/(1377704464966548288:ℝ) ≤ (1296148561:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((771517:ℝ)/(771516:ℝ))
      = Real.log (1 + (1:ℝ)/(771516:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(771516:ℝ))^(k+1) / (k+1) := hL
    _ = (1785709657495:ℝ)/(1377704464966548288:ℝ) := hV
    _ ≤ (1296148561:ℝ)/1000000000000000 := hle

example : Real.log ((774283:ℝ)/(774282:ℝ)) ≤ (1291518278:ℝ)/1000000000000000 := by
  have hq : (774283:ℝ)/(774282:ℝ) = 1 + (1:ℝ)/(774282:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(774282:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(774282:ℝ))^(k+1) / (k+1)) = (899268342575:ℝ)/(696287740459730652:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (899268342575:ℝ)/(696287740459730652:ℝ) ≤ (1291518278:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((774283:ℝ)/(774282:ℝ))
      = Real.log (1 + (1:ℝ)/(774282:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(774282:ℝ))^(k+1) / (k+1) := hL
    _ = (899268342575:ℝ)/(696287740459730652:ℝ) := hV
    _ ≤ (1291518278:ℝ)/1000000000000000 := hle

example : Real.log ((777313:ℝ)/(777312:ℝ)) ≤ (1286483880:ℝ)/1000000000000000 := by
  have hq : (777313:ℝ)/(777312:ℝ) = 1 + (1:ℝ)/(777312:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(777312:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(777312:ℝ))^(k+1) / (k+1)) = (1812640670065:ℝ)/(1408988250849705984:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1812640670065:ℝ)/(1408988250849705984:ℝ) ≤ (1286483880:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((777313:ℝ)/(777312:ℝ))
      = Real.log (1 + (1:ℝ)/(777312:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(777312:ℝ))^(k+1) / (k+1) := hL
    _ = (1812640670065:ℝ)/(1408988250849705984:ℝ) := hV
    _ ≤ (1286483880:ℝ)/1000000000000000 := hle

example : Real.log ((780257:ℝ)/(780256:ℝ)) ≤ (1281629825:ℝ)/1000000000000000 := by
  have hq : (780257:ℝ)/(780256:ℝ) = 1 + (1:ℝ)/(780256:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(780256:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(780256:ℝ))^(k+1) / (k+1)) = (1826397106225:ℝ)/(1425058213713051648:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1826397106225:ℝ)/(1425058213713051648:ℝ) ≤ (1281629825:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((780257:ℝ)/(780256:ℝ))
      = Real.log (1 + (1:ℝ)/(780256:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(780256:ℝ))^(k+1) / (k+1) := hL
    _ = (1826397106225:ℝ)/(1425058213713051648:ℝ) := hV
    _ ≤ (1281629825:ℝ)/1000000000000000 := hle

example : Real.log ((783283:ℝ)/(783282:ℝ)) ≤ (1276678594:ℝ)/1000000000000000 := by
  have hq : (783283:ℝ)/(783282:ℝ) = 1 + (1:ℝ)/(783282:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(783282:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(783282:ℝ))^(k+1) / (k+1)) = (920295449825:ℝ)/(720851320677452652:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (920295449825:ℝ)/(720851320677452652:ℝ) ≤ (1276678594:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((783283:ℝ)/(783282:ℝ))
      = Real.log (1 + (1:ℝ)/(783282:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(783282:ℝ))^(k+1) / (k+1) := hL
    _ = (920295449825:ℝ)/(720851320677452652:ℝ) := hV
    _ ≤ (1276678594:ℝ)/1000000000000000 := hle

example : Real.log ((786053:ℝ)/(786052:ℝ)) ≤ (1272179659:ℝ)/1000000000000000 := by
  have hq : (786053:ℝ)/(786052:ℝ) = 1 + (1:ℝ)/(786052:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(786052:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(786052:ℝ))^(k+1) / (k+1)) = (1853632061035:ℝ)/(1457052115656517824:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1853632061035:ℝ)/(1457052115656517824:ℝ) ≤ (1272179659:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((786053:ℝ)/(786052:ℝ))
      = Real.log (1 + (1:ℝ)/(786052:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(786052:ℝ))^(k+1) / (k+1) := hL
    _ = (1853632061035:ℝ)/(1457052115656517824:ℝ) := hV
    _ ≤ (1272179659:ℝ)/1000000000000000 := hle

example : Real.log ((788903:ℝ)/(788902:ℝ)) ≤ (1267583765:ℝ)/1000000000000000 := by
  have hq : (788903:ℝ)/(788902:ℝ) = 1 + (1:ℝ)/(788902:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(788902:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(788902:ℝ))^(k+1) / (k+1)) = (466774478365:ℝ)/(368239552918295106:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (466774478365:ℝ)/(368239552918295106:ℝ) ≤ (1267583765:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((788903:ℝ)/(788902:ℝ))
      = Real.log (1 + (1:ℝ)/(788902:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(788902:ℝ))^(k+1) / (k+1) := hL
    _ = (466774478365:ℝ)/(368239552918295106:ℝ) := hV
    _ ≤ (1267583765:ℝ)/1000000000000000 := hle

example : Real.log ((791969:ℝ)/(791968:ℝ)) ≤ (1262676484:ℝ)/1000000000000000 := by
  have hq : (791969:ℝ)/(791968:ℝ) = 1 + (1:ℝ)/(791968:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(791968:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(791968:ℝ))^(k+1) / (k+1)) = (1881638751121:ℝ)/(1490198619266973696:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1881638751121:ℝ)/(1490198619266973696:ℝ) ≤ (1262676484:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((791969:ℝ)/(791968:ℝ))
      = Real.log (1 + (1:ℝ)/(791968:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(791968:ℝ))^(k+1) / (k+1) := hL
    _ = (1881638751121:ℝ)/(1490198619266973696:ℝ) := hV
    _ ≤ (1262676484:ℝ)/1000000000000000 := hle

example : Real.log ((794779:ℝ)/(794778:ℝ)) ≤ (1258212195:ℝ)/1000000000000000 := by
  have hq : (794779:ℝ)/(794778:ℝ) = 1 + (1:ℝ)/(794778:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(794778:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(794778:ℝ))^(k+1) / (k+1)) = (947507507843:ℝ)/(753058595822098428:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (947507507843:ℝ)/(753058595822098428:ℝ) ≤ (1258212195:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((794779:ℝ)/(794778:ℝ))
      = Real.log (1 + (1:ℝ)/(794778:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(794778:ℝ))^(k+1) / (k+1) := hL
    _ = (947507507843:ℝ)/(753058595822098428:ℝ) := hV
    _ ≤ (1258212195:ℝ)/1000000000000000 := hle

example : Real.log ((797743:ℝ)/(797742:ℝ)) ≤ (1253537327:ℝ)/1000000000000000 := by
  have hq : (797743:ℝ)/(797742:ℝ) = 1 + (1:ℝ)/(797742:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(797742:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(797742:ℝ))^(k+1) / (k+1)) = (238646962385:ℝ)/(190378824390390933:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (238646962385:ℝ)/(190378824390390933:ℝ) ≤ (1253537327:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((797743:ℝ)/(797742:ℝ))
      = Real.log (1 + (1:ℝ)/(797742:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(797742:ℝ))^(k+1) / (k+1) := hL
    _ = (238646962385:ℝ)/(190378824390390933:ℝ) := hV
    _ ≤ (1253537327:ℝ)/1000000000000000 := hle

example : Real.log ((800693:ℝ)/(800692:ℝ)) ≤ (1248918906:ℝ)/1000000000000000 := by
  have hq : (800693:ℝ)/(800692:ℝ) = 1 + (1:ℝ)/(800692:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(800692:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(800692:ℝ))^(k+1) / (k+1)) = (1923321835555:ℝ)/(1539989368814921664:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1923321835555:ℝ)/(1539989368814921664:ℝ) ≤ (1248918906:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((800693:ℝ)/(800692:ℝ))
      = Real.log (1 + (1:ℝ)/(800692:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(800692:ℝ))^(k+1) / (k+1) := hL
    _ = (1923321835555:ℝ)/(1539989368814921664:ℝ) := hV
    _ ≤ (1248918906:ℝ)/1000000000000000 := hle

example : Real.log ((803857:ℝ)/(803856:ℝ)) ≤ (1244003129:ℝ)/1000000000000000 := by
  have hq : (803857:ℝ)/(803856:ℝ) = 1 + (1:ℝ)/(803856:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(803856:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(803856:ℝ))^(k+1) / (k+1)) = (1938552200425:ℝ)/(1558317786900738048:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1938552200425:ℝ)/(1558317786900738048:ℝ) ≤ (1244003129:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((803857:ℝ)/(803856:ℝ))
      = Real.log (1 + (1:ℝ)/(803856:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(803856:ℝ))^(k+1) / (k+1) := hL
    _ = (1938552200425:ℝ)/(1558317786900738048:ℝ) := hV
    _ ≤ (1244003129:ℝ)/1000000000000000 := hle

example : Real.log ((806543:ℝ)/(806542:ℝ)) ≤ (1239860269:ℝ)/1000000000000000 := by
  have hq : (806543:ℝ)/(806542:ℝ) = 1 + (1:ℝ)/(806542:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(806542:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(806542:ℝ))^(k+1) / (k+1)) = (243941097935:ℝ)/(196748862981214533:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (243941097935:ℝ)/(196748862981214533:ℝ) ≤ (1239860269:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((806543:ℝ)/(806542:ℝ))
      = Real.log (1 + (1:ℝ)/(806542:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(806542:ℝ))^(k+1) / (k+1) := hL
    _ = (243941097935:ℝ)/(196748862981214533:ℝ) := hV
    _ ≤ (1239860269:ℝ)/1000000000000000 := hle

example : Real.log ((809729:ℝ)/(809728:ℝ)) ≤ (1234981850:ℝ)/1000000000000000 := by
  have hq : (809729:ℝ)/(809728:ℝ) = 1 + (1:ℝ)/(809728:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(809728:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(809728:ℝ))^(k+1) / (k+1)) = (1966977087361:ℝ)/(1592717406482989056:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1966977087361:ℝ)/(1592717406482989056:ℝ) ≤ (1234981850:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((809729:ℝ)/(809728:ℝ))
      = Real.log (1 + (1:ℝ)/(809728:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(809728:ℝ))^(k+1) / (k+1) := hL
    _ = (1966977087361:ℝ)/(1592717406482989056:ℝ) := hV
    _ ≤ (1234981850:ℝ)/1000000000000000 := hle

example : Real.log ((812519:ℝ)/(812518:ℝ)) ≤ (1230741209:ℝ)/1000000000000000 := by
  have hq : (812519:ℝ)/(812518:ℝ) = 1 + (1:ℝ)/(812518:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(812518:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(812518:ℝ))^(k+1) / (k+1)) = (495138820549:ℝ)/(402309451764191874:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (495138820549:ℝ)/(402309451764191874:ℝ) ≤ (1230741209:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((812519:ℝ)/(812518:ℝ))
      = Real.log (1 + (1:ℝ)/(812518:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(812518:ℝ))^(k+1) / (k+1) := hL
    _ = (495138820549:ℝ)/(402309451764191874:ℝ) := hV
    _ ≤ (1230741209:ℝ)/1000000000000000 := hle

example : Real.log ((815599:ℝ)/(815598:ℝ)) ≤ (1226093478:ℝ)/1000000000000000 := by
  have hq : (815599:ℝ)/(815598:ℝ) = 1 + (1:ℝ)/(815598:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(815598:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(815598:ℝ))^(k+1) / (k+1)) = (249449883677:ℝ)/(203450950952110197:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (249449883677:ℝ)/(203450950952110197:ℝ) ≤ (1226093478:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((815599:ℝ)/(815598:ℝ))
      = Real.log (1 + (1:ℝ)/(815598:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(815598:ℝ))^(k+1) / (k+1) := hL
    _ = (249449883677:ℝ)/(203450950952110197:ℝ) := hV
    _ ≤ (1226093478:ℝ)/1000000000000000 := hle

example : Real.log ((818509:ℝ)/(818508:ℝ)) ≤ (1221734412:ℝ)/1000000000000000 := by
  have hq : (818509:ℝ)/(818508:ℝ) = 1 + (1:ℝ)/(818508:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(818508:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(818508:ℝ))^(k+1) / (k+1)) = (2009864810431:ℝ)/(1645091431188457536:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2009864810431:ℝ)/(1645091431188457536:ℝ) ≤ (1221734412:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((818509:ℝ)/(818508:ℝ))
      = Real.log (1 + (1:ℝ)/(818508:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(818508:ℝ))^(k+1) / (k+1) := hL
    _ = (2009864810431:ℝ)/(1645091431188457536:ℝ) := hV
    _ ≤ (1221734412:ℝ)/1000000000000000 := hle

example : Real.log ((821297:ℝ)/(821296:ℝ)) ≤ (1217587073:ℝ)/1000000000000000 := by
  have hq : (821297:ℝ)/(821296:ℝ) = 1 + (1:ℝ)/(821296:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(821296:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(821296:ℝ))^(k+1) / (k+1)) = (2023580126905:ℝ)/(1661959275696427008:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2023580126905:ℝ)/(1661959275696427008:ℝ) ≤ (1217587073:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((821297:ℝ)/(821296:ℝ))
      = Real.log (1 + (1:ℝ)/(821296:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(821296:ℝ))^(k+1) / (k+1) := hL
    _ = (2023580126905:ℝ)/(1661959275696427008:ℝ) := hV
    _ ≤ (1217587073:ℝ)/1000000000000000 := hle

example : Real.log ((824183:ℝ)/(824182:ℝ)) ≤ (1213323507:ℝ)/1000000000000000 := by
  have hq : (824183:ℝ)/(824182:ℝ) = 1 + (1:ℝ)/(824182:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(824182:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(824182:ℝ))^(k+1) / (k+1)) = (509456667775:ℝ)/(419885270088417426:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (509456667775:ℝ)/(419885270088417426:ℝ) ≤ (1213323507:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((824183:ℝ)/(824182:ℝ))
      = Real.log (1 + (1:ℝ)/(824182:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(824182:ℝ))^(k+1) / (k+1) := hL
    _ = (509456667775:ℝ)/(419885270088417426:ℝ) := hV
    _ ≤ (1213323507:ℝ)/1000000000000000 := hle

example : Real.log ((827039:ℝ)/(827038:ℝ)) ≤ (1209133555:ℝ)/1000000000000000 := by
  have hq : (827039:ℝ)/(827038:ℝ) = 1 + (1:ℝ)/(827038:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(827038:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(827038:ℝ))^(k+1) / (k+1)) = (256496789972:ℝ)/(212132720433232077:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (256496789972:ℝ)/(212132720433232077:ℝ) ≤ (1209133555:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((827039:ℝ)/(827038:ℝ))
      = Real.log (1 + (1:ℝ)/(827038:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(827038:ℝ))^(k+1) / (k+1) := hL
    _ = (256496789972:ℝ)/(212132720433232077:ℝ) := hV
    _ ≤ (1209133555:ℝ)/1000000000000000 := hle

example : Real.log ((830153:ℝ)/(830152:ℝ)) ≤ (1204597952:ℝ)/1000000000000000 := by
  have hq : (830153:ℝ)/(830152:ℝ) = 1 + (1:ℝ)/(830152:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(830152:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(830152:ℝ))^(k+1) / (k+1)) = (2067455784085:ℝ)/(1716303587797415424:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2067455784085:ℝ)/(1716303587797415424:ℝ) ≤ (1204597952:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((830153:ℝ)/(830152:ℝ))
      = Real.log (1 + (1:ℝ)/(830152:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(830152:ℝ))^(k+1) / (k+1) := hL
    _ = (2067455784085:ℝ)/(1716303587797415424:ℝ) := hV
    _ ≤ (1204597952:ℝ)/1000000000000000 := hle

example : Real.log ((832889:ℝ)/(832888:ℝ)) ≤ (1200640904:ℝ)/1000000000000000 := by
  have hq : (832889:ℝ)/(832888:ℝ) = 1 + (1:ℝ)/(832888:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(832888:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(832888:ℝ))^(k+1) / (k+1)) = (2081106012301:ℝ)/(1733329264926153216:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2081106012301:ℝ)/(1733329264926153216:ℝ) ≤ (1200640904:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((832889:ℝ)/(832888:ℝ))
      = Real.log (1 + (1:ℝ)/(832888:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(832888:ℝ))^(k+1) / (k+1) := hL
    _ = (2081106012301:ℝ)/(1733329264926153216:ℝ) := hV
    _ ≤ (1200640904:ℝ)/1000000000000000 := hle

example : Real.log ((835859:ℝ)/(835858:ℝ)) ≤ (1196374747:ℝ)/1000000000000000 := by
  have hq : (835859:ℝ)/(835858:ℝ) = 1 + (1:ℝ)/(835858:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(835858:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(835858:ℝ))^(k+1) / (k+1)) = (1047987267353:ℝ)/(875969065308673068:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1047987267353:ℝ)/(875969065308673068:ℝ) ≤ (1196374747:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((835859:ℝ)/(835858:ℝ))
      = Real.log (1 + (1:ℝ)/(835858:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(835858:ℝ))^(k+1) / (k+1) := hL
    _ = (1047987267353:ℝ)/(875969065308673068:ℝ) := hV
    _ ≤ (1196374747:ℝ)/1000000000000000 := hle

example : Real.log ((838807:ℝ)/(838806:ℝ)) ≤ (1192170067:ℝ)/1000000000000000 := by
  have hq : (838807:ℝ)/(838806:ℝ) = 1 + (1:ℝ)/(838806:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(838806:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(838806:ℝ))^(k+1) / (k+1)) = (527696314675:ℝ)/(442635098775382962:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (527696314675:ℝ)/(442635098775382962:ℝ) ≤ (1192170067:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((838807:ℝ)/(838806:ℝ))
      = Real.log (1 + (1:ℝ)/(838806:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(838806:ℝ))^(k+1) / (k+1) := hL
    _ = (527696314675:ℝ)/(442635098775382962:ℝ) := hV
    _ ≤ (1192170067:ℝ)/1000000000000000 := hle

example : Real.log ((841913:ℝ)/(841912:ℝ)) ≤ (1187771890:ℝ)/1000000000000000 := by
  have hq : (841913:ℝ)/(841912:ℝ) = 1 + (1:ℝ)/(841912:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(841912:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(841912:ℝ))^(k+1) / (k+1)) = (2126446184365:ℝ)/(1790281623193987584:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2126446184365:ℝ)/(1790281623193987584:ℝ) ≤ (1187771890:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((841913:ℝ)/(841912:ℝ))
      = Real.log (1 + (1:ℝ)/(841912:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(841912:ℝ))^(k+1) / (k+1) := hL
    _ = (2126446184365:ℝ)/(1790281623193987584:ℝ) := hV
    _ ≤ (1187771890:ℝ)/1000000000000000 := hle

example : Real.log ((844643:ℝ)/(844642:ℝ)) ≤ (1183932849:ℝ)/1000000000000000 := by
  have hq : (844643:ℝ)/(844642:ℝ) = 1 + (1:ℝ)/(844642:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(844642:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(844642:ℝ))^(k+1) / (k+1)) = (1070129528765:ℝ)/(903876880499785932:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1070129528765:ℝ)/(903876880499785932:ℝ) ≤ (1183932849:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((844643:ℝ)/(844642:ℝ))
      = Real.log (1 + (1:ℝ)/(844642:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(844642:ℝ))^(k+1) / (k+1) := hL
    _ = (1070129528765:ℝ)/(903876880499785932:ℝ) := hV
    _ ≤ (1183932849:ℝ)/1000000000000000 := hle

example : Real.log ((847589:ℝ)/(847588:ℝ)) ≤ (1179817802:ℝ)/1000000000000000 := by
  have hq : (847589:ℝ)/(847588:ℝ) = 1 + (1:ℝ)/(847588:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(847588:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(847588:ℝ))^(k+1) / (k+1)) = (2155214981851:ℝ)/(1826735433644404416:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2155214981851:ℝ)/(1826735433644404416:ℝ) ≤ (1179817802:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((847589:ℝ)/(847588:ℝ))
      = Real.log (1 + (1:ℝ)/(847588:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(847588:ℝ))^(k+1) / (k+1) := hL
    _ = (2155214981851:ℝ)/(1826735433644404416:ℝ) := hV
    _ ≤ (1179817802:ℝ)/1000000000000000 := hle

example : Real.log ((850529:ℝ)/(850528:ℝ)) ≤ (1175739556:ℝ)/1000000000000000 := by
  have hq : (850529:ℝ)/(850528:ℝ) = 1 + (1:ℝ)/(850528:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(850528:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(850528:ℝ))^(k+1) / (k+1)) = (2170192360561:ℝ)/(1845810453139193856:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2170192360561:ℝ)/(1845810453139193856:ℝ) ≤ (1175739556:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((850529:ℝ)/(850528:ℝ))
      = Real.log (1 + (1:ℝ)/(850528:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(850528:ℝ))^(k+1) / (k+1) := hL
    _ = (2170192360561:ℝ)/(1845810453139193856:ℝ) := hV
    _ ≤ (1175739556:ℝ)/1000000000000000 := hle

example : Real.log ((853667:ℝ)/(853666:ℝ)) ≤ (1171417645:ℝ)/1000000000000000 := by
  have hq : (853667:ℝ)/(853666:ℝ) = 1 + (1:ℝ)/(853666:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(853666:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(853666:ℝ))^(k+1) / (k+1)) = (1093117819085:ℝ)/(933158062705818444:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1093117819085:ℝ)/(933158062705818444:ℝ) ≤ (1171417645:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((853667:ℝ)/(853666:ℝ))
      = Real.log (1 + (1:ℝ)/(853666:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(853666:ℝ))^(k+1) / (k+1) := hL
    _ = (1093117819085:ℝ)/(933158062705818444:ℝ) := hV
    _ ≤ (1171417645:ℝ)/1000000000000000 := hle

example : Real.log ((856547:ℝ)/(856546:ℝ)) ≤ (1167478942:ℝ)/1000000000000000 := by
  have hq : (856547:ℝ)/(856546:ℝ) = 1 + (1:ℝ)/(856546:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(856546:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(856546:ℝ))^(k+1) / (k+1)) = (1100505932765:ℝ)/(942634504938989004:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1100505932765:ℝ)/(942634504938989004:ℝ) ≤ (1167478942:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((856547:ℝ)/(856546:ℝ))
      = Real.log (1 + (1:ℝ)/(856546:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(856546:ℝ))^(k+1) / (k+1) := hL
    _ = (1100505932765:ℝ)/(942634504938989004:ℝ) := hV
    _ ≤ (1167478942:ℝ)/1000000000000000 := hle

example : Real.log ((859477:ℝ)/(859476:ℝ)) ≤ (1163498945:ℝ)/1000000000000000 := by
  have hq : (859477:ℝ)/(859476:ℝ) = 1 + (1:ℝ)/(859476:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(859476:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(859476:ℝ))^(k+1) / (k+1)) = (2216095694515:ℝ)/(1904682171186606528:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2216095694515:ℝ)/(1904682171186606528:ℝ) ≤ (1163498945:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((859477:ℝ)/(859476:ℝ))
      = Real.log (1 + (1:ℝ)/(859476:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(859476:ℝ))^(k+1) / (k+1) := hL
    _ = (2216095694515:ℝ)/(1904682171186606528:ℝ) := hV
    _ ≤ (1163498945:ℝ)/1000000000000000 := hle

example : Real.log ((862283:ℝ)/(862282:ℝ)) ≤ (1159712741:ℝ)/1000000000000000 := by
  have hq : (862283:ℝ)/(862282:ℝ) = 1 + (1:ℝ)/(862282:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(862282:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(862282:ℝ))^(k+1) / (k+1)) = (1115294724575:ℝ)/(961699123343234652:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1115294724575:ℝ)/(961699123343234652:ℝ) ≤ (1159712741:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((862283:ℝ)/(862282:ℝ))
      = Real.log (1 + (1:ℝ)/(862282:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(862282:ℝ))^(k+1) / (k+1) := hL
    _ = (1115294724575:ℝ)/(961699123343234652:ℝ) := hV
    _ ≤ (1159712741:ℝ)/1000000000000000 := hle

example : Real.log ((865259:ℝ)/(865258:ℝ)) ≤ (1155723985:ℝ)/1000000000000000 := by
  have hq : (865259:ℝ)/(865258:ℝ) = 1 + (1:ℝ)/(865258:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(865258:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(865258:ℝ))^(k+1) / (k+1)) = (1123006460903:ℝ)/(971690885851130268:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1123006460903:ℝ)/(971690885851130268:ℝ) ≤ (1155723985:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((865259:ℝ)/(865258:ℝ))
      = Real.log (1 + (1:ℝ)/(865258:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(865258:ℝ))^(k+1) / (k+1) := hL
    _ = (1123006460903:ℝ)/(971690885851130268:ℝ) := hV
    _ ≤ (1155723985:ℝ)/1000000000000000 := hle

example : Real.log ((868177:ℝ)/(868176:ℝ)) ≤ (1151839518:ℝ)/1000000000000000 := by
  have hq : (868177:ℝ)/(868176:ℝ) = 1 + (1:ℝ)/(868176:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(868176:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(868176:ℝ))^(k+1) / (k+1)) = (2261187398665:ℝ)/(1963109761616867328:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2261187398665:ℝ)/(1963109761616867328:ℝ) ≤ (1151839518:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((868177:ℝ)/(868176:ℝ))
      = Real.log (1 + (1:ℝ)/(868176:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(868176:ℝ))^(k+1) / (k+1) := hL
    _ = (2261187398665:ℝ)/(1963109761616867328:ℝ) := hV
    _ ≤ (1151839518:ℝ)/1000000000000000 := hle

example : Real.log ((870929:ℝ)/(870928:ℝ)) ≤ (1148199882:ℝ)/1000000000000000 := by
  have hq : (870929:ℝ)/(870928:ℝ) = 1 + (1:ℝ)/(870928:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(870928:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(870928:ℝ))^(k+1) / (k+1)) = (2275545437161:ℝ)/(1981837374268256256:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2275545437161:ℝ)/(1981837374268256256:ℝ) ≤ (1148199882:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((870929:ℝ)/(870928:ℝ))
      = Real.log (1 + (1:ℝ)/(870928:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(870928:ℝ))^(k+1) / (k+1) := hL
    _ = (2275545437161:ℝ)/(1981837374268256256:ℝ) := hV
    _ ≤ (1148199882:ℝ)/1000000000000000 := hle

example : Real.log ((874063:ℝ)/(874062:ℝ)) ≤ (1144082948:ℝ)/1000000000000000 := by
  have hq : (874063:ℝ)/(874062:ℝ) = 1 + (1:ℝ)/(874062:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(874062:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(874062:ℝ))^(k+1) / (k+1)) = (286493978555:ℝ)/(250413643130702373:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (286493978555:ℝ)/(250413643130702373:ℝ) ≤ (1144082948:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((874063:ℝ)/(874062:ℝ))
      = Real.log (1 + (1:ℝ)/(874062:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(874062:ℝ))^(k+1) / (k+1) := hL
    _ = (286493978555:ℝ)/(250413643130702373:ℝ) := hV
    _ ≤ (1144082948:ℝ)/1000000000000000 := hle

example : Real.log ((876797:ℝ)/(876796:ℝ)) ≤ (1140515503:ℝ)/1000000000000000 := by
  have hq : (876797:ℝ)/(876796:ℝ) = 1 + (1:ℝ)/(876796:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(876796:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(876796:ℝ))^(k+1) / (k+1)) = (2306312361655:ℝ)/(2022166606605619008:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2306312361655:ℝ)/(2022166606605619008:ℝ) ≤ (1140515503:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((876797:ℝ)/(876796:ℝ))
      = Real.log (1 + (1:ℝ)/(876796:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(876796:ℝ))^(k+1) / (k+1) := hL
    _ = (2306312361655:ℝ)/(2022166606605619008:ℝ) := hV
    _ ≤ (1140515503:ℝ)/1000000000000000 := hle

example : Real.log ((879689:ℝ)/(879688:ℝ)) ≤ (1136766027:ℝ)/1000000000000000 := by
  have hq : (879689:ℝ)/(879688:ℝ) = 1 + (1:ℝ)/(879688:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(879688:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(879688:ℝ))^(k+1) / (k+1)) = (2321551612501:ℝ)/(2042242255673366016:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2321551612501:ℝ)/(2042242255673366016:ℝ) ≤ (1136766027:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((879689:ℝ)/(879688:ℝ))
      = Real.log (1 + (1:ℝ)/(879688:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(879688:ℝ))^(k+1) / (k+1) := hL
    _ = (2321551612501:ℝ)/(2042242255673366016:ℝ) := hV
    _ ≤ (1136766027:ℝ)/1000000000000000 := hle

example : Real.log ((882599:ℝ)/(882598:ℝ)) ≤ (1133018016:ℝ)/1000000000000000 := by
  have hq : (882599:ℝ)/(882598:ℝ) = 1 + (1:ℝ)/(882598:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(882598:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(882598:ℝ))^(k+1) / (k+1)) = (584234091229:ℝ)/(515644132567523394:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (584234091229:ℝ)/(515644132567523394:ℝ) ≤ (1133018016:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((882599:ℝ)/(882598:ℝ))
      = Real.log (1 + (1:ℝ)/(882598:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(882598:ℝ))^(k+1) / (k+1) := hL
    _ = (584234091229:ℝ)/(515644132567523394:ℝ) := hV
    _ ≤ (1133018016:ℝ)/1000000000000000 := hle

example : Real.log ((885713:ℝ)/(885712:ℝ)) ≤ (1129034536:ℝ)/1000000000000000 := by
  have hq : (885713:ℝ)/(885712:ℝ) = 1 + (1:ℝ)/(885712:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(885712:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(885712:ℝ))^(k+1) / (k+1)) = (2353455912265:ℝ)/(2084485319691792384:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2353455912265:ℝ)/(2084485319691792384:ℝ) ≤ (1129034536:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((885713:ℝ)/(885712:ℝ))
      = Real.log (1 + (1:ℝ)/(885712:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(885712:ℝ))^(k+1) / (k+1) := hL
    _ = (2353455912265:ℝ)/(2084485319691792384:ℝ) := hV
    _ ≤ (1129034536:ℝ)/1000000000000000 := hle

example : Real.log ((888479:ℝ)/(888478:ℝ)) ≤ (1125519640:ℝ)/1000000000000000 := by
  have hq : (888479:ℝ)/(888478:ℝ) = 1 + (1:ℝ)/(888478:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(888478:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(888478:ℝ))^(k+1) / (k+1)) = (296022267092:ℝ)/(263009419832471757:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (296022267092:ℝ)/(263009419832471757:ℝ) ≤ (1125519640:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((888479:ℝ)/(888478:ℝ))
      = Real.log (1 + (1:ℝ)/(888478:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(888478:ℝ))^(k+1) / (k+1) := hL
    _ = (296022267092:ℝ)/(263009419832471757:ℝ) := hV
    _ ≤ (1125519640:ℝ)/1000000000000000 := hle

example : Real.log ((891643:ℝ)/(891642:ℝ)) ≤ (1121525725:ℝ)/1000000000000000 := by
  have hq : (891643:ℝ)/(891642:ℝ) = 1 + (1:ℝ)/(891642:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(891642:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(891642:ℝ))^(k+1) / (k+1)) = (1192537515515:ℝ)/(1063317131677471932:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1192537515515:ℝ)/(1063317131677471932:ℝ) ≤ (1121525725:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((891643:ℝ)/(891642:ℝ))
      = Real.log (1 + (1:ℝ)/(891642:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(891642:ℝ))^(k+1) / (k+1) := hL
    _ = (1192537515515:ℝ)/(1063317131677471932:ℝ) := hV
    _ ≤ (1121525725:ℝ)/1000000000000000 := hle

example : Real.log ((894449:ℝ)/(894448:ℝ)) ≤ (1118007355:ℝ)/1000000000000000 := by
  have hq : (894449:ℝ)/(894448:ℝ) = 1 + (1:ℝ)/(894448:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(894448:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(894448:ℝ))^(k+1) / (k+1)) = (2400110332441:ℝ)/(2146775086686130176:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2400110332441:ℝ)/(2146775086686130176:ℝ) ≤ (1118007355:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((894449:ℝ)/(894448:ℝ))
      = Real.log (1 + (1:ℝ)/(894448:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(894448:ℝ))^(k+1) / (k+1) := hL
    _ = (2400110332441:ℝ)/(2146775086686130176:ℝ) := hV
    _ ≤ (1118007355:ℝ)/1000000000000000 := hle

example : Real.log ((897497:ℝ)/(897496:ℝ)) ≤ (1114210475:ℝ)/1000000000000000 := by
  have hq : (897497:ℝ)/(897496:ℝ) = 1 + (1:ℝ)/(897496:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(897496:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(897496:ℝ))^(k+1) / (k+1)) = (2416495863805:ℝ)/(2168796580029239808:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2416495863805:ℝ)/(2168796580029239808:ℝ) ≤ (1114210475:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((897497:ℝ)/(897496:ℝ))
      = Real.log (1 + (1:ℝ)/(897496:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(897496:ℝ))^(k+1) / (k+1) := hL
    _ = (2416495863805:ℝ)/(2168796580029239808:ℝ) := hV
    _ ≤ (1114210475:ℝ)/1000000000000000 := hle

example : Real.log ((900623:ℝ)/(900622:ℝ)) ≤ (1110343125:ℝ)/1000000000000000 := by
  have hq : (900623:ℝ)/(900622:ℝ) = 1 + (1:ℝ)/(900622:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(900622:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(900622:ℝ))^(k+1) / (k+1)) = (304169826215:ℝ)/(273942189310290693:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (304169826215:ℝ)/(273942189310290693:ℝ) ≤ (1110343125:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((900623:ℝ)/(900622:ℝ))
      = Real.log (1 + (1:ℝ)/(900622:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(900622:ℝ))^(k+1) / (k+1) := hL
    _ = (304169826215:ℝ)/(273942189310290693:ℝ) := hV
    _ ≤ (1110343125:ℝ)/1000000000000000 := hle

example : Real.log ((903613:ℝ)/(903612:ℝ)) ≤ (1106669066:ℝ)/1000000000000000 := by
  have hq : (903613:ℝ)/(903612:ℝ) = 1 + (1:ℝ)/(903612:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(903612:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(903612:ℝ))^(k+1) / (k+1)) = (2449542584215:ℝ)/(2213437298378750784:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2449542584215:ℝ)/(2213437298378750784:ℝ) ≤ (1106669066:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((903613:ℝ)/(903612:ℝ))
      = Real.log (1 + (1:ℝ)/(903612:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(903612:ℝ))^(k+1) / (k+1) := hL
    _ = (2449542584215:ℝ)/(2213437298378750784:ℝ) := hV
    _ ≤ (1106669066:ℝ)/1000000000000000 := hle

example : Real.log ((906487:ℝ)/(906486:ℝ)) ≤ (1103160391:ℝ)/1000000000000000 := by
  have hq : (906487:ℝ)/(906486:ℝ) = 1 + (1:ℝ)/(906486:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(906486:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(906486:ℝ))^(k+1) / (k+1)) = (616287311215:ℝ)/(558656127737639442:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (616287311215:ℝ)/(558656127737639442:ℝ) ≤ (1103160391:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((906487:ℝ)/(906486:ℝ))
      = Real.log (1 + (1:ℝ)/(906486:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(906486:ℝ))^(k+1) / (k+1) := hL
    _ = (616287311215:ℝ)/(558656127737639442:ℝ) := hV
    _ ≤ (1103160391:ℝ)/1000000000000000 := hle

example : Real.log ((909217:ℝ)/(909216:ℝ)) ≤ (1099848057:ℝ)/1000000000000000 := by
  have hq : (909217:ℝ)/(909216:ℝ) = 1 + (1:ℝ)/(909216:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(909216:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(909216:ℝ))^(k+1) / (k+1)) = (2480019840145:ℝ)/(2254874958986969088:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2480019840145:ℝ)/(2254874958986969088:ℝ) ≤ (1099848057:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((909217:ℝ)/(909216:ℝ))
      = Real.log (1 + (1:ℝ)/(909216:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(909216:ℝ))^(k+1) / (k+1) := hL
    _ = (2480019840145:ℝ)/(2254874958986969088:ℝ) := hV
    _ ≤ (1099848057:ℝ)/1000000000000000 := hle

example : Real.log ((912227:ℝ)/(912226:ℝ)) ≤ (1096218978:ℝ)/1000000000000000 := by
  have hq : (912227:ℝ)/(912226:ℝ) = 1 + (1:ℝ)/(912226:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(912226:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(912226:ℝ))^(k+1) / (k+1)) = (1248233728445:ℝ)/(1138671885281218764:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1248233728445:ℝ)/(1138671885281218764:ℝ) ≤ (1096218978:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((912227:ℝ)/(912226:ℝ))
      = Real.log (1 + (1:ℝ)/(912226:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(912226:ℝ))^(k+1) / (k+1) := hL
    _ = (1248233728445:ℝ)/(1138671885281218764:ℝ) := hV
    _ ≤ (1096218978:ℝ)/1000000000000000 := hle

example : Real.log ((915557:ℝ)/(915556:ℝ)) ≤ (1092231885:ℝ)/1000000000000000 := by
  have hq : (915557:ℝ)/(915556:ℝ) = 1 + (1:ℝ)/(915556:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(915556:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(915556:ℝ))^(k+1) / (k+1)) = (2514726994075:ℝ)/(2302374645150598848:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2514726994075:ℝ)/(2302374645150598848:ℝ) ≤ (1092231885:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((915557:ℝ)/(915556:ℝ))
      = Real.log (1 + (1:ℝ)/(915556:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(915556:ℝ))^(k+1) / (k+1) := hL
    _ = (2514726994075:ℝ)/(2302374645150598848:ℝ) := hV
    _ ≤ (1092231885:ℝ)/1000000000000000 := hle

example : Real.log ((918497:ℝ)/(918496:ℝ)) ≤ (1088735778:ℝ)/1000000000000000 := by
  have hq : (918497:ℝ)/(918496:ℝ) = 1 + (1:ℝ)/(918496:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(918496:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(918496:ℝ))^(k+1) / (k+1)) = (2530903328305:ℝ)/(2324625848886263808:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2530903328305:ℝ)/(2324625848886263808:ℝ) ≤ (1088735778:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((918497:ℝ)/(918496:ℝ))
      = Real.log (1 + (1:ℝ)/(918496:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(918496:ℝ))^(k+1) / (k+1) := hL
    _ = (2530903328305:ℝ)/(2324625848886263808:ℝ) := hV
    _ ≤ (1088735778:ℝ)/1000000000000000 := hle

example : Real.log ((921467:ℝ)/(921466:ℝ)) ≤ (1085226648:ℝ)/1000000000000000 := by
  have hq : (921467:ℝ)/(921466:ℝ) = 1 + (1:ℝ)/(921466:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(921466:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(921466:ℝ))^(k+1) / (k+1)) = (1273648692635:ℝ)/(1173624603031834044:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1273648692635:ℝ)/(1173624603031834044:ℝ) ≤ (1085226648:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((921467:ℝ)/(921466:ℝ))
      = Real.log (1 + (1:ℝ)/(921466:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(921466:ℝ))^(k+1) / (k+1) := hL
    _ = (1273648692635:ℝ)/(1173624603031834044:ℝ) := hV
    _ ≤ (1085226648:ℝ)/1000000000000000 := hle

example : Real.log ((924437:ℝ)/(924436:ℝ)) ≤ (1081740067:ℝ)/1000000000000000 := by
  have hq : (924437:ℝ)/(924436:ℝ) = 1 + (1:ℝ)/(924436:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(924436:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(924436:ℝ))^(k+1) / (k+1)) = (2563744367635:ℝ)/(2370018870110981568:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2563744367635:ℝ)/(2370018870110981568:ℝ) ≤ (1081740067:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((924437:ℝ)/(924436:ℝ))
      = Real.log (1 + (1:ℝ)/(924436:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(924436:ℝ))^(k+1) / (k+1) := hL
    _ = (2563744367635:ℝ)/(2370018870110981568:ℝ) := hV
    _ ≤ (1081740067:ℝ)/1000000000000000 := hle

example : Real.log ((927149:ℝ)/(927148:ℝ)) ≤ (1078575871:ℝ)/1000000000000000 := by
  have hq : (927149:ℝ)/(927148:ℝ) = 1 + (1:ℝ)/(927148:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(927148:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(927148:ℝ))^(k+1) / (k+1)) = (2578808850991:ℝ)/(2390938757982797376:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2578808850991:ℝ)/(2390938757982797376:ℝ) ≤ (1078575871:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((927149:ℝ)/(927148:ℝ))
      = Real.log (1 + (1:ℝ)/(927148:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(927148:ℝ))^(k+1) / (k+1) := hL
    _ = (2578808850991:ℝ)/(2390938757982797376:ℝ) := hV
    _ ≤ (1078575871:ℝ)/1000000000000000 := hle

example : Real.log ((930157:ℝ)/(930156:ℝ)) ≤ (1075087903:ℝ)/1000000000000000 := by
  have hq : (930157:ℝ)/(930156:ℝ) = 1 + (1:ℝ)/(930156:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(930156:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(930156:ℝ))^(k+1) / (k+1)) = (2595569157775:ℝ)/(2414285523303709248:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2595569157775:ℝ)/(2414285523303709248:ℝ) ≤ (1075087903:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((930157:ℝ)/(930156:ℝ))
      = Real.log (1 + (1:ℝ)/(930156:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(930156:ℝ))^(k+1) / (k+1) := hL
    _ = (2595569157775:ℝ)/(2414285523303709248:ℝ) := hV
    _ ≤ (1075087903:ℝ)/1000000000000000 := hle

example : Real.log ((932999:ℝ)/(932998:ℝ)) ≤ (1071813086:ℝ)/1000000000000000 := by
  have hq : (932999:ℝ)/(932998:ℝ) = 1 + (1:ℝ)/(932998:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(932998:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(932998:ℝ))^(k+1) / (k+1)) = (652863601129:ℝ)/(609120760557896994:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (652863601129:ℝ)/(609120760557896994:ℝ) ≤ (1071813086:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((932999:ℝ)/(932998:ℝ))
      = Real.log (1 + (1:ℝ)/(932998:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(932998:ℝ))^(k+1) / (k+1) := hL
    _ = (652863601129:ℝ)/(609120760557896994:ℝ) := hV
    _ ≤ (1071813086:ℝ)/1000000000000000 := hle

example : Real.log ((935819:ℝ)/(935818:ℝ)) ≤ (1068583279:ℝ)/1000000000000000 := by
  have hq : (935819:ℝ)/(935818:ℝ) = 1 + (1:ℝ)/(935818:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(935818:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(935818:ℝ))^(k+1) / (k+1)) = (1313632291823:ℝ)/(1229321400885245148:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1313632291823:ℝ)/(1229321400885245148:ℝ) ≤ (1068583279:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((935819:ℝ)/(935818:ℝ))
      = Real.log (1 + (1:ℝ)/(935818:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(935818:ℝ))^(k+1) / (k+1) := hL
    _ = (1313632291823:ℝ)/(1229321400885245148:ℝ) := hV
    _ ≤ (1068583279:ℝ)/1000000000000000 := hle

example : Real.log ((938879:ℝ)/(938878:ℝ)) ≤ (1065100544:ℝ)/1000000000000000 := by
  have hq : (938879:ℝ)/(938878:ℝ) = 1 + (1:ℝ)/(938878:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(938878:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(938878:ℝ))^(k+1) / (k+1)) = (330559286042:ℝ)/(310355006640154557:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (330559286042:ℝ)/(310355006640154557:ℝ) ≤ (1065100544:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((938879:ℝ)/(938878:ℝ))
      = Real.log (1 + (1:ℝ)/(938878:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(938878:ℝ))^(k+1) / (k+1) := hL
    _ = (330559286042:ℝ)/(310355006640154557:ℝ) := hV
    _ ≤ (1065100544:ℝ)/1000000000000000 := hle

example : Real.log ((941879:ℝ)/(941878:ℝ)) ≤ (1061708067:ℝ)/1000000000000000 := by
  have hq : (941879:ℝ)/(941878:ℝ) = 1 + (1:ℝ)/(941878:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(941878:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(941878:ℝ))^(k+1) / (k+1)) = (665350271959:ℝ)/(626679116127276114:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (665350271959:ℝ)/(626679116127276114:ℝ) ≤ (1061708067:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((941879:ℝ)/(941878:ℝ))
      = Real.log (1 + (1:ℝ)/(941878:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(941878:ℝ))^(k+1) / (k+1) := hL
    _ = (665350271959:ℝ)/(626679116127276114:ℝ) := hV
    _ ≤ (1061708067:ℝ)/1000000000000000 := hle

example : Real.log ((944777:ℝ)/(944776:ℝ)) ≤ (1058451392:ℝ)/1000000000000000 := by
  have hq : (944777:ℝ)/(944776:ℝ) = 1 + (1:ℝ)/(944776:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(944776:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(944776:ℝ))^(k+1) / (k+1)) = (2677803653365:ℝ)/(2529925963313161728:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2677803653365:ℝ)/(2529925963313161728:ℝ) ≤ (1058451392:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((944777:ℝ)/(944776:ℝ))
      = Real.log (1 + (1:ℝ)/(944776:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(944776:ℝ))^(k+1) / (k+1) := hL
    _ = (2677803653365:ℝ)/(2529925963313161728:ℝ) := hV
    _ ≤ (1058451392:ℝ)/1000000000000000 := hle

example : Real.log ((947927:ℝ)/(947926:ℝ)) ≤ (1054934113:ℝ)/1000000000000000 := by
  have hq : (947927:ℝ)/(947926:ℝ) = 1 + (1:ℝ)/(947926:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(947926:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(947926:ℝ))^(k+1) / (k+1)) = (673922420635:ℝ)/(638828921464004082:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (673922420635:ℝ)/(638828921464004082:ℝ) ≤ (1054934113:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((947927:ℝ)/(947926:ℝ))
      = Real.log (1 + (1:ℝ)/(947926:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(947926:ℝ))^(k+1) / (k+1) := hL
    _ = (673922420635:ℝ)/(638828921464004082:ℝ) := hV
    _ ≤ (1054934113:ℝ)/1000000000000000 := hle

example : Real.log ((950927:ℝ)/(950926:ℝ)) ≤ (1051605988:ℝ)/1000000000000000 := by
  have hq : (950927:ℝ)/(950926:ℝ) = 1 + (1:ℝ)/(950926:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(950926:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(950926:ℝ))^(k+1) / (k+1)) = (339097418255:ℝ)/(322456721100233541:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (339097418255:ℝ)/(322456721100233541:ℝ) ≤ (1051605988:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((950927:ℝ)/(950926:ℝ))
      = Real.log (1 + (1:ℝ)/(950926:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(950926:ℝ))^(k+1) / (k+1) := hL
    _ = (339097418255:ℝ)/(322456721100233541:ℝ) := hV
    _ ≤ (1051605988:ℝ)/1000000000000000 := hle

example : Real.log ((954097:ℝ)/(954096:ℝ)) ≤ (1048112011:ℝ)/1000000000000000 := by
  have hq : (954097:ℝ)/(954096:ℝ) = 1 + (1:ℝ)/(954096:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(954096:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(954096:ℝ))^(k+1) / (k+1)) = (2730896100505:ℝ)/(2605538411355230208:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2730896100505:ℝ)/(2605538411355230208:ℝ) ≤ (1048112011:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((954097:ℝ)/(954096:ℝ))
      = Real.log (1 + (1:ℝ)/(954096:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(954096:ℝ))^(k+1) / (k+1) := hL
    _ = (2730896100505:ℝ)/(2605538411355230208:ℝ) := hV
    _ ≤ (1048112011:ℝ)/1000000000000000 := hle

example : Real.log ((957139:ℝ)/(957138:ℝ)) ≤ (1044780877:ℝ)/1000000000000000 := by
  have hq : (957139:ℝ)/(957138:ℝ) = 1 + (1:ℝ)/(957138:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(957138:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(957138:ℝ))^(k+1) / (k+1)) = (1374169008713:ℝ)/(1315270063745928108:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1374169008713:ℝ)/(1315270063745928108:ℝ) ≤ (1044780877:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((957139:ℝ)/(957138:ℝ))
      = Real.log (1 + (1:ℝ)/(957138:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(957138:ℝ))^(k+1) / (k+1) := hL
    _ = (1374169008713:ℝ)/(1315270063745928108:ℝ) := hV
    _ ≤ (1044780877:ℝ)/1000000000000000 := hle

example : Real.log ((960059:ℝ)/(960058:ℝ)) ≤ (1041603195:ℝ)/1000000000000000 := by
  have hq : (960059:ℝ)/(960058:ℝ) = 1 + (1:ℝ)/(960058:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(960058:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(960058:ℝ))^(k+1) / (k+1)) = (1382566325003:ℝ)/(1327344552132772668:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1382566325003:ℝ)/(1327344552132772668:ℝ) ≤ (1041603195:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((960059:ℝ)/(960058:ℝ))
      = Real.log (1 + (1:ℝ)/(960058:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(960058:ℝ))^(k+1) / (k+1) := hL
    _ = (1382566325003:ℝ)/(1327344552132772668:ℝ) := hV
    _ ≤ (1041603195:ℝ)/1000000000000000 := hle

example : Real.log ((962807:ℝ)/(962806:ℝ)) ≤ (1038630297:ℝ)/1000000000000000 := by
  have hq : (962807:ℝ)/(962806:ℝ) = 1 + (1:ℝ)/(962806:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(962806:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(962806:ℝ))^(k+1) / (k+1)) = (695246184175:ℝ)/(669387545223826962:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (695246184175:ℝ)/(669387545223826962:ℝ) ≤ (1038630297:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((962807:ℝ)/(962806:ℝ))
      = Real.log (1 + (1:ℝ)/(962806:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(962806:ℝ))^(k+1) / (k+1) := hL
    _ = (695246184175:ℝ)/(669387545223826962:ℝ) := hV
    _ ≤ (1038630297:ℝ)/1000000000000000 := hle

example : Real.log ((965759:ℝ)/(965758:ℝ)) ≤ (1035455553:ℝ)/1000000000000000 := by
  have hq : (965759:ℝ)/(965758:ℝ) = 1 + (1:ℝ)/(965758:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(965758:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(965758:ℝ))^(k+1) / (k+1)) = (349758011882:ℝ)/(337781772918112317:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (349758011882:ℝ)/(337781772918112317:ℝ) ≤ (1035455553:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((965759:ℝ)/(965758:ℝ))
      = Real.log (1 + (1:ℝ)/(965758:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(965758:ℝ))^(k+1) / (k+1) := hL
    _ = (349758011882:ℝ)/(337781772918112317:ℝ) := hV
    _ ≤ (1035455553:ℝ)/1000000000000000 := hle

example : Real.log ((968897:ℝ)/(968896:ℝ)) ≤ (1032101986:ℝ)/1000000000000000 := by
  have hq : (968897:ℝ)/(968896:ℝ) = 1 + (1:ℝ)/(968896:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(968896:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(968896:ℝ))^(k+1) / (k+1)) = (2816276923105:ℝ)/(2728680853826961408:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2816276923105:ℝ)/(2728680853826961408:ℝ) ≤ (1032101986:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((968897:ℝ)/(968896:ℝ))
      = Real.log (1 + (1:ℝ)/(968896:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(968896:ℝ))^(k+1) / (k+1) := hL
    _ = (2816276923105:ℝ)/(2728680853826961408:ℝ) := hV
    _ ≤ (1032101986:ℝ)/1000000000000000 := hle

example : Real.log ((971767:ℝ)/(971766:ℝ)) ≤ (1029053792:ℝ)/1000000000000000 := by
  have hq : (971767:ℝ)/(971766:ℝ) = 1 + (1:ℝ)/(971766:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(971766:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(971766:ℝ))^(k+1) / (k+1)) = (708246504655:ℝ)/(688250226965762322:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (708246504655:ℝ)/(688250226965762322:ℝ) ≤ (1029053792:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((971767:ℝ)/(971766:ℝ))
      = Real.log (1 + (1:ℝ)/(971766:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(971766:ℝ))^(k+1) / (k+1) := hL
    _ = (708246504655:ℝ)/(688250226965762322:ℝ) := hV
    _ ≤ (1029053792:ℝ)/1000000000000000 := hle

example : Real.log ((974749:ℝ)/(974748:ℝ)) ≤ (1025905658:ℝ)/1000000000000000 := by
  have hq : (974749:ℝ)/(974748:ℝ) = 1 + (1:ℝ)/(974748:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(974748:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(974748:ℝ))^(k+1) / (k+1)) = (2850399528391:ℝ)/(2778422664699590976:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2850399528391:ℝ)/(2778422664699590976:ℝ) ≤ (1025905658:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((974749:ℝ)/(974748:ℝ))
      = Real.log (1 + (1:ℝ)/(974748:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(974748:ℝ))^(k+1) / (k+1) := hL
    _ = (2850399528391:ℝ)/(2778422664699590976:ℝ) := hV
    _ ≤ (1025905658:ℝ)/1000000000000000 := hle

example : Real.log ((977813:ℝ)/(977812:ℝ)) ≤ (1022690957:ℝ)/1000000000000000 := by
  have hq : (977813:ℝ)/(977812:ℝ) = 1 + (1:ℝ)/(977812:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(977812:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(977812:ℝ))^(k+1) / (k+1)) = (2868347455315:ℝ)/(2804705996149953984:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2868347455315:ℝ)/(2804705996149953984:ℝ) ≤ (1022690957:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((977813:ℝ)/(977812:ℝ))
      = Real.log (1 + (1:ℝ)/(977812:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(977812:ℝ))^(k+1) / (k+1) := hL
    _ = (2868347455315:ℝ)/(2804705996149953984:ℝ) := hV
    _ ≤ (1022690957:ℝ)/1000000000000000 := hle

example : Real.log ((980899:ℝ)/(980898:ℝ)) ≤ (1019473474:ℝ)/1000000000000000 := by
  have hq : (980899:ℝ)/(980898:ℝ) = 1 + (1:ℝ)/(980898:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(980898:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(980898:ℝ))^(k+1) / (k+1)) = (1443240593933:ℝ)/(1415672533727866188:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1443240593933:ℝ)/(1415672533727866188:ℝ) ≤ (1019473474:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((980899:ℝ)/(980898:ℝ))
      = Real.log (1 + (1:ℝ)/(980898:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(980898:ℝ))^(k+1) / (k+1) := hL
    _ = (1443240593933:ℝ)/(1415672533727866188:ℝ) := hV
    _ ≤ (1019473474:ℝ)/1000000000000000 := hle

example : Real.log ((983863:ℝ)/(983862:ℝ)) ≤ (1016402192:ℝ)/1000000000000000 := by
  have hq : (983863:ℝ)/(983862:ℝ) = 1 + (1:ℝ)/(983862:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(983862:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(983862:ℝ))^(k+1) / (k+1)) = (725987957335:ℝ)/(714272326673444946:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (725987957335:ℝ)/(714272326673444946:ℝ) ≤ (1016402192:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((983863:ℝ)/(983862:ℝ))
      = Real.log (1 + (1:ℝ)/(983862:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(983862:ℝ))^(k+1) / (k+1) := hL
    _ = (725987957335:ℝ)/(714272326673444946:ℝ) := hV
    _ ≤ (1016402192:ℝ)/1000000000000000 := hle

example : Real.log ((986779:ℝ)/(986778:ℝ)) ≤ (1013398652:ℝ)/1000000000000000 := by
  have hq : (986779:ℝ)/(986778:ℝ) = 1 + (1:ℝ)/(986778:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(986778:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(986778:ℝ))^(k+1) / (k+1)) = (1460595491843:ℝ)/(1441284228547474428:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1460595491843:ℝ)/(1441284228547474428:ℝ) ≤ (1013398652:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((986779:ℝ)/(986778:ℝ))
      = Real.log (1 + (1:ℝ)/(986778:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(986778:ℝ))^(k+1) / (k+1) := hL
    _ = (1460595491843:ℝ)/(1441284228547474428:ℝ) := hV
    _ ≤ (1013398652:ℝ)/1000000000000000 := hle

example : Real.log ((989959:ℝ)/(989958:ℝ)) ≤ (1010143356:ℝ)/1000000000000000 := by
  have hq : (989959:ℝ)/(989958:ℝ) = 1 + (1:ℝ)/(989958:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(989958:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(989958:ℝ))^(k+1) / (k+1)) = (735012260089:ℝ)/(727631634479254434:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (735012260089:ℝ)/(727631634479254434:ℝ) ≤ (1010143356:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((989959:ℝ)/(989958:ℝ))
      = Real.log (1 + (1:ℝ)/(989958:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(989958:ℝ))^(k+1) / (k+1) := hL
    _ = (735012260089:ℝ)/(727631634479254434:ℝ) := hV
    _ ≤ (1010143356:ℝ)/1000000000000000 := hle

example : Real.log ((992947:ℝ)/(992946:ℝ)) ≤ (1007103607:ℝ)/1000000000000000 := by
  have hq : (992947:ℝ)/(992946:ℝ) = 1 + (1:ℝ)/(992946:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(992946:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(992946:ℝ))^(k+1) / (k+1)) = (1478911893665:ℝ)/(1468480388622909804:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1478911893665:ℝ)/(1468480388622909804:ℝ) ≤ (1007103607:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((992947:ℝ)/(992946:ℝ))
      = Real.log (1 + (1:ℝ)/(992946:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(992946:ℝ))^(k+1) / (k+1) := hL
    _ = (1478911893665:ℝ)/(1468480388622909804:ℝ) := hV
    _ ≤ (1007103607:ℝ)/1000000000000000 := hle

example : Real.log ((995983:ℝ)/(995982:ℝ)) ≤ (1004033707:ℝ)/1000000000000000 := by
  have hq : (995983:ℝ)/(995982:ℝ) = 1 + (1:ℝ)/(995982:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(995982:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(995982:ℝ))^(k+1) / (k+1)) = (371992367375:ℝ)/(370497888039039813:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (371992367375:ℝ)/(370497888039039813:ℝ) ≤ (1004033707:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((995983:ℝ)/(995982:ℝ))
      = Real.log (1 + (1:ℝ)/(995982:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(995982:ℝ))^(k+1) / (k+1) := hL
    _ = (371992367375:ℝ)/(370497888039039813:ℝ) := hV
    _ ≤ (1004033707:ℝ)/1000000000000000 := hle

example : Real.log ((998843:ℝ)/(998842:ℝ)) ≤ (1001158843:ℝ)/1000000000000000 := by
  have hq : (998843:ℝ)/(998842:ℝ) = 1 + (1:ℝ)/(998842:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(998842:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(998842:ℝ))^(k+1) / (k+1)) = (1496527262315:ℝ)/(1494795032008745532:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1496527262315:ℝ)/(1494795032008745532:ℝ) ≤ (1001158843:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((998843:ℝ)/(998842:ℝ))
      = Real.log (1 + (1:ℝ)/(998842:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(998842:ℝ))^(k+1) / (k+1) := hL
    _ = (1496527262315:ℝ)/(1494795032008745532:ℝ) := hV
    _ ≤ (1001158843:ℝ)/1000000000000000 := hle

example : Real.log ((1001743:ℝ)/(1001742:ℝ)) ≤ (998260533:ℝ)/1000000000000000 := by
  have hq : (1001743:ℝ)/(1001742:ℝ) = 1 + (1:ℝ)/(1001742:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1001742:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1001742:ℝ))^(k+1) / (k+1)) = (376307450135:ℝ)/(376963165866828933:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (376307450135:ℝ)/(376963165866828933:ℝ) ≤ (998260533:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1001743:ℝ)/(1001742:ℝ))
      = Real.log (1 + (1:ℝ)/(1001742:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1001742:ℝ))^(k+1) / (k+1) := hL
    _ = (376307450135:ℝ)/(376963165866828933:ℝ) := hV
    _ ≤ (998260533:ℝ)/1000000000000000 := hle

example : Real.log ((1004677:ℝ)/(1004676:ℝ)) ≤ (995345269:ℝ)/1000000000000000 := by
  have hq : (1004677:ℝ)/(1004676:ℝ) = 1 + (1:ℝ)/(1004676:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1004676:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1004676:ℝ))^(k+1) / (k+1)) = (3028120087915:ℝ)/(3042281091505883328:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3028120087915:ℝ)/(3042281091505883328:ℝ) ≤ (995345269:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1004677:ℝ)/(1004676:ℝ))
      = Real.log (1 + (1:ℝ)/(1004676:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1004676:ℝ))^(k+1) / (k+1) := hL
    _ = (3028120087915:ℝ)/(3042281091505883328:ℝ) := hV
    _ ≤ (995345269:ℝ)/1000000000000000 := hle

example : Real.log ((1007609:ℝ)/(1007608:ℝ)) ≤ (992448954:ℝ)/1000000000000000 := by
  have hq : (1007609:ℝ)/(1007608:ℝ) = 1 + (1:ℝ)/(1007608:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1007608:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1007608:ℝ))^(k+1) / (k+1)) = (3045820133581:ℝ)/(3068994256067099136:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3045820133581:ℝ)/(3068994256067099136:ℝ) ≤ (992448954:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1007609:ℝ)/(1007608:ℝ))
      = Real.log (1 + (1:ℝ)/(1007608:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1007608:ℝ))^(k+1) / (k+1) := hL
    _ = (3045820133581:ℝ)/(3068994256067099136:ℝ) := hV
    _ ≤ (992448954:ℝ)/1000000000000000 := hle

example : Real.log ((1010509:ℝ)/(1010508:ℝ)) ≤ (989600782:ℝ)/1000000000000000 := by
  have hq : (1010509:ℝ)/(1010508:ℝ) = 1 + (1:ℝ)/(1010508:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1010508:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1010508:ℝ))^(k+1) / (k+1)) = (3063377738431:ℝ)/(3095569243395049536:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3063377738431:ℝ)/(3095569243395049536:ℝ) ≤ (989600782:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1010509:ℝ)/(1010508:ℝ))
      = Real.log (1 + (1:ℝ)/(1010508:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1010508:ℝ))^(k+1) / (k+1) := hL
    _ = (3063377738431:ℝ)/(3095569243395049536:ℝ) := hV
    _ ≤ (989600782:ℝ)/1000000000000000 := hle

example : Real.log ((1013279:ℝ)/(1013278:ℝ)) ≤ (986895509:ℝ)/1000000000000000 := by
  have hq : (1013279:ℝ)/(1013278:ℝ) = 1 + (1:ℝ)/(1013278:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1013278:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1013278:ℝ))^(k+1) / (k+1)) = (385024424492:ℝ)/(390136971312585357:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (385024424492:ℝ)/(390136971312585357:ℝ) ≤ (986895509:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1013279:ℝ)/(1013278:ℝ))
      = Real.log (1 + (1:ℝ)/(1013278:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1013278:ℝ))^(k+1) / (k+1) := hL
    _ = (385024424492:ℝ)/(390136971312585357:ℝ) := hV
    _ ≤ (986895509:ℝ)/1000000000000000 := hle

example : Real.log ((1016339:ℝ)/(1016338:ℝ)) ≤ (983924157:ℝ)/1000000000000000 := by
  have hq : (1016339:ℝ)/(1016338:ℝ) = 1 + (1:ℝ)/(1016338:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1016338:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1016338:ℝ))^(k+1) / (k+1)) = (1549413633113:ℝ)/(1574728727757489708:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1549413633113:ℝ)/(1574728727757489708:ℝ) ≤ (983924157:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1016339:ℝ)/(1016338:ℝ))
      = Real.log (1 + (1:ℝ)/(1016338:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1016338:ℝ))^(k+1) / (k+1) := hL
    _ = (1549413633113:ℝ)/(1574728727757489708:ℝ) := hV
    _ ≤ (983924157:ℝ)/1000000000000000 := hle

example : Real.log ((1019339:ℝ)/(1019338:ℝ)) ≤ (981028384:ℝ)/1000000000000000 := by
  have hq : (1019339:ℝ)/(1019338:ℝ) = 1 + (1:ℝ)/(1019338:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1019338:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1019338:ℝ))^(k+1) / (k+1)) = (1558574172863:ℝ)/(1588714659504783708:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1558574172863:ℝ)/(1588714659504783708:ℝ) ≤ (981028384:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1019339:ℝ)/(1019338:ℝ))
      = Real.log (1 + (1:ℝ)/(1019338:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1019338:ℝ))^(k+1) / (k+1) := hL
    _ = (1558574172863:ℝ)/(1588714659504783708:ℝ) := hV
    _ ≤ (981028384:ℝ)/1000000000000000 := hle

example : Real.log ((1022113:ℝ)/(1022112:ℝ)) ≤ (978365886:ℝ)/1000000000000000 := by
  have hq : (1022113:ℝ)/(1022112:ℝ) = 1 + (1:ℝ)/(1022112:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1022112:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1022112:ℝ))^(k+1) / (k+1)) = (3134137288465:ℝ)/(3203440899255926784:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3134137288465:ℝ)/(3203440899255926784:ℝ) ≤ (978365886:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1022113:ℝ)/(1022112:ℝ))
      = Real.log (1 + (1:ℝ)/(1022112:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1022112:ℝ))^(k+1) / (k+1) := hL
    _ = (3134137288465:ℝ)/(3203440899255926784:ℝ) := hV
    _ ≤ (978365886:ℝ)/1000000000000000 := hle

example : Real.log ((1025257:ℝ)/(1025256:ℝ)) ≤ (975365678:ℝ)/1000000000000000 := by
  have hq : (1025257:ℝ)/(1025256:ℝ) = 1 + (1:ℝ)/(1025256:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1025256:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1025256:ℝ))^(k+1) / (k+1)) = (3153448058725:ℝ)/(3233093119619931648:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3153448058725:ℝ)/(3233093119619931648:ℝ) ≤ (975365678:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1025257:ℝ)/(1025256:ℝ))
      = Real.log (1 + (1:ℝ)/(1025256:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1025256:ℝ))^(k+1) / (k+1) := hL
    _ = (3153448058725:ℝ)/(3233093119619931648:ℝ) := hV
    _ ≤ (975365678:ℝ)/1000000000000000 := hle

example : Real.log ((1028117:ℝ)/(1028116:ℝ)) ≤ (972652420:ℝ)/1000000000000000 := by
  have hq : (1028117:ℝ)/(1028116:ℝ) = 1 + (1:ℝ)/(1028116:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1028116:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1028116:ℝ))^(k+1) / (k+1)) = (3171065986195:ℝ)/(3260225262995594688:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3171065986195:ℝ)/(3260225262995594688:ℝ) ≤ (972652420:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1028117:ℝ)/(1028116:ℝ))
      = Real.log (1 + (1:ℝ)/(1028116:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1028116:ℝ))^(k+1) / (k+1) := hL
    _ = (3171065986195:ℝ)/(3260225262995594688:ℝ) := hV
    _ ≤ (972652420:ℝ)/1000000000000000 := hle

example : Real.log ((1031119:ℝ)/(1031118:ℝ)) ≤ (969820638:ℝ)/1000000000000000 := by
  have hq : (1031119:ℝ)/(1031118:ℝ) = 1 + (1:ℝ)/(1031118:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1031118:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1031118:ℝ))^(k+1) / (k+1)) = (398701430387:ℝ)/(411108420848465637:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (398701430387:ℝ)/(411108420848465637:ℝ) ≤ (969820638:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1031119:ℝ)/(1031118:ℝ))
      = Real.log (1 + (1:ℝ)/(1031118:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1031118:ℝ))^(k+1) / (k+1) := hL
    _ = (398701430387:ℝ)/(411108420848465637:ℝ) := hV
    _ ≤ (969820638:ℝ)/1000000000000000 := hle

example : Real.log ((1034233:ℝ)/(1034232:ℝ)) ≤ (966900578:ℝ)/1000000000000000 := by
  have hq : (1034233:ℝ)/(1034232:ℝ) = 1 + (1:ℝ)/(1034232:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1034232:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1034232:ℝ))^(k+1) / (k+1)) = (3208905938125:ℝ)/(3318754810651605504:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3208905938125:ℝ)/(3318754810651605504:ℝ) ≤ (966900578:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1034233:ℝ)/(1034232:ℝ))
      = Real.log (1 + (1:ℝ)/(1034232:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1034232:ℝ))^(k+1) / (k+1) := hL
    _ = (3208905938125:ℝ)/(3318754810651605504:ℝ) := hV
    _ ≤ (966900578:ℝ)/1000000000000000 := hle

example : Real.log ((1037143:ℝ)/(1037142:ℝ)) ≤ (964187661:ℝ)/1000000000000000 := by
  have hq : (1037143:ℝ)/(1037142:ℝ) = 1 + (1:ℝ)/(1037142:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1037142:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1037142:ℝ))^(k+1) / (k+1)) = (806747257195:ℝ)/(836711867195300466:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (806747257195:ℝ)/(836711867195300466:ℝ) ≤ (964187661:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1037143:ℝ)/(1037142:ℝ))
      = Real.log (1 + (1:ℝ)/(1037142:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1037142:ℝ))^(k+1) / (k+1) := hL
    _ = (806747257195:ℝ)/(836711867195300466:ℝ) := hV
    _ ≤ (964187661:ℝ)/1000000000000000 := hle

example : Real.log ((1040203:ℝ)/(1040202:ℝ)) ≤ (961351277:ℝ)/1000000000000000 := by
  have hq : (1040203:ℝ)/(1040202:ℝ) = 1 + (1:ℝ)/(1040202:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1040202:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1040202:ℝ))^(k+1) / (k+1)) = (1623029521055:ℝ)/(1688279365375083612:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1623029521055:ℝ)/(1688279365375083612:ℝ) ≤ (961351277:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1040203:ℝ)/(1040202:ℝ))
      = Real.log (1 + (1:ℝ)/(1040202:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1040202:ℝ))^(k+1) / (k+1) := hL
    _ = (1623029521055:ℝ)/(1688279365375083612:ℝ) := hV
    _ ≤ (961351277:ℝ)/1000000000000000 := hle

example : Real.log ((1043369:ℝ)/(1043368:ℝ)) ≤ (958434150:ℝ)/1000000000000000 := by
  have hq : (1043369:ℝ)/(1043368:ℝ) = 1 + (1:ℝ)/(1043368:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1043368:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1043368:ℝ))^(k+1) / (k+1)) = (3265848785221:ℝ)/(3407483748262596096:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3265848785221:ℝ)/(3407483748262596096:ℝ) ≤ (958434150:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1043369:ℝ)/(1043368:ℝ))
      = Real.log (1 + (1:ℝ)/(1043368:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1043368:ℝ))^(k+1) / (k+1) := hL
    _ = (3265848785221:ℝ)/(3407483748262596096:ℝ) := hV
    _ ≤ (958434150:ℝ)/1000000000000000 := hle

example : Real.log ((1046179:ℝ)/(1046178:ℝ)) ≤ (955859828:ℝ)/1000000000000000 := by
  have hq : (1046179:ℝ)/(1046178:ℝ) = 1 + (1:ℝ)/(1046178:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1046178:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1046178:ℝ))^(k+1) / (k+1)) = (1641731826893:ℝ)/(1717544540061047628:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1641731826893:ℝ)/(1717544540061047628:ℝ) ≤ (955859828:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1046179:ℝ)/(1046178:ℝ))
      = Real.log (1 + (1:ℝ)/(1046178:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1046178:ℝ))^(k+1) / (k+1) := hL
    _ = (1641731826893:ℝ)/(1717544540061047628:ℝ) := hV
    _ ≤ (955859828:ℝ)/1000000000000000 := hle

example : Real.log ((1049089:ℝ)/(1049088:ℝ)) ≤ (953208430:ℝ)/1000000000000000 := by
  have hq : (1049089:ℝ)/(1049088:ℝ) = 1 + (1:ℝ)/(1049088:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1049088:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1049088:ℝ))^(k+1) / (k+1)) = (3301755321601:ℝ)/(3463833537705148416:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3301755321601:ℝ)/(3463833537705148416:ℝ) ≤ (953208430:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1049089:ℝ)/(1049088:ℝ))
      = Real.log (1 + (1:ℝ)/(1049088:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1049088:ℝ))^(k+1) / (k+1) := hL
    _ = (3301755321601:ℝ)/(3463833537705148416:ℝ) := hV
    _ ≤ (953208430:ℝ)/1000000000000000 := hle

example : Real.log ((1052083:ℝ)/(1052082:ℝ)) ≤ (950495804:ℝ)/1000000000000000 := by
  have hq : (1052083:ℝ)/(1052082:ℝ) = 1 + (1:ℝ)/(1052082:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1052082:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1052082:ℝ))^(k+1) / (k+1)) = (1660314013025:ℝ)/(1746787317608243052:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1660314013025:ℝ)/(1746787317608243052:ℝ) ≤ (950495804:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1052083:ℝ)/(1052082:ℝ))
      = Real.log (1 + (1:ℝ)/(1052082:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1052082:ℝ))^(k+1) / (k+1) := hL
    _ = (1660314013025:ℝ)/(1746787317608243052:ℝ) := hV
    _ ≤ (950495804:ℝ)/1000000000000000 := hle

example : Real.log ((1055167:ℝ)/(1055166:ℝ)) ≤ (947717731:ℝ)/1000000000000000 := by
  have hq : (1055167:ℝ)/(1055166:ℝ) = 1 + (1:ℝ)/(1055166:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1055166:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1055166:ℝ))^(k+1) / (k+1)) = (417515534990:ℝ)/(440548405750992861:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (417515534990:ℝ)/(440548405750992861:ℝ) ≤ (947717731:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1055167:ℝ)/(1055166:ℝ))
      = Real.log (1 + (1:ℝ)/(1055166:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1055166:ℝ))^(k+1) / (k+1) := hL
    _ = (417515534990:ℝ)/(440548405750992861:ℝ) := hV
    _ ≤ (947717731:ℝ)/1000000000000000 := hle

example : Real.log ((1058303:ℝ)/(1058302:ℝ)) ≤ (944909420:ℝ)/1000000000000000 := by
  have hq : (1058303:ℝ)/(1058302:ℝ) = 1 + (1:ℝ)/(1058302:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1058302:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1058302:ℝ))^(k+1) / (k+1)) = (420000972770:ℝ)/(444488079484889853:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (420000972770:ℝ)/(444488079484889853:ℝ) ≤ (944909420:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1058303:ℝ)/(1058302:ℝ))
      = Real.log (1 + (1:ℝ)/(1058302:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1058302:ℝ))^(k+1) / (k+1) := hL
    _ = (420000972770:ℝ)/(444488079484889853:ℝ) := hV
    _ ≤ (944909420:ℝ)/1000000000000000 := hle

example : Real.log ((1061323:ℝ)/(1061322:ℝ)) ≤ (942220674:ℝ)/1000000000000000 := by
  have hq : (1061323:ℝ)/(1061322:ℝ) = 1 + (1:ℝ)/(1061322:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1061322:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1061322:ℝ))^(k+1) / (k+1)) = (1689605785535:ℝ)/(1793216636318337372:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1689605785535:ℝ)/(1793216636318337372:ℝ) ≤ (942220674:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1061323:ℝ)/(1061322:ℝ))
      = Real.log (1 + (1:ℝ)/(1061322:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1061322:ℝ))^(k+1) / (k+1) := hL
    _ = (1689605785535:ℝ)/(1793216636318337372:ℝ) := hV
    _ ≤ (942220674:ℝ)/1000000000000000 := hle

example : Real.log ((1064257:ℝ)/(1064256:ℝ)) ≤ (939623109:ℝ)/1000000000000000 := by
  have hq : (1064257:ℝ)/(1064256:ℝ) = 1 + (1:ℝ)/(1064256:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1064256:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1064256:ℝ))^(k+1) / (k+1)) = (3397920904225:ℝ)/(3616259408807067648:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3397920904225:ℝ)/(3616259408807067648:ℝ) ≤ (939623109:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1064257:ℝ)/(1064256:ℝ))
      = Real.log (1 + (1:ℝ)/(1064256:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1064256:ℝ))^(k+1) / (k+1) := hL
    _ = (3397920904225:ℝ)/(3616259408807067648:ℝ) := hV
    _ ≤ (939623109:ℝ)/1000000000000000 := hle

example : Real.log ((1067167:ℝ)/(1067166:ℝ)) ≤ (937060901:ℝ)/1000000000000000 := by
  have hq : (1067167:ℝ)/(1067166:ℝ) = 1 + (1:ℝ)/(1067166:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1067166:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1067166:ℝ))^(k+1) / (k+1)) = (427066026740:ℝ)/(455750557024998861:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (427066026740:ℝ)/(455750557024998861:ℝ) ≤ (937060901:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1067167:ℝ)/(1067166:ℝ))
      = Real.log (1 + (1:ℝ)/(1067166:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1067166:ℝ))^(k+1) / (k+1) := hL
    _ = (427066026740:ℝ)/(455750557024998861:ℝ) := hV
    _ ≤ (937060901:ℝ)/1000000000000000 := hle

example : Real.log ((1070207:ℝ)/(1070206:ℝ)) ≤ (934399110:ℝ)/1000000000000000 := by
  have hq : (1070207:ℝ)/(1070206:ℝ) = 1 + (1:ℝ)/(1070206:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1070206:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1070206:ℝ))^(k+1) / (k+1)) = (429502630250:ℝ)/(459656506660613181:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (429502630250:ℝ)/(459656506660613181:ℝ) ≤ (934399110:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1070207:ℝ)/(1070206:ℝ))
      = Real.log (1 + (1:ℝ)/(1070206:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1070206:ℝ))^(k+1) / (k+1) := hL
    _ = (429502630250:ℝ)/(459656506660613181:ℝ) := hV
    _ ≤ (934399110:ℝ)/1000000000000000 := hle

example : Real.log ((1073239:ℝ)/(1073238:ℝ)) ≤ (931759345:ℝ)/1000000000000000 := by
  have hq : (1073239:ℝ)/(1073238:ℝ) = 1 + (1:ℝ)/(1073238:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1073238:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1073238:ℝ))^(k+1) / (k+1)) = (863879451019:ℝ)/(927148686192387954:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (863879451019:ℝ)/(927148686192387954:ℝ) ≤ (931759345:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1073239:ℝ)/(1073238:ℝ))
      = Real.log (1 + (1:ℝ)/(1073238:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1073238:ℝ))^(k+1) / (k+1) := hL
    _ = (863879451019:ℝ)/(927148686192387954:ℝ) := hV
    _ ≤ (931759345:ℝ)/1000000000000000 := hle

example : Real.log ((1076129:ℝ)/(1076128:ℝ)) ≤ (929257056:ℝ)/1000000000000000 := by
  have hq : (1076129:ℝ)/(1076128:ℝ) = 1 + (1:ℝ)/(1076128:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1076128:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1076128:ℝ))^(k+1) / (k+1)) = (3474152802961:ℝ)/(3738634844620947456:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3474152802961:ℝ)/(3738634844620947456:ℝ) ≤ (929257056:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1076129:ℝ)/(1076128:ℝ))
      = Real.log (1 + (1:ℝ)/(1076128:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1076128:ℝ))^(k+1) / (k+1) := hL
    _ = (3474152802961:ℝ)/(3738634844620947456:ℝ) := hV
    _ ≤ (929257056:ℝ)/1000000000000000 := hle

example : Real.log ((1079297:ℝ)/(1079296:ℝ)) ≤ (926529458:ℝ)/1000000000000000 := by
  have hq : (1079297:ℝ)/(1079296:ℝ) = 1 + (1:ℝ)/(1079296:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1079296:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1079296:ℝ))^(k+1) / (k+1)) = (3494637947905:ℝ)/(3771750505940779008:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3494637947905:ℝ)/(3771750505940779008:ℝ) ≤ (926529458:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1079297:ℝ)/(1079296:ℝ))
      = Real.log (1 + (1:ℝ)/(1079296:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1079296:ℝ))^(k+1) / (k+1) := hL
    _ = (3494637947905:ℝ)/(3771750505940779008:ℝ) := hV
    _ ≤ (926529458:ℝ)/1000000000000000 := hle

example : Real.log ((1082047:ℝ)/(1082046:ℝ)) ≤ (924174702:ℝ)/1000000000000000 := by
  have hq : (1082047:ℝ)/(1082046:ℝ) = 1 + (1:ℝ)/(1082046:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1082046:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1082046:ℝ))^(k+1) / (k+1)) = (439058626910:ℝ)/(475081850542737501:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (439058626910:ℝ)/(475081850542737501:ℝ) ≤ (924174702:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1082047:ℝ)/(1082046:ℝ))
      = Real.log (1 + (1:ℝ)/(1082046:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1082046:ℝ))^(k+1) / (k+1) := hL
    _ = (439058626910:ℝ)/(475081850542737501:ℝ) := hV
    _ ≤ (924174702:ℝ)/1000000000000000 := hle

example : Real.log ((1085047:ℝ)/(1085046:ℝ)) ≤ (921619490:ℝ)/1000000000000000 := by
  have hq : (1085047:ℝ)/(1085046:ℝ) = 1 + (1:ℝ)/(1085046:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1085046:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1085046:ℝ))^(k+1) / (k+1)) = (882993209695:ℝ)/(958088691703258002:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (882993209695:ℝ)/(958088691703258002:ℝ) ≤ (921619490:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1085047:ℝ)/(1085046:ℝ))
      = Real.log (1 + (1:ℝ)/(1085046:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1085046:ℝ))^(k+1) / (k+1) := hL
    _ = (882993209695:ℝ)/(958088691703258002:ℝ) := hV
    _ ≤ (921619490:ℝ)/1000000000000000 := hle

example : Real.log ((1088239:ℝ)/(1088238:ℝ)) ≤ (918916213:ℝ)/1000000000000000 := by
  have hq : (1088239:ℝ)/(1088238:ℝ) = 1 + (1:ℝ)/(1088238:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1088238:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1088238:ℝ))^(k+1) / (k+1)) = (444098025197:ℝ)/(483284568793311477:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (444098025197:ℝ)/(483284568793311477:ℝ) ≤ (918916213:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1088239:ℝ)/(1088238:ℝ))
      = Real.log (1 + (1:ℝ)/(1088238:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1088238:ℝ))^(k+1) / (k+1) := hL
    _ = (444098025197:ℝ)/(483284568793311477:ℝ) := hV
    _ ≤ (918916213:ℝ)/1000000000000000 := hle

example : Real.log ((1091147:ℝ)/(1091146:ℝ)) ≤ (916467222:ℝ)/1000000000000000 := by
  have hq : (1091147:ℝ)/(1091146:ℝ) = 1 + (1:ℝ)/(1091146:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1091146:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1091146:ℝ))^(k+1) / (k+1)) = (1785898571615:ℝ)/(1948676975772570204:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1785898571615:ℝ)/(1948676975772570204:ℝ) ≤ (916467222:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1091147:ℝ)/(1091146:ℝ))
      = Real.log (1 + (1:ℝ)/(1091146:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1091146:ℝ))^(k+1) / (k+1) := hL
    _ = (1785898571615:ℝ)/(1948676975772570204:ℝ) := hV
    _ ≤ (916467222:ℝ)/1000000000000000 := hle

example : Real.log ((1093889:ℝ)/(1093888:ℝ)) ≤ (914169956:ℝ)/1000000000000000 := by
  have hq : (1093889:ℝ)/(1093888:ℝ) = 1 + (1:ℝ)/(1093888:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1093888:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1093888:ℝ))^(k+1) / (k+1)) = (3589771228801:ℝ)/(3926809464816009216:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3589771228801:ℝ)/(3926809464816009216:ℝ) ≤ (914169956:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1093889:ℝ)/(1093888:ℝ))
      = Real.log (1 + (1:ℝ)/(1093888:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1093888:ℝ))^(k+1) / (k+1) := hL
    _ = (3589771228801:ℝ)/(3926809464816009216:ℝ) := hV
    _ ≤ (914169956:ℝ)/1000000000000000 := hle

example : Real.log ((1096967:ℝ)/(1096966:ℝ)) ≤ (911604868:ℝ)/1000000000000000 := by
  have hq : (1096967:ℝ)/(1096966:ℝ) = 1 + (1:ℝ)/(1096966:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1096966:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1096966:ℝ))^(k+1) / (k+1)) = (902500392505:ℝ)/(990012696814767522:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (902500392505:ℝ)/(990012696814767522:ℝ) ≤ (911604868:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1096967:ℝ)/(1096966:ℝ))
      = Real.log (1 + (1:ℝ)/(1096966:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1096966:ℝ))^(k+1) / (k+1) := hL
    _ = (902500392505:ℝ)/(990012696814767522:ℝ) := hV
    _ ≤ (911604868:ℝ)/1000000000000000 := hle

example : Real.log ((1100027:ℝ)/(1100026:ℝ)) ≤ (909069010:ℝ)/1000000000000000 := by
  have hq : (1100027:ℝ)/(1100026:ℝ) = 1 + (1:ℝ)/(1100026:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1100026:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1100026:ℝ))^(k+1) / (k+1)) = (1815084975995:ℝ)/(1996641573346226364:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1815084975995:ℝ)/(1996641573346226364:ℝ) ≤ (909069010:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1100027:ℝ)/(1100026:ℝ))
      = Real.log (1 + (1:ℝ)/(1100026:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1100026:ℝ))^(k+1) / (k+1) := hL
    _ = (1815084975995:ℝ)/(1996641573346226364:ℝ) := hV
    _ ≤ (909069010:ℝ)/1000000000000000 := hle

example : Real.log ((1103087:ℝ)/(1103086:ℝ)) ≤ (906547222:ℝ)/1000000000000000 := by
  have hq : (1103087:ℝ)/(1103086:ℝ) = 1 + (1:ℝ)/(1103086:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1103086:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1103086:ℝ))^(k+1) / (k+1)) = (456299314445:ℝ)/(503337613723500021:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (456299314445:ℝ)/(503337613723500021:ℝ) ≤ (906547222:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1103087:ℝ)/(1103086:ℝ))
      = Real.log (1 + (1:ℝ)/(1103086:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1103086:ℝ))^(k+1) / (k+1) := hL
    _ = (456299314445:ℝ)/(503337613723500021:ℝ) := hV
    _ ≤ (906547222:ℝ)/1000000000000000 := hle

example : Real.log ((1105913:ℝ)/(1105912:ℝ)) ≤ (904230671:ℝ)/1000000000000000 := by
  have hq : (1105913:ℝ)/(1105912:ℝ) = 1 + (1:ℝ)/(1105912:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1105912:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1105912:ℝ))^(k+1) / (k+1)) = (3669122396365:ℝ)/(4057728322169731584:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3669122396365:ℝ)/(4057728322169731584:ℝ) ≤ (904230671:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1105913:ℝ)/(1105912:ℝ))
      = Real.log (1 + (1:ℝ)/(1105912:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1105912:ℝ))^(k+1) / (k+1) := hL
    _ = (3669122396365:ℝ)/(4057728322169731584:ℝ) := hV
    _ ≤ (904230671:ℝ)/1000000000000000 := hle

example : Real.log ((1108703:ℝ)/(1108702:ℝ)) ≤ (901955215:ℝ)/1000000000000000 := by
  have hq : (1108703:ℝ)/(1108702:ℝ) = 1 + (1:ℝ)/(1108702:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1108702:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1108702:ℝ))^(k+1) / (k+1)) = (460957338920:ℝ)/(511064554053916653:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (460957338920:ℝ)/(511064554053916653:ℝ) ≤ (901955215:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1108703:ℝ)/(1108702:ℝ))
      = Real.log (1 + (1:ℝ)/(1108702:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1108702:ℝ))^(k+1) / (k+1) := hL
    _ = (460957338920:ℝ)/(511064554053916653:ℝ) := hV
    _ ≤ (901955215:ℝ)/1000000000000000 := hle

example : Real.log ((1111559:ℝ)/(1111558:ℝ)) ≤ (899637762:ℝ)/1000000000000000 := by
  have hq : (1111559:ℝ)/(1111558:ℝ) = 1 + (1:ℝ)/(1111558:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1111558:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1111558:ℝ))^(k+1) / (k+1)) = (926670473689:ℝ)/(1030048441727964834:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (926670473689:ℝ)/(1030048441727964834:ℝ) ≤ (899637762:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1111559:ℝ)/(1111558:ℝ))
      = Real.log (1 + (1:ℝ)/(1111558:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1111558:ℝ))^(k+1) / (k+1) := hL
    _ = (926670473689:ℝ)/(1030048441727964834:ℝ) := hV
    _ ≤ (899637762:ℝ)/1000000000000000 := hle

example : Real.log ((1114697:ℝ)/(1114696:ℝ)) ≤ (897105178:ℝ)/1000000000000000 := by
  have hq : (1114697:ℝ)/(1114696:ℝ) = 1 + (1:ℝ)/(1114696:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1114696:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1114696:ℝ))^(k+1) / (k+1)) = (3727639845205:ℝ)/(4155187088710276608:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3727639845205:ℝ)/(4155187088710276608:ℝ) ≤ (897105178:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1114697:ℝ)/(1114696:ℝ))
      = Real.log (1 + (1:ℝ)/(1114696:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1114696:ℝ))^(k+1) / (k+1) := hL
    _ = (3727639845205:ℝ)/(4155187088710276608:ℝ) := hV
    _ ≤ (897105178:ℝ)/1000000000000000 := hle

example : Real.log ((1117729:ℝ)/(1117728:ℝ)) ≤ (894671650:ℝ)/1000000000000000 := by
  have hq : (1117729:ℝ)/(1117728:ℝ) = 1 + (1:ℝ)/(1117728:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1117728:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1117728:ℝ))^(k+1) / (k+1)) = (3747945969361:ℝ)/(4189186026414637056:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3747945969361:ℝ)/(4189186026414637056:ℝ) ≤ (894671650:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1117729:ℝ)/(1117728:ℝ))
      = Real.log (1 + (1:ℝ)/(1117728:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1117728:ℝ))^(k+1) / (k+1) := hL
    _ = (3747945969361:ℝ)/(4189186026414637056:ℝ) := hV
    _ ≤ (894671650:ℝ)/1000000000000000 := hle

example : Real.log ((1120633:ℝ)/(1120632:ℝ)) ≤ (892353204:ℝ)/1000000000000000 := by
  have hq : (1120633:ℝ)/(1120632:ℝ) = 1 + (1:ℝ)/(1120632:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1120632:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1120632:ℝ))^(k+1) / (k+1)) = (3767446557325:ℝ)/(4221923054151227904:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3767446557325:ℝ)/(4221923054151227904:ℝ) ≤ (892353204:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1120633:ℝ)/(1120632:ℝ))
      = Real.log (1 + (1:ℝ)/(1120632:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1120632:ℝ))^(k+1) / (k+1) := hL
    _ = (3767446557325:ℝ)/(4221923054151227904:ℝ) := hV
    _ ≤ (892353204:ℝ)/1000000000000000 := hle

example : Real.log ((1123879:ℝ)/(1123878:ℝ)) ≤ (889775898:ℝ)/1000000000000000 := by
  have hq : (1123879:ℝ)/(1123878:ℝ) = 1 + (1:ℝ)/(1123878:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1123878:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1123878:ℝ))^(k+1) / (k+1)) = (947325897709:ℝ)/(1064679208928274114:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (947325897709:ℝ)/(1064679208928274114:ℝ) ≤ (889775898:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1123879:ℝ)/(1123878:ℝ))
      = Real.log (1 + (1:ℝ)/(1123878:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1123878:ℝ))^(k+1) / (k+1) := hL
    _ = (947325897709:ℝ)/(1064679208928274114:ℝ) := hV
    _ ≤ (889775898:ℝ)/1000000000000000 := hle

example : Real.log ((1126889:ℝ)/(1126888:ℝ)) ≤ (887399243:ℝ)/1000000000000000 := by
  have hq : (1126889:ℝ)/(1126888:ℝ) = 1 + (1:ℝ)/(1126888:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1126888:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1126888:ℝ))^(k+1) / (k+1)) = (3809628003301:ℝ)/(4293025986197577216:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3809628003301:ℝ)/(4293025986197577216:ℝ) ≤ (887399243:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1126889:ℝ)/(1126888:ℝ))
      = Real.log (1 + (1:ℝ)/(1126888:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1126888:ℝ))^(k+1) / (k+1) := hL
    _ = (3809628003301:ℝ)/(4293025986197577216:ℝ) := hV
    _ ≤ (887399243:ℝ)/1000000000000000 := hle

example : Real.log ((1129757:ℝ)/(1129756:ℝ)) ≤ (885146491:ℝ)/1000000000000000 := by
  have hq : (1129757:ℝ)/(1129756:ℝ) = 1 + (1:ℝ)/(1129756:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1129756:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1129756:ℝ))^(k+1) / (k+1)) = (3829044163975:ℝ)/(4325887533037539648:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3829044163975:ℝ)/(4325887533037539648:ℝ) ≤ (885146491:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1129757:ℝ)/(1129756:ℝ))
      = Real.log (1 + (1:ℝ)/(1129756:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1129756:ℝ))^(k+1) / (k+1) := hL
    _ = (3829044163975:ℝ)/(4325887533037539648:ℝ) := hV
    _ ≤ (885146491:ℝ)/1000000000000000 := hle

example : Real.log ((1132697:ℝ)/(1132696:ℝ)) ≤ (882849026:ℝ)/1000000000000000 := by
  have hq : (1132697:ℝ)/(1132696:ℝ) = 1 + (1:ℝ)/(1132696:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1132696:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1132696:ℝ))^(k+1) / (k+1)) = (3848998986205:ℝ)/(4359747680177668608:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3848998986205:ℝ)/(4359747680177668608:ℝ) ≤ (882849026:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1132697:ℝ)/(1132696:ℝ))
      = Real.log (1 + (1:ℝ)/(1132696:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1132696:ℝ))^(k+1) / (k+1) := hL
    _ = (3848998986205:ℝ)/(4359747680177668608:ℝ) := hV
    _ ≤ (882849026:ℝ)/1000000000000000 := hle

example : Real.log ((1135633:ℝ)/(1135632:ℝ)) ≤ (880566558:ℝ)/1000000000000000 := by
  have hq : (1135633:ℝ)/(1135632:ℝ) = 1 + (1:ℝ)/(1135632:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1135632:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1135632:ℝ))^(k+1) / (k+1)) = (3868978414825:ℝ)/(4393737629673467904:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3868978414825:ℝ)/(4393737629673467904:ℝ) ≤ (880566558:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1135633:ℝ)/(1135632:ℝ))
      = Real.log (1 + (1:ℝ)/(1135632:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1135632:ℝ))^(k+1) / (k+1) := hL
    _ = (3868978414825:ℝ)/(4393737629673467904:ℝ) := hV
    _ ≤ (880566558:ℝ)/1000000000000000 := hle

example : Real.log ((1138567:ℝ)/(1138566:ℝ)) ≤ (878297404:ℝ)/1000000000000000 := by
  have hq : (1138567:ℝ)/(1138566:ℝ) = 1 + (1:ℝ)/(1138566:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1138566:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1138566:ℝ))^(k+1) / (k+1)) = (972248975305:ℝ)/(1106970112941529122:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (972248975305:ℝ)/(1106970112941529122:ℝ) ≤ (878297404:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1138567:ℝ)/(1138566:ℝ))
      = Real.log (1 + (1:ℝ)/(1138566:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1138566:ℝ))^(k+1) / (k+1) := hL
    _ = (972248975305:ℝ)/(1106970112941529122:ℝ) := hV
    _ ≤ (878297404:ℝ)/1000000000000000 := hle

example : Real.log ((1141633:ℝ)/(1141632:ℝ)) ≤ (875938624:ℝ)/1000000000000000 := by
  have hq : (1141633:ℝ)/(1141632:ℝ) = 1 + (1:ℝ)/(1141632:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1141632:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1141632:ℝ))^(k+1) / (k+1)) = (3909969157825:ℝ)/(4463747864570363904:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3909969157825:ℝ)/(4463747864570363904:ℝ) ≤ (875938624:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1141633:ℝ)/(1141632:ℝ))
      = Real.log (1 + (1:ℝ)/(1141632:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1141632:ℝ))^(k+1) / (k+1) := hL
    _ = (3909969157825:ℝ)/(4463747864570363904:ℝ) := hV
    _ ≤ (875938624:ℝ)/1000000000000000 := hle

example : Real.log ((1144667:ℝ)/(1144666:ℝ)) ≤ (873616902:ℝ)/1000000000000000 := by
  have hq : (1144667:ℝ)/(1144666:ℝ) = 1 + (1:ℝ)/(1144666:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1144666:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1144666:ℝ))^(k+1) / (k+1)) = (1965389518835:ℝ)/(2249715541661400444:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1965389518835:ℝ)/(2249715541661400444:ℝ) ≤ (873616902:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1144667:ℝ)/(1144666:ℝ))
      = Real.log (1 + (1:ℝ)/(1144666:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1144666:ℝ))^(k+1) / (k+1) := hL
    _ = (1965389518835:ℝ)/(2249715541661400444:ℝ) := hV
    _ ≤ (873616902:ℝ)/1000000000000000 := hle

example : Real.log ((1147709:ℝ)/(1147708:ℝ)) ≤ (871301382:ℝ)/1000000000000000 := by
  have hq : (1147709:ℝ)/(1147708:ℝ) = 1 + (1:ℝ)/(1147708:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1147708:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1147708:ℝ))^(k+1) / (k+1)) = (3951699238231:ℝ)/(4535398805160956736:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3951699238231:ℝ)/(4535398805160956736:ℝ) ≤ (871301382:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1147709:ℝ)/(1147708:ℝ))
      = Real.log (1 + (1:ℝ)/(1147708:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1147708:ℝ))^(k+1) / (k+1) := hL
    _ = (3951699238231:ℝ)/(4535398805160956736:ℝ) := hV
    _ ≤ (871301382:ℝ)/1000000000000000 := hle

example : Real.log ((1150777:ℝ)/(1150776:ℝ)) ≤ (868978470:ℝ)/1000000000000000 := by
  have hq : (1150777:ℝ)/(1150776:ℝ) = 1 + (1:ℝ)/(1150776:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1150776:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1150776:ℝ))^(k+1) / (k+1)) = (3972854480365:ℝ)/(4571867573923465728:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3972854480365:ℝ)/(4571867573923465728:ℝ) ≤ (868978470:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1150777:ℝ)/(1150776:ℝ))
      = Real.log (1 + (1:ℝ)/(1150776:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1150776:ℝ))^(k+1) / (k+1) := hL
    _ = (3972854480365:ℝ)/(4571867573923465728:ℝ) := hV
    _ ≤ (868978470:ℝ)/1000000000000000 := hle

example : Real.log ((1153589:ℝ)/(1153588:ℝ)) ≤ (866860238:ℝ)/1000000000000000 := by
  have hq : (1153589:ℝ)/(1153588:ℝ) = 1 + (1:ℝ)/(1153588:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1153588:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1153588:ℝ))^(k+1) / (k+1)) = (3992294090851:ℝ)/(4605464551823380416:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3992294090851:ℝ)/(4605464551823380416:ℝ) ≤ (866860238:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1153589:ℝ)/(1153588:ℝ))
      = Real.log (1 + (1:ℝ)/(1153588:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1153588:ℝ))^(k+1) / (k+1) := hL
    _ = (3992294090851:ℝ)/(4605464551823380416:ℝ) := hV
    _ ≤ (866860238:ℝ)/1000000000000000 := hle

example : Real.log ((1156553:ℝ)/(1156552:ℝ)) ≤ (864638658:ℝ)/1000000000000000 := by
  have hq : (1156553:ℝ)/(1156552:ℝ) = 1 + (1:ℝ)/(1156552:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1156552:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1156552:ℝ))^(k+1) / (k+1)) = (4012835851285:ℝ)/(4641055335893005824:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4012835851285:ℝ)/(4641055335893005824:ℝ) ≤ (864638658:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1156553:ℝ)/(1156552:ℝ))
      = Real.log (1 + (1:ℝ)/(1156552:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1156552:ℝ))^(k+1) / (k+1) := hL
    _ = (4012835851285:ℝ)/(4641055335893005824:ℝ) := hV
    _ ≤ (864638658:ℝ)/1000000000000000 := hle

example : Real.log ((1159523:ℝ)/(1159522:ℝ)) ≤ (862423973:ℝ)/1000000000000000 := by
  have hq : (1159523:ℝ)/(1159522:ℝ) = 1 + (1:ℝ)/(1159522:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1159522:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1159522:ℝ))^(k+1) / (k+1)) = (2016736033085:ℝ)/(2338450806922656972:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2016736033085:ℝ)/(2338450806922656972:ℝ) ≤ (862423973:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1159523:ℝ)/(1159522:ℝ))
      = Real.log (1 + (1:ℝ)/(1159522:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1159522:ℝ))^(k+1) / (k+1) := hL
    _ = (2016736033085:ℝ)/(2338450806922656972:ℝ) := hV
    _ ≤ (862423973:ℝ)/1000000000000000 := hle

example : Real.log ((1162507:ℝ)/(1162506:ℝ)) ≤ (860210245:ℝ)/1000000000000000 := by
  have hq : (1162507:ℝ)/(1162506:ℝ) = 1 + (1:ℝ)/(1162506:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1162506:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1162506:ℝ))^(k+1) / (k+1)) = (2027129428175:ℝ)/(2356551136594575324:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2027129428175:ℝ)/(2356551136594575324:ℝ) ≤ (860210245:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1162507:ℝ)/(1162506:ℝ))
      = Real.log (1 + (1:ℝ)/(1162506:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1162506:ℝ))^(k+1) / (k+1) := hL
    _ = (2027129428175:ℝ)/(2356551136594575324:ℝ) := hV
    _ ≤ (860210245:ℝ)/1000000000000000 := hle

example : Real.log ((1165349:ℝ)/(1165348:ℝ)) ≤ (858112403:ℝ)/1000000000000000 := by
  have hq : (1165349:ℝ)/(1165348:ℝ) = 1 + (1:ℝ)/(1165348:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1165348:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1165348:ℝ))^(k+1) / (k+1)) = (4074106135291:ℝ)/(4747753473601872576:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4074106135291:ℝ)/(4747753473601872576:ℝ) ≤ (858112403:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1165349:ℝ)/(1165348:ℝ))
      = Real.log (1 + (1:ℝ)/(1165348:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1165348:ℝ))^(k+1) / (k+1) := hL
    _ = (4074106135291:ℝ)/(4747753473601872576:ℝ) := hV
    _ ≤ (858112403:ℝ)/1000000000000000 := hle

example : Real.log ((1168327:ℝ)/(1168326:ℝ)) ≤ (855925122:ℝ)/1000000000000000 := by
  have hq : (1168327:ℝ)/(1168326:ℝ) = 1 + (1:ℝ)/(1168326:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1168326:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1168326:ℝ))^(k+1) / (k+1)) = (1023738793585:ℝ)/(1196061161623312482:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1023738793585:ℝ)/(1196061161623312482:ℝ) ≤ (855925122:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1168327:ℝ)/(1168326:ℝ))
      = Real.log (1 + (1:ℝ)/(1168326:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1168326:ℝ))^(k+1) / (k+1) := hL
    _ = (1023738793585:ℝ)/(1196061161623312482:ℝ) := hV
    _ ≤ (855925122:ℝ)/1000000000000000 := hle

example : Real.log ((1171399:ℝ)/(1171398:ℝ)) ≤ (853680453:ℝ)/1000000000000000 := by
  have hq : (1171399:ℝ)/(1171398:ℝ) = 1 + (1:ℝ)/(1171398:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1171398:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1171398:ℝ))^(k+1) / (k+1)) = (1029129516529:ℝ)/(1205520771967722594:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1029129516529:ℝ)/(1205520771967722594:ℝ) ≤ (853680453:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1171399:ℝ)/(1171398:ℝ))
      = Real.log (1 + (1:ℝ)/(1171398:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1171398:ℝ))^(k+1) / (k+1) := hL
    _ = (1029129516529:ℝ)/(1205520771967722594:ℝ) := hV
    _ ≤ (853680453:ℝ)/1000000000000000 := hle

example : Real.log ((1174603:ℝ)/(1174602:ℝ)) ≤ (851351842:ℝ)/1000000000000000 := by
  have hq : (1174603:ℝ)/(1174602:ℝ) = 1 + (1:ℝ)/(1174602:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1174602:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1174602:ℝ))^(k+1) / (k+1)) = (2069533906655:ℝ)/(2430879700591582812:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2069533906655:ℝ)/(2430879700591582812:ℝ) ≤ (851351842:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1174603:ℝ)/(1174602:ℝ))
      = Real.log (1 + (1:ℝ)/(1174602:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1174602:ℝ))^(k+1) / (k+1) := hL
    _ = (2069533906655:ℝ)/(2430879700591582812:ℝ) := hV
    _ ≤ (851351842:ℝ)/1000000000000000 := hle

example : Real.log ((1177489:ℝ)/(1177488:ℝ)) ≤ (849265196:ℝ)/1000000000000000 := by
  have hq : (1177489:ℝ)/(1177488:ℝ) = 1 + (1:ℝ)/(1177488:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1177488:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1177488:ℝ))^(k+1) / (k+1)) = (4159432204201:ℝ)/(4897683586976034816:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4159432204201:ℝ)/(4897683586976034816:ℝ) ≤ (849265196:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1177489:ℝ)/(1177488:ℝ))
      = Real.log (1 + (1:ℝ)/(1177488:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1177488:ℝ))^(k+1) / (k+1) := hL
    _ = (4159432204201:ℝ)/(4897683586976034816:ℝ) := hV
    _ ≤ (849265196:ℝ)/1000000000000000 := hle

example : Real.log ((1180133:ℝ)/(1180132:ℝ)) ≤ (847362480:ℝ)/1000000000000000 := by
  have hq : (1180133:ℝ)/(1180132:ℝ) = 1 + (1:ℝ)/(1180132:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1180132:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1180132:ℝ))^(k+1) / (k+1)) = (4178132842075:ℝ)/(4930750356249779904:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4178132842075:ℝ)/(4930750356249779904:ℝ) ≤ (847362480:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1180133:ℝ)/(1180132:ℝ))
      = Real.log (1 + (1:ℝ)/(1180132:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1180132:ℝ))^(k+1) / (k+1) := hL
    _ = (4178132842075:ℝ)/(4930750356249779904:ℝ) := hV
    _ ≤ (847362480:ℝ)/1000000000000000 := hle

example : Real.log ((1183103:ℝ)/(1183102:ℝ)) ≤ (845235304:ℝ)/1000000000000000 := by
  have hq : (1183103:ℝ)/(1183102:ℝ) = 1 + (1:ℝ)/(1183102:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1183102:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1183102:ℝ))^(k+1) / (k+1)) = (524898656570:ℝ)/(621008912834571453:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (524898656570:ℝ)/(621008912834571453:ℝ) ≤ (845235304:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1183103:ℝ)/(1183102:ℝ))
      = Real.log (1 + (1:ℝ)/(1183102:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1183102:ℝ))^(k+1) / (k+1) := hL
    _ = (524898656570:ℝ)/(621008912834571453:ℝ) := hV
    _ ≤ (845235304:ℝ)/1000000000000000 := hle

example : Real.log ((1185907:ℝ)/(1185906:ℝ)) ≤ (843236800:ℝ)/1000000000000000 := by
  have hq : (1185907:ℝ)/(1185906:ℝ) = 1 + (1:ℝ)/(1185906:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1185906:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1185906:ℝ))^(k+1) / (k+1)) = (2109558671825:ℝ)/(2501739341048486124:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2109558671825:ℝ)/(2501739341048486124:ℝ) ≤ (843236800:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1185907:ℝ)/(1185906:ℝ))
      = Real.log (1 + (1:ℝ)/(1185906:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1185906:ℝ))^(k+1) / (k+1) := hL
    _ = (2109558671825:ℝ)/(2501739341048486124:ℝ) := hV
    _ ≤ (843236800:ℝ)/1000000000000000 := hle

example : Real.log ((1188973:ℝ)/(1188972:ℝ)) ≤ (841062347:ℝ)/1000000000000000 := by
  have hq : (1188973:ℝ)/(1188972:ℝ) = 1 + (1:ℝ)/(1188972:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1188972:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1188972:ℝ))^(k+1) / (k+1)) = (4240961466895:ℝ)/(5042386557697518144:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4240961466895:ℝ)/(5042386557697518144:ℝ) ≤ (841062347:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1188973:ℝ)/(1188972:ℝ))
      = Real.log (1 + (1:ℝ)/(1188972:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1188972:ℝ))^(k+1) / (k+1) := hL
    _ = (4240961466895:ℝ)/(5042386557697518144:ℝ) := hV
    _ ≤ (841062347:ℝ)/1000000000000000 := hle

example : Real.log ((1192069:ℝ)/(1192068:ℝ)) ≤ (838877969:ℝ)/1000000000000000 := by
  have hq : (1192069:ℝ)/(1192068:ℝ) = 1 + (1:ℝ)/(1192068:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1192068:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1192068:ℝ))^(k+1) / (k+1)) = (4263076561771:ℝ)/(5081879282375215296:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4263076561771:ℝ)/(5081879282375215296:ℝ) ≤ (838877969:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1192069:ℝ)/(1192068:ℝ))
      = Real.log (1 + (1:ℝ)/(1192068:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1192068:ℝ))^(k+1) / (k+1) := hL
    _ = (4263076561771:ℝ)/(5081879282375215296:ℝ) := hV
    _ ≤ (838877969:ℝ)/1000000000000000 := hle

example : Real.log ((1195037:ℝ)/(1195036:ℝ)) ≤ (836794526:ℝ)/1000000000000000 := by
  have hq : (1195037:ℝ)/(1195036:ℝ) = 1 + (1:ℝ)/(1195036:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1195036:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1195036:ℝ))^(k+1) / (k+1)) = (4284331331335:ℝ)/(5119932319038619968:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4284331331335:ℝ)/(5119932319038619968:ℝ) ≤ (836794526:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1195037:ℝ)/(1195036:ℝ))
      = Real.log (1 + (1:ℝ)/(1195036:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1195036:ℝ))^(k+1) / (k+1) := hL
    _ = (4284331331335:ℝ)/(5119932319038619968:ℝ) := hV
    _ ≤ (836794526:ℝ)/1000000000000000 := hle

example : Real.log ((1198133:ℝ)/(1198132:ℝ)) ≤ (834632231:ℝ)/1000000000000000 := by
  have hq : (1198133:ℝ)/(1198132:ℝ) = 1 + (1:ℝ)/(1198132:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1198132:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1198132:ℝ))^(k+1) / (k+1)) = (4306559071075:ℝ)/(5159828386224467904:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4306559071075:ℝ)/(5159828386224467904:ℝ) ≤ (834632231:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1198133:ℝ)/(1198132:ℝ))
      = Real.log (1 + (1:ℝ)/(1198132:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1198132:ℝ))^(k+1) / (k+1) := hL
    _ = (4306559071075:ℝ)/(5159828386224467904:ℝ) := hV
    _ ≤ (834632231:ℝ)/1000000000000000 := hle

example : Real.log ((1201087:ℝ)/(1201086:ℝ)) ≤ (832579503:ℝ)/1000000000000000 := by
  have hq : (1201087:ℝ)/(1201086:ℝ) = 1 + (1:ℝ)/(1201086:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1201086:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1201086:ℝ))^(k+1) / (k+1)) = (540977617070:ℝ)/(649760912664909021:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (540977617070:ℝ)/(649760912664909021:ℝ) ≤ (832579503:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1201087:ℝ)/(1201086:ℝ))
      = Real.log (1 + (1:ℝ)/(1201086:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1201086:ℝ))^(k+1) / (k+1) := hL
    _ = (540977617070:ℝ)/(649760912664909021:ℝ) := hV
    _ ≤ (832579503:ℝ)/1000000000000000 := hle

example : Real.log ((1204139:ℝ)/(1204138:ℝ)) ≤ (830469254:ℝ)/1000000000000000 := by
  have hq : (1204139:ℝ)/(1204138:ℝ) = 1 + (1:ℝ)/(1204138:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1204138:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1204138:ℝ))^(k+1) / (k+1)) = (2174921581463:ℝ)/(2618906810720334108:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2174921581463:ℝ)/(2618906810720334108:ℝ) ≤ (830469254:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1204139:ℝ)/(1204138:ℝ))
      = Real.log (1 + (1:ℝ)/(1204138:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1204138:ℝ))^(k+1) / (k+1) := hL
    _ = (2174921581463:ℝ)/(2618906810720334108:ℝ) := hV
    _ ≤ (830469254:ℝ)/1000000000000000 := hle

example : Real.log ((1207237:ℝ)/(1207236:ℝ)) ≤ (828338111:ℝ)/1000000000000000 := by
  have hq : (1207237:ℝ)/(1207236:ℝ) = 1 + (1:ℝ)/(1207236:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1207236:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1207236:ℝ))^(k+1) / (k+1)) = (4372254468235:ℝ)/(5278345181341080768:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4372254468235:ℝ)/(5278345181341080768:ℝ) ≤ (828338111:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1207237:ℝ)/(1207236:ℝ))
      = Real.log (1 + (1:ℝ)/(1207236:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1207236:ℝ))^(k+1) / (k+1) := hL
    _ = (4372254468235:ℝ)/(5278345181341080768:ℝ) := hV
    _ ≤ (828338111:ℝ)/1000000000000000 := hle

example : Real.log ((1210379:ℝ)/(1210378:ℝ)) ≤ (826187843:ℝ)/1000000000000000 := by
  have hq : (1210379:ℝ)/(1210378:ℝ) = 1 + (1:ℝ)/(1210378:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1210378:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1210378:ℝ))^(k+1) / (k+1)) = (2197521446543:ℝ)/(2659832712184395228:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2197521446543:ℝ)/(2659832712184395228:ℝ) ≤ (826187843:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1210379:ℝ)/(1210378:ℝ))
      = Real.log (1 + (1:ℝ)/(1210378:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1210378:ℝ))^(k+1) / (k+1) := hL
    _ = (2197521446543:ℝ)/(2659832712184395228:ℝ) := hV
    _ ≤ (826187843:ℝ)/1000000000000000 := hle

example : Real.log ((1213087:ℝ)/(1213086:ℝ)) ≤ (824343525:ℝ)/1000000000000000 := by
  have hq : (1213087:ℝ)/(1213086:ℝ) = 1 + (1:ℝ)/(1213086:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1213086:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1213086:ℝ))^(k+1) / (k+1)) = (551841388820:ℝ)/(669431338918755021:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (551841388820:ℝ)/(669431338918755021:ℝ) ≤ (824343525:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1213087:ℝ)/(1213086:ℝ))
      = Real.log (1 + (1:ℝ)/(1213086:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1213086:ℝ))^(k+1) / (k+1) := hL
    _ = (551841388820:ℝ)/(669431338918755021:ℝ) := hV
    _ ≤ (824343525:ℝ)/1000000000000000 := hle

example : Real.log ((1216013:ℝ)/(1216012:ℝ)) ≤ (822359969:ℝ)/1000000000000000 := by
  have hq : (1216013:ℝ)/(1216012:ℝ) = 1 + (1:ℝ)/(1216012:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1216012:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1216012:ℝ))^(k+1) / (k+1)) = (4436053728415:ℝ)/(5394296784423941184:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4436053728415:ℝ)/(5394296784423941184:ℝ) ≤ (822359969:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1216013:ℝ)/(1216012:ℝ))
      = Real.log (1 + (1:ℝ)/(1216012:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1216012:ℝ))^(k+1) / (k+1) := hL
    _ = (4436053728415:ℝ)/(5394296784423941184:ℝ) := hV
    _ ≤ (822359969:ℝ)/1000000000000000 := hle

example : Real.log ((1218953:ℝ)/(1218952:ℝ)) ≤ (820376513:ℝ)/1000000000000000 := by
  have hq : (1218953:ℝ)/(1218952:ℝ) = 1 + (1:ℝ)/(1218952:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1218952:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1218952:ℝ))^(k+1) / (k+1)) = (4457530106485:ℝ)/(5433517467124852224:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4457530106485:ℝ)/(5433517467124852224:ℝ) ≤ (820376513:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1218953:ℝ)/(1218952:ℝ))
      = Real.log (1 + (1:ℝ)/(1218952:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1218952:ℝ))^(k+1) / (k+1) := hL
    _ = (4457530106485:ℝ)/(5433517467124852224:ℝ) := hV
    _ ≤ (820376513:ℝ)/1000000000000000 := hle

example : Real.log ((1222003:ℝ)/(1222002:ℝ)) ≤ (818328933:ℝ)/1000000000000000 := by
  have hq : (1222003:ℝ)/(1222002:ℝ) = 1 + (1:ℝ)/(1222002:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1222002:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1222002:ℝ))^(k+1) / (k+1)) = (2239932415505:ℝ)/(2737203011577996012:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2239932415505:ℝ)/(2737203011577996012:ℝ) ≤ (818328933:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1222003:ℝ)/(1222002:ℝ))
      = Real.log (1 + (1:ℝ)/(1222002:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1222002:ℝ))^(k+1) / (k+1) := hL
    _ = (2239932415505:ℝ)/(2737203011577996012:ℝ) := hV
    _ ≤ (818328933:ℝ)/1000000000000000 := hle

example : Real.log ((1224893:ℝ)/(1224892:ℝ)) ≤ (816398175:ℝ)/1000000000000000 := by
  have hq : (1224893:ℝ)/(1224892:ℝ) = 1 + (1:ℝ)/(1224892:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1224892:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1224892:ℝ))^(k+1) / (k+1)) = (4501079397655:ℝ)/(5513338396091820864:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4501079397655:ℝ)/(5513338396091820864:ℝ) ≤ (816398175:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1224893:ℝ)/(1224892:ℝ))
      = Real.log (1 + (1:ℝ)/(1224892:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1224892:ℝ))^(k+1) / (k+1) := hL
    _ = (4501079397655:ℝ)/(5513338396091820864:ℝ) := hV
    _ ≤ (816398175:ℝ)/1000000000000000 := hle

example : Real.log ((1227929:ℝ)/(1227928:ℝ)) ≤ (814379666:ℝ)/1000000000000000 := by
  have hq : (1227929:ℝ)/(1227928:ℝ) = 1 + (1:ℝ)/(1227928:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1227928:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1227928:ℝ))^(k+1) / (k+1)) = (4523419677661:ℝ)/(5554435939660448256:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4523419677661:ℝ)/(5554435939660448256:ℝ) ≤ (814379666:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1227929:ℝ)/(1227928:ℝ))
      = Real.log (1 + (1:ℝ)/(1227928:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1227928:ℝ))^(k+1) / (k+1) := hL
    _ = (4523419677661:ℝ)/(5554435939660448256:ℝ) := hV
    _ ≤ (814379666:ℝ)/1000000000000000 := hle

example : Real.log ((1231039:ℝ)/(1231038:ℝ)) ≤ (812322281:ℝ)/1000000000000000 := by
  have hq : (1231039:ℝ)/(1231038:ℝ) = 1 + (1:ℝ)/(1231038:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1231038:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1231038:ℝ))^(k+1) / (k+1)) = (568295228222:ℝ)/(699593305307530077:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (568295228222:ℝ)/(699593305307530077:ℝ) ≤ (812322281:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1231039:ℝ)/(1231038:ℝ))
      = Real.log (1 + (1:ℝ)/(1231038:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1231038:ℝ))^(k+1) / (k+1) := hL
    _ = (568295228222:ℝ)/(699593305307530077:ℝ) := hV
    _ ≤ (812322281:ℝ)/1000000000000000 := hle

example : Real.log ((1234147:ℝ)/(1234146:ℝ)) ≤ (810276577:ℝ)/1000000000000000 := by
  have hq : (1234147:ℝ)/(1234146:ℝ) = 1 + (1:ℝ)/(1234146:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1234146:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1234146:ℝ))^(k+1) / (k+1)) = (2284673598365:ℝ)/(2819621925064416204:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2284673598365:ℝ)/(2819621925064416204:ℝ) ≤ (810276577:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1234147:ℝ)/(1234146:ℝ))
      = Real.log (1 + (1:ℝ)/(1234146:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1234146:ℝ))^(k+1) / (k+1) := hL
    _ = (2284673598365:ℝ)/(2819621925064416204:ℝ) := hV
    _ ≤ (810276577:ℝ)/1000000000000000 := hle

example : Real.log ((1237309:ℝ)/(1237308:ℝ)) ≤ (808205877:ℝ)/1000000000000000 := by
  have hq : (1237309:ℝ)/(1237308:ℝ) = 1 + (1:ℝ)/(1237308:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1237308:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1237308:ℝ))^(k+1) / (k+1)) = (4592791404631:ℝ)/(5682699843676566336:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4592791404631:ℝ)/(5682699843676566336:ℝ) ≤ (808205877:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1237309:ℝ)/(1237308:ℝ))
      = Real.log (1 + (1:ℝ)/(1237308:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1237308:ℝ))^(k+1) / (k+1) := hL
    _ = (4592791404631:ℝ)/(5682699843676566336:ℝ) := hV
    _ ≤ (808205877:ℝ)/1000000000000000 := hle

example : Real.log ((1240199:ℝ)/(1240198:ℝ)) ≤ (806322538:ℝ)/1000000000000000 := by
  have hq : (1240199:ℝ)/(1240198:ℝ) = 1 + (1:ℝ)/(1240198:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1240198:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1240198:ℝ))^(k+1) / (k+1)) = (1153567844329:ℝ)/(1430653110184981794:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1153567844329:ℝ)/(1430653110184981794:ℝ) ≤ (806322538:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1240199:ℝ)/(1240198:ℝ))
      = Real.log (1 + (1:ℝ)/(1240198:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1240198:ℝ))^(k+1) / (k+1) := hL
    _ = (1153567844329:ℝ)/(1430653110184981794:ℝ) := hV
    _ ≤ (806322538:ℝ)/1000000000000000 := hle

example : Real.log ((1243393:ℝ)/(1243392:ℝ)) ≤ (804251274:ℝ)/1000000000000000 := by
  have hq : (1243393:ℝ)/(1243392:ℝ) = 1 + (1:ℝ)/(1243392:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1243392:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1243392:ℝ))^(k+1) / (k+1)) = (4638069131905:ℝ)/(5766940373091876864:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4638069131905:ℝ)/(5766940373091876864:ℝ) ≤ (804251274:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1243393:ℝ)/(1243392:ℝ))
      = Real.log (1 + (1:ℝ)/(1243392:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1243392:ℝ))^(k+1) / (k+1) := hL
    _ = (4638069131905:ℝ)/(5766940373091876864:ℝ) := hV
    _ ≤ (804251274:ℝ)/1000000000000000 := hle

example : Real.log ((1246313:ℝ)/(1246312:ℝ)) ≤ (802366984:ℝ)/1000000000000000 := by
  have hq : (1246313:ℝ)/(1246312:ℝ) = 1 + (1:ℝ)/(1246312:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1246312:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1246312:ℝ))^(k+1) / (k+1)) = (4659878934565:ℝ)/(5807665364634729984:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4659878934565:ℝ)/(5807665364634729984:ℝ) ≤ (802366984:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1246313:ℝ)/(1246312:ℝ))
      = Real.log (1 + (1:ℝ)/(1246312:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1246312:ℝ))^(k+1) / (k+1) := hL
    _ = (4659878934565:ℝ)/(5807665364634729984:ℝ) := hV
    _ ≤ (802366984:ℝ)/1000000000000000 := hle

example : Real.log ((1249187:ℝ)/(1249186:ℝ)) ≤ (800520981:ℝ)/1000000000000000 := by
  have hq : (1249187:ℝ)/(1249186:ℝ) = 1 + (1:ℝ)/(1249186:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1249186:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1249186:ℝ))^(k+1) / (k+1)) = (2340697557005:ℝ)/(2923967788793470284:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2340697557005:ℝ)/(2923967788793470284:ℝ) ≤ (800520981:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1249187:ℝ)/(1249186:ℝ))
      = Real.log (1 + (1:ℝ)/(1249186:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1249186:ℝ))^(k+1) / (k+1) := hL
    _ = (2340697557005:ℝ)/(2923967788793470284:ℝ) := hV
    _ ≤ (800520981:ℝ)/1000000000000000 := hle

example : Real.log ((1252429:ℝ)/(1252428:ℝ)) ≤ (798448775:ℝ)/1000000000000000 := by
  have hq : (1252429:ℝ)/(1252428:ℝ) = 1 + (1:ℝ)/(1252428:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1252428:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1252428:ℝ))^(k+1) / (k+1)) = (4705725806911:ℝ)/(5893585113760520256:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4705725806911:ℝ)/(5893585113760520256:ℝ) ≤ (798448775:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1252429:ℝ)/(1252428:ℝ))
      = Real.log (1 + (1:ℝ)/(1252428:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1252428:ℝ))^(k+1) / (k+1) := hL
    _ = (4705725806911:ℝ)/(5893585113760520256:ℝ) := hV
    _ ≤ (798448775:ℝ)/1000000000000000 := hle

example : Real.log ((1255393:ℝ)/(1255392:ℝ)) ≤ (796563626:ℝ)/1000000000000000 := by
  have hq : (1255393:ℝ)/(1255392:ℝ) = 1 + (1:ℝ)/(1255392:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1255392:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1255392:ℝ))^(k+1) / (k+1)) = (4728025337905:ℝ)/(5935527549015588864:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4728025337905:ℝ)/(5935527549015588864:ℝ) ≤ (796563626:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1255393:ℝ)/(1255392:ℝ))
      = Real.log (1 + (1:ℝ)/(1255392:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1255392:ℝ))^(k+1) / (k+1) := hL
    _ = (4728025337905:ℝ)/(5935527549015588864:ℝ) := hV
    _ ≤ (796563626:ℝ)/1000000000000000 := hle

example : Real.log ((1258337:ℝ)/(1258336:ℝ)) ≤ (794699988:ℝ)/1000000000000000 := by
  have hq : (1258337:ℝ)/(1258336:ℝ) = 1 + (1:ℝ)/(1258336:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1258336:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1258336:ℝ))^(k+1) / (k+1)) = (4750226579185:ℝ)/(5977383487858311168:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4750226579185:ℝ)/(5977383487858311168:ℝ) ≤ (794699988:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1258337:ℝ)/(1258336:ℝ))
      = Real.log (1 + (1:ℝ)/(1258336:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1258336:ℝ))^(k+1) / (k+1) := hL
    _ = (4750226579185:ℝ)/(5977383487858311168:ℝ) := hV
    _ ≤ (794699988:ℝ)/1000000000000000 := hle

example : Real.log ((1261289:ℝ)/(1261288:ℝ)) ≤ (792840022:ℝ)/1000000000000000 := by
  have hq : (1261289:ℝ)/(1261288:ℝ) = 1 + (1:ℝ)/(1261288:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1261288:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1261288:ℝ))^(k+1) / (k+1)) = (4772540364901:ℝ)/(6019550278035119616:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4772540364901:ℝ)/(6019550278035119616:ℝ) ≤ (792840022:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1261289:ℝ)/(1261288:ℝ))
      = Real.log (1 + (1:ℝ)/(1261288:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1261288:ℝ))^(k+1) / (k+1) := hL
    _ = (4772540364901:ℝ)/(6019550278035119616:ℝ) := hV
    _ ≤ (792840022:ℝ)/1000000000000000 := hle

example : Real.log ((1264387:ℝ)/(1264386:ℝ)) ≤ (790897405:ℝ)/1000000000000000 := by
  have hq : (1264387:ℝ)/(1264386:ℝ) = 1 + (1:ℝ)/(1264386:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1264386:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1264386:ℝ))^(k+1) / (k+1)) = (2398006987205:ℝ)/(3032007661527516684:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2398006987205:ℝ)/(3032007661527516684:ℝ) ≤ (790897405:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1264387:ℝ)/(1264386:ℝ))
      = Real.log (1 + (1:ℝ)/(1264386:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1264386:ℝ))^(k+1) / (k+1) := hL
    _ = (2398006987205:ℝ)/(3032007661527516684:ℝ) := hV
    _ ≤ (790897405:ℝ)/1000000000000000 := hle

example : Real.log ((1267193:ℝ)/(1267192:ℝ)) ≤ (789146086:ℝ)/1000000000000000 := by
  have hq : (1267193:ℝ)/(1267192:ℝ) = 1 + (1:ℝ)/(1267192:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1267192:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1267192:ℝ))^(k+1) / (k+1)) = (4817324793805:ℝ)/(6104477848773425664:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4817324793805:ℝ)/(6104477848773425664:ℝ) ≤ (789146086:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1267193:ℝ)/(1267192:ℝ))
      = Real.log (1 + (1:ℝ)/(1267192:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1267192:ℝ))^(k+1) / (k+1) := hL
    _ = (4817324793805:ℝ)/(6104477848773425664:ℝ) := hV
    _ ≤ (789146086:ℝ)/1000000000000000 := hle

example : Real.log ((1270309:ℝ)/(1270308:ℝ)) ≤ (787210352:ℝ)/1000000000000000 := by
  have hq : (1270309:ℝ)/(1270308:ℝ) = 1 + (1:ℝ)/(1270308:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1270308:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1270308:ℝ))^(k+1) / (k+1)) = (4841045339131:ℝ)/(6149621043183174336:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4841045339131:ℝ)/(6149621043183174336:ℝ) ≤ (787210352:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1270309:ℝ)/(1270308:ℝ))
      = Real.log (1 + (1:ℝ)/(1270308:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1270308:ℝ))^(k+1) / (k+1) := hL
    _ = (4841045339131:ℝ)/(6149621043183174336:ℝ) := hV
    _ ≤ (787210352:ℝ)/1000000000000000 := hle

example : Real.log ((1273267:ℝ)/(1273266:ℝ)) ≤ (785381538:ℝ)/1000000000000000 := by
  have hq : (1273267:ℝ)/(1273266:ℝ) = 1 + (1:ℝ)/(1273266:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1273266:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1273266:ℝ))^(k+1) / (k+1)) = (2431808505185:ℝ)/(3096340304066977644:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2431808505185:ℝ)/(3096340304066977644:ℝ) ≤ (785381538:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1273267:ℝ)/(1273266:ℝ))
      = Real.log (1 + (1:ℝ)/(1273266:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1273266:ℝ))^(k+1) / (k+1) := hL
    _ = (2431808505185:ℝ)/(3096340304066977644:ℝ) := hV
    _ ≤ (785381538:ℝ)/1000000000000000 := hle

example : Real.log ((1276409:ℝ)/(1276408:ℝ)) ≤ (783448247:ℝ)/1000000000000000 := by
  have hq : (1276409:ℝ)/(1276408:ℝ) = 1 + (1:ℝ)/(1276408:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1276408:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1276408:ℝ))^(k+1) / (k+1)) = (4887650232781:ℝ)/(6238638302148327936:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4887650232781:ℝ)/(6238638302148327936:ℝ) ≤ (783448247:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1276409:ℝ)/(1276408:ℝ))
      = Real.log (1 + (1:ℝ)/(1276408:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1276408:ℝ))^(k+1) / (k+1) := hL
    _ = (4887650232781:ℝ)/(6238638302148327936:ℝ) := hV
    _ ≤ (783448247:ℝ)/1000000000000000 := hle

example : Real.log ((1279549:ℝ)/(1279548:ℝ)) ≤ (781525672:ℝ)/1000000000000000 := by
  have hq : (1279549:ℝ)/(1279548:ℝ) = 1 + (1:ℝ)/(1279548:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1279548:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1279548:ℝ))^(k+1) / (k+1)) = (4911727333591:ℝ)/(6284793342105043776:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4911727333591:ℝ)/(6284793342105043776:ℝ) ≤ (781525672:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1279549:ℝ)/(1279548:ℝ))
      = Real.log (1 + (1:ℝ)/(1279548:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1279548:ℝ))^(k+1) / (k+1) := hL
    _ = (4911727333591:ℝ)/(6284793342105043776:ℝ) := hV
    _ ≤ (781525672:ℝ)/1000000000000000 := hle

example : Real.log ((1282543:ℝ)/(1282542:ℝ)) ≤ (779701259:ℝ)/1000000000000000 := by
  have hq : (1282543:ℝ)/(1282542:ℝ) = 1 + (1:ℝ)/(1282542:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1282542:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1282542:ℝ))^(k+1) / (k+1)) = (616842502685:ℝ)/(791126725499836533:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (616842502685:ℝ)/(791126725499836533:ℝ) ≤ (779701259:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1282543:ℝ)/(1282542:ℝ))
      = Real.log (1 + (1:ℝ)/(1282542:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1282542:ℝ))^(k+1) / (k+1) := hL
    _ = (616842502685:ℝ)/(791126725499836533:ℝ) := hV
    _ ≤ (779701259:ℝ)/1000000000000000 := hle

example : Real.log ((1285649:ℝ)/(1285648:ℝ)) ≤ (777817578:ℝ)/1000000000000000 := by
  have hq : (1285649:ℝ)/(1285648:ℝ) = 1 + (1:ℝ)/(1285648:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1285648:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1285648:ℝ))^(k+1) / (k+1)) = (4958670411241:ℝ)/(6375107176206053376:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4958670411241:ℝ)/(6375107176206053376:ℝ) ≤ (777817578:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1285649:ℝ)/(1285648:ℝ))
      = Real.log (1 + (1:ℝ)/(1285648:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1285648:ℝ))^(k+1) / (k+1) := hL
    _ = (4958670411241:ℝ)/(6375107176206053376:ℝ) := hV
    _ ≤ (777817578:ℝ)/1000000000000000 := hle

example : Real.log ((1288429:ℝ)/(1288428:ℝ)) ≤ (776139306:ℝ)/1000000000000000 := by
  have hq : (1288429:ℝ)/(1288428:ℝ) = 1 + (1:ℝ)/(1288428:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1288428:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1288428:ℝ))^(k+1) / (k+1)) = (4980138200911:ℝ)/(6416551991992136256:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4980138200911:ℝ)/(6416551991992136256:ℝ) ≤ (776139306:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1288429:ℝ)/(1288428:ℝ))
      = Real.log (1 + (1:ℝ)/(1288428:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1288428:ℝ))^(k+1) / (k+1) := hL
    _ = (4980138200911:ℝ)/(6416551991992136256:ℝ) := hV
    _ ≤ (776139306:ℝ)/1000000000000000 := hle

example : Real.log ((1291483:ℝ)/(1291482:ℝ)) ≤ (774303951:ℝ)/1000000000000000 := by
  have hq : (1291483:ℝ)/(1291482:ℝ) = 1 + (1:ℝ)/(1291482:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1291482:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1291482:ℝ))^(k+1) / (k+1)) = (2501887665875:ℝ)/(3231144137443248252:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2501887665875:ℝ)/(3231144137443248252:ℝ) ≤ (774303951:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1291483:ℝ)/(1291482:ℝ))
      = Real.log (1 + (1:ℝ)/(1291482:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1291482:ℝ))^(k+1) / (k+1) := hL
    _ = (2501887665875:ℝ)/(3231144137443248252:ℝ) := hV
    _ ≤ (774303951:ℝ)/1000000000000000 := hle

example : Real.log ((1294583:ℝ)/(1294582:ℝ)) ≤ (772449807:ℝ)/1000000000000000 := by
  have hq : (1294583:ℝ)/(1294582:ℝ) = 1 + (1:ℝ)/(1294582:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1294582:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1294582:ℝ))^(k+1) / (k+1)) = (1256956430575:ℝ)/(1627233798284779026:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1256956430575:ℝ)/(1627233798284779026:ℝ) ≤ (772449807:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1294583:ℝ)/(1294582:ℝ))
      = Real.log (1 + (1:ℝ)/(1294582:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1294582:ℝ))^(k+1) / (k+1) := hL
    _ = (1256956430575:ℝ)/(1627233798284779026:ℝ) := hV
    _ ≤ (772449807:ℝ)/1000000000000000 := hle

example : Real.log ((1297403:ℝ)/(1297402:ℝ)) ≤ (770770830:ℝ)/1000000000000000 := by
  have hq : (1297403:ℝ)/(1297402:ℝ) = 1 + (1:ℝ)/(1297402:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1297402:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1297402:ℝ))^(k+1) / (k+1)) = (2524876951355:ℝ)/(3275781668880193212:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2524876951355:ℝ)/(3275781668880193212:ℝ) ≤ (770770830:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1297403:ℝ)/(1297402:ℝ))
      = Real.log (1 + (1:ℝ)/(1297402:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1297402:ℝ))^(k+1) / (k+1) := hL
    _ = (2524876951355:ℝ)/(3275781668880193212:ℝ) := hV
    _ ≤ (770770830:ℝ)/1000000000000000 := hle

example : Real.log ((1300639:ℝ)/(1300638:ℝ)) ≤ (768853146:ℝ)/1000000000000000 := by
  have hq : (1300639:ℝ)/(1300638:ℝ) = 1 + (1:ℝ)/(1300638:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1300638:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1300638:ℝ))^(k+1) / (k+1)) = (634371958772:ℝ)/(825088592899235277:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (634371958772:ℝ)/(825088592899235277:ℝ) ≤ (768853146:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1300639:ℝ)/(1300638:ℝ))
      = Real.log (1 + (1:ℝ)/(1300638:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1300638:ℝ))^(k+1) / (k+1) := hL
    _ = (634371958772:ℝ)/(825088592899235277:ℝ) := hV
    _ ≤ (768853146:ℝ)/1000000000000000 := hle

example : Real.log ((1303669:ℝ)/(1303668:ℝ)) ≤ (767066169:ℝ)/1000000000000000 := by
  have hq : (1303669:ℝ)/(1303668:ℝ) = 1 + (1:ℝ)/(1303668:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1303668:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1303668:ℝ))^(k+1) / (k+1)) = (5098648807171:ℝ)/(6646947842471080896:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5098648807171:ℝ)/(6646947842471080896:ℝ) ≤ (767066169:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1303669:ℝ)/(1303668:ℝ))
      = Real.log (1 + (1:ℝ)/(1303668:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1303668:ℝ))^(k+1) / (k+1) := hL
    _ = (5098648807171:ℝ)/(6646947842471080896:ℝ) := hV
    _ ≤ (767066169:ℝ)/1000000000000000 := hle

example : Real.log ((1306777:ℝ)/(1306776:ℝ)) ≤ (765241801:ℝ)/1000000000000000 := by
  have hq : (1306777:ℝ)/(1306776:ℝ) = 1 + (1:ℝ)/(1306776:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1306776:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1306776:ℝ))^(k+1) / (k+1)) = (5122988582365:ℝ)/(6694601089202569728:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5122988582365:ℝ)/(6694601089202569728:ℝ) ≤ (765241801:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1306777:ℝ)/(1306776:ℝ))
      = Real.log (1 + (1:ℝ)/(1306776:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1306776:ℝ))^(k+1) / (k+1) := hL
    _ = (5122988582365:ℝ)/(6694601089202569728:ℝ) := hV
    _ ≤ (765241801:ℝ)/1000000000000000 := hle

example : Real.log ((1309949:ℝ)/(1309948:ℝ)) ≤ (763388791:ℝ)/1000000000000000 := by
  have hq : (1309949:ℝ)/(1309948:ℝ) = 1 + (1:ℝ)/(1309948:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1309948:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1309948:ℝ))^(k+1) / (k+1)) = (5147889323191:ℝ)/(6743469897079738176:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5147889323191:ℝ)/(6743469897079738176:ℝ) ≤ (763388791:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1309949:ℝ)/(1309948:ℝ))
      = Real.log (1 + (1:ℝ)/(1309948:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1309948:ℝ))^(k+1) / (k+1) := hL
    _ = (5147889323191:ℝ)/(6743469897079738176:ℝ) := hV
    _ ≤ (763388791:ℝ)/1000000000000000 := hle

example : Real.log ((1312777:ℝ)/(1312776:ℝ)) ≤ (761744289:ℝ)/1000000000000000 := by
  have hq : (1312777:ℝ)/(1312776:ℝ) = 1 + (1:ℝ)/(1312776:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1312776:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1312776:ℝ))^(k+1) / (k+1)) = (5170140509365:ℝ)/(6787238962392073728:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5170140509365:ℝ)/(6787238962392073728:ℝ) ≤ (761744289:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1312777:ℝ)/(1312776:ℝ))
      = Real.log (1 + (1:ℝ)/(1312776:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1312776:ℝ))^(k+1) / (k+1) := hL
    _ = (5170140509365:ℝ)/(6787238962392073728:ℝ) := hV
    _ ≤ (761744289:ℝ)/1000000000000000 := hle

example : Real.log ((1315949:ℝ)/(1315948:ℝ)) ≤ (759908159:ℝ)/1000000000000000 := by
  have hq : (1315949:ℝ)/(1315948:ℝ) = 1 + (1:ℝ)/(1315948:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1315948:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1315948:ℝ))^(k+1) / (k+1)) = (5195155442191:ℝ)/(6836557011417754176:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5195155442191:ℝ)/(6836557011417754176:ℝ) ≤ (759908159:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1315949:ℝ)/(1315948:ℝ))
      = Real.log (1 + (1:ℝ)/(1315948:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1315948:ℝ))^(k+1) / (k+1) := hL
    _ = (5195155442191:ℝ)/(6836557011417754176:ℝ) := hV
    _ ≤ (759908159:ℝ)/1000000000000000 := hle

example : Real.log ((1318963:ℝ)/(1318962:ℝ)) ≤ (758171671:ℝ)/1000000000000000 := by
  have hq : (1318963:ℝ)/(1318962:ℝ) = 1 + (1:ℝ)/(1318962:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1318962:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1318962:ℝ))^(k+1) / (k+1)) = (2609490146945:ℝ)/(3441819647939779692:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2609490146945:ℝ)/(3441819647939779692:ℝ) ≤ (758171671:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1318963:ℝ)/(1318962:ℝ))
      = Real.log (1 + (1:ℝ)/(1318962:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1318962:ℝ))^(k+1) / (k+1) := hL
    _ = (2609490146945:ℝ)/(3441819647939779692:ℝ) := hV
    _ ≤ (758171671:ℝ)/1000000000000000 := hle

example : Real.log ((1322143:ℝ)/(1322142:ℝ)) ≤ (756348126:ℝ)/1000000000000000 := by
  have hq : (1322143:ℝ)/(1322142:ℝ) = 1 + (1:ℝ)/(1322142:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1322142:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1322142:ℝ))^(k+1) / (k+1)) = (655522052660:ℝ)/(866693565508982733:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (655522052660:ℝ)/(866693565508982733:ℝ) ≤ (756348126:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1322143:ℝ)/(1322142:ℝ))
      = Real.log (1 + (1:ℝ)/(1322142:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1322142:ℝ))^(k+1) / (k+1) := hL
    _ = (655522052660:ℝ)/(866693565508982733:ℝ) := hV
    _ ≤ (756348126:ℝ)/1000000000000000 := hle

example : Real.log ((1325047:ℝ)/(1325046:ℝ)) ≤ (754690497:ℝ)/1000000000000000 := by
  have hq : (1325047:ℝ)/(1325046:ℝ) = 1 + (1:ℝ)/(1325046:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1325046:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1325046:ℝ))^(k+1) / (k+1)) = (1316809679695:ℝ)/(1744834057245898002:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1316809679695:ℝ)/(1744834057245898002:ℝ) ≤ (754690497:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1325047:ℝ)/(1325046:ℝ))
      = Real.log (1 + (1:ℝ)/(1325046:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1325046:ℝ))^(k+1) / (k+1) := hL
    _ = (1316809679695:ℝ)/(1744834057245898002:ℝ) := hV
    _ ≤ (754690497:ℝ)/1000000000000000 := hle

example : Real.log ((1328207:ℝ)/(1328206:ℝ)) ≤ (752894977:ℝ)/1000000000000000 := by
  have hq : (1328207:ℝ)/(1328206:ℝ) = 1 + (1:ℝ)/(1328206:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1328206:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1328206:ℝ))^(k+1) / (k+1)) = (661548942875:ℝ)/(878673605994662181:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (661548942875:ℝ)/(878673605994662181:ℝ) ≤ (752894977:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1328207:ℝ)/(1328206:ℝ))
      = Real.log (1 + (1:ℝ)/(1328206:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1328206:ℝ))^(k+1) / (k+1) := hL
    _ = (661548942875:ℝ)/(878673605994662181:ℝ) := hV
    _ ≤ (752894977:ℝ)/1000000000000000 := hle

example : Real.log ((1331299:ℝ)/(1331298:ℝ)) ≤ (751146345:ℝ)/1000000000000000 := by
  have hq : (1331299:ℝ)/(1331298:ℝ) = 1 + (1:ℝ)/(1331298:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1331298:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1331298:ℝ))^(k+1) / (k+1)) = (2658530548733:ℝ)/(3539297731732253388:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2658530548733:ℝ)/(3539297731732253388:ℝ) ≤ (751146345:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1331299:ℝ)/(1331298:ℝ))
      = Real.log (1 + (1:ℝ)/(1331298:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1331298:ℝ))^(k+1) / (k+1) := hL
    _ = (2658530548733:ℝ)/(3539297731732253388:ℝ) := hV
    _ ≤ (751146345:ℝ)/1000000000000000 := hle

example : Real.log ((1334357:ℝ)/(1334356:ℝ)) ≤ (749424912:ℝ)/1000000000000000 := by
  have hq : (1334357:ℝ)/(1334356:ℝ) = 1 + (1:ℝ)/(1334356:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1334356:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1334356:ℝ))^(k+1) / (k+1)) = (5341515802675:ℝ)/(7127486331151770048:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5341515802675:ℝ)/(7127486331151770048:ℝ) ≤ (749424912:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1334357:ℝ)/(1334356:ℝ))
      = Real.log (1 + (1:ℝ)/(1334356:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1334356:ℝ))^(k+1) / (k+1) := hL
    _ = (5341515802675:ℝ)/(7127486331151770048:ℝ) := hV
    _ ≤ (749424912:ℝ)/1000000000000000 := hle

example : Real.log ((1337377:ℝ)/(1337376:ℝ)) ≤ (747732596:ℝ)/1000000000000000 := by
  have hq : (1337377:ℝ)/(1337376:ℝ) = 1 + (1:ℝ)/(1337376:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1337376:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1337376:ℝ))^(k+1) / (k+1)) = (5365721690065:ℝ)/(7175990093832880128:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5365721690065:ℝ)/(7175990093832880128:ℝ) ≤ (747732596:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1337377:ℝ)/(1337376:ℝ))
      = Real.log (1 + (1:ℝ)/(1337376:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1337376:ℝ))^(k+1) / (k+1) := hL
    _ = (5365721690065:ℝ)/(7175990093832880128:ℝ) := hV
    _ ≤ (747732596:ℝ)/1000000000000000 := hle

example : Real.log ((1340489:ℝ)/(1340488:ℝ)) ≤ (745996703:ℝ)/1000000000000000 := by
  have hq : (1340489:ℝ)/(1340488:ℝ) = 1 + (1:ℝ)/(1340488:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1340488:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1340488:ℝ))^(k+1) / (k+1)) = (5390722223701:ℝ)/(7226201147565282816:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5390722223701:ℝ)/(7226201147565282816:ℝ) ≤ (745996703:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1340489:ℝ)/(1340488:ℝ))
      = Real.log (1 + (1:ℝ)/(1340488:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1340488:ℝ))^(k+1) / (k+1) := hL
    _ = (5390722223701:ℝ)/(7226201147565282816:ℝ) := hV
    _ ≤ (745996703:ℝ)/1000000000000000 := hle

example : Real.log ((1343333:ℝ)/(1343332:ℝ)) ≤ (744417337:ℝ)/1000000000000000 := by
  have hq : (1343333:ℝ)/(1343332:ℝ) = 1 + (1:ℝ)/(1343332:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1343332:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1343332:ℝ))^(k+1) / (k+1)) = (5413620571675:ℝ)/(7272292456599271104:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5413620571675:ℝ)/(7272292456599271104:ℝ) ≤ (744417337:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1343333:ℝ)/(1343332:ℝ))
      = Real.log (1 + (1:ℝ)/(1343332:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1343332:ℝ))^(k+1) / (k+1) := hL
    _ = (5413620571675:ℝ)/(7272292456599271104:ℝ) := hV
    _ ≤ (744417337:ℝ)/1000000000000000 := hle

example : Real.log ((1346377:ℝ)/(1346376:ℝ)) ≤ (742734296:ℝ)/1000000000000000 := by
  have hq : (1346377:ℝ)/(1346376:ℝ) = 1 + (1:ℝ)/(1346376:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1346376:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1346376:ℝ))^(k+1) / (k+1)) = (5438182980565:ℝ)/(7321841767732336128:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5438182980565:ℝ)/(7321841767732336128:ℝ) ≤ (742734296:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1346377:ℝ)/(1346376:ℝ))
      = Real.log (1 + (1:ℝ)/(1346376:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1346376:ℝ))^(k+1) / (k+1) := hL
    _ = (5438182980565:ℝ)/(7321841767732336128:ℝ) := hV
    _ ≤ (742734296:ℝ)/1000000000000000 := hle

example : Real.log ((1349473:ℝ)/(1349472:ℝ)) ≤ (741030293:ℝ)/1000000000000000 := by
  have hq : (1349473:ℝ)/(1349472:ℝ) = 1 + (1:ℝ)/(1349472:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1349472:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1349472:ℝ))^(k+1) / (k+1)) = (5463222012145:ℝ)/(7372467866784006144:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5463222012145:ℝ)/(7372467866784006144:ℝ) ≤ (741030293:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1349473:ℝ)/(1349472:ℝ))
      = Real.log (1 + (1:ℝ)/(1349472:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1349472:ℝ))^(k+1) / (k+1) := hL
    _ = (5463222012145:ℝ)/(7372467866784006144:ℝ) := hV
    _ ≤ (741030293:ℝ)/1000000000000000 := hle

example : Real.log ((1352443:ℝ)/(1352442:ℝ)) ≤ (739402971:ℝ)/1000000000000000 := by
  have hq : (1352443:ℝ)/(1352442:ℝ) = 1 + (1:ℝ)/(1352442:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1352442:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1352442:ℝ))^(k+1) / (k+1)) = (2743648030715:ℝ)/(3710626201780102332:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2743648030715:ℝ)/(3710626201780102332:ℝ) ≤ (739402971:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1352443:ℝ)/(1352442:ℝ))
      = Real.log (1 + (1:ℝ)/(1352442:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1352442:ℝ))^(k+1) / (k+1) := hL
    _ = (2743648030715:ℝ)/(3710626201780102332:ℝ) := hV
    _ ≤ (739402971:ℝ)/1000000000000000 := hle

example : Real.log ((1355503:ℝ)/(1355502:ℝ)) ≤ (737733794:ℝ)/1000000000000000 := by
  have hq : (1355503:ℝ)/(1355502:ℝ) = 1 + (1:ℝ)/(1355502:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1355502:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1355502:ℝ))^(k+1) / (k+1)) = (689019372845:ℝ)/(933967482439787253:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (689019372845:ℝ)/(933967482439787253:ℝ) ≤ (737733794:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1355503:ℝ)/(1355502:ℝ))
      = Real.log (1 + (1:ℝ)/(1355502:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1355502:ℝ))^(k+1) / (k+1) := hL
    _ = (689019372845:ℝ)/(933967482439787253:ℝ) := hV
    _ ≤ (737733794:ℝ)/1000000000000000 := hle

example : Real.log ((1358387:ℝ)/(1358386:ℝ)) ≤ (736167506:ℝ)/1000000000000000 := by
  have hq : (1358387:ℝ)/(1358386:ℝ) = 1 + (1:ℝ)/(1358386:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1358386:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1358386:ℝ))^(k+1) / (k+1)) = (2767817768705:ℝ)/(3759766291468824684:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2767817768705:ℝ)/(3759766291468824684:ℝ) ≤ (736167506:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1358387:ℝ)/(1358386:ℝ))
      = Real.log (1 + (1:ℝ)/(1358386:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1358386:ℝ))^(k+1) / (k+1) := hL
    _ = (2767817768705:ℝ)/(3759766291468824684:ℝ) := hV
    _ ≤ (736167506:ℝ)/1000000000000000 := hle

example : Real.log ((1361387:ℝ)/(1361386:ℝ)) ≤ (734545261:ℝ)/1000000000000000 := by
  have hq : (1361387:ℝ)/(1361386:ℝ) = 1 + (1:ℝ)/(1361386:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1361386:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1361386:ℝ))^(k+1) / (k+1)) = (2780056740455:ℝ)/(3784731715689270684:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2780056740455:ℝ)/(3784731715689270684:ℝ) ≤ (734545261:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1361387:ℝ)/(1361386:ℝ))
      = Real.log (1 + (1:ℝ)/(1361386:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1361386:ℝ))^(k+1) / (k+1) := hL
    _ = (2780056740455:ℝ)/(3784731715689270684:ℝ) := hV
    _ ≤ (734545261:ℝ)/1000000000000000 := hle

example : Real.log ((1364417:ℝ)/(1364416:ℝ)) ≤ (732914035:ℝ)/1000000000000000 := by
  have hq : (1364417:ℝ)/(1364416:ℝ) = 1 + (1:ℝ)/(1364416:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1364416:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1364416:ℝ))^(k+1) / (k+1)) = (5584891016545:ℝ)/(7620117453675429888:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5584891016545:ℝ)/(7620117453675429888:ℝ) ≤ (732914035:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1364417:ℝ)/(1364416:ℝ))
      = Real.log (1 + (1:ℝ)/(1364416:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1364416:ℝ))^(k+1) / (k+1) := hL
    _ = (5584891016545:ℝ)/(7620117453675429888:ℝ) := hV
    _ ≤ (732914035:ℝ)/1000000000000000 := hle

example : Real.log ((1367539:ℝ)/(1367538:ℝ)) ≤ (731240840:ℝ)/1000000000000000 := by
  have hq : (1367539:ℝ)/(1367538:ℝ) = 1 + (1:ℝ)/(1367538:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1367538:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1367538:ℝ))^(k+1) / (k+1)) = (2805239246513:ℝ)/(3836272671317347308:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2805239246513:ℝ)/(3836272671317347308:ℝ) ≤ (731240840:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1367539:ℝ)/(1367538:ℝ))
      = Real.log (1 + (1:ℝ)/(1367538:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1367538:ℝ))^(k+1) / (k+1) := hL
    _ = (2805239246513:ℝ)/(3836272671317347308:ℝ) := hV
    _ ≤ (731240840:ℝ)/1000000000000000 := hle

example : Real.log ((1370503:ℝ)/(1370502:ℝ)) ≤ (729659378:ℝ)/1000000000000000 := by
  have hq : (1370503:ℝ)/(1370502:ℝ) = 1 + (1:ℝ)/(1370502:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1370502:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1370502:ℝ))^(k+1) / (k+1)) = (1408706285065:ℝ)/(1930635485447209506:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1408706285065:ℝ)/(1930635485447209506:ℝ) ≤ (729659378:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1370503:ℝ)/(1370502:ℝ))
      = Real.log (1 + (1:ℝ)/(1370502:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1370502:ℝ))^(k+1) / (k+1) := hL
    _ = (1408706285065:ℝ)/(1930635485447209506:ℝ) := hV
    _ ≤ (729659378:ℝ)/1000000000000000 := hle

example : Real.log ((1373789:ℝ)/(1373788:ℝ)) ≤ (727914087:ℝ)/1000000000000000 := by
  have hq : (1373789:ℝ)/(1373788:ℝ) = 1 + (1:ℝ)/(1373788:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1373788:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1373788:ℝ))^(k+1) / (k+1)) = (5661878346151:ℝ)/(7778223360340919616:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5661878346151:ℝ)/(7778223360340919616:ℝ) ≤ (727914087:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1373789:ℝ)/(1373788:ℝ))
      = Real.log (1 + (1:ℝ)/(1373788:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1373788:ℝ))^(k+1) / (k+1) := hL
    _ = (5661878346151:ℝ)/(7778223360340919616:ℝ) := hV
    _ ≤ (727914087:ℝ)/1000000000000000 := hle

example : Real.log ((1376729:ℝ)/(1376728:ℝ)) ≤ (726359629:ℝ)/1000000000000000 := by
  have hq : (1376729:ℝ)/(1376728:ℝ) = 1 + (1:ℝ)/(1376728:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1376728:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1376728:ℝ))^(k+1) / (k+1)) = (5686137892861:ℝ)/(7828268092031341056:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5686137892861:ℝ)/(7828268092031341056:ℝ) ≤ (726359629:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1376729:ℝ)/(1376728:ℝ))
      = Real.log (1 + (1:ℝ)/(1376728:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1376728:ℝ))^(k+1) / (k+1) := hL
    _ = (5686137892861:ℝ)/(7828268092031341056:ℝ) := hV
    _ ≤ (726359629:ℝ)/1000000000000000 := hle

example : Real.log ((1379579:ℝ)/(1379578:ℝ)) ≤ (724859080:ℝ)/1000000000000000 := by
  have hq : (1379579:ℝ)/(1379578:ℝ) = 1 + (1:ℝ)/(1379578:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1379578:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1379578:ℝ))^(k+1) / (k+1)) = (2854852152443:ℝ)/(3938492650188912828:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2854852152443:ℝ)/(3938492650188912828:ℝ) ≤ (724859080:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1379579:ℝ)/(1379578:ℝ))
      = Real.log (1 + (1:ℝ)/(1379578:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1379578:ℝ))^(k+1) / (k+1) := hL
    _ = (2854852152443:ℝ)/(3938492650188912828:ℝ) := hV
    _ ≤ (724859080:ℝ)/1000000000000000 := hle

example : Real.log ((1382309:ℝ)/(1382308:ℝ)) ≤ (723427514:ℝ)/1000000000000000 := by
  have hq : (1382309:ℝ)/(1382308:ℝ) = 1 + (1:ℝ)/(1382308:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1382308:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1382308:ℝ))^(k+1) / (k+1)) = (5732324147131:ℝ)/(7923840393334086336:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5732324147131:ℝ)/(7923840393334086336:ℝ) ≤ (723427514:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1382309:ℝ)/(1382308:ℝ))
      = Real.log (1 + (1:ℝ)/(1382308:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1382308:ℝ))^(k+1) / (k+1) := hL
    _ = (5732324147131:ℝ)/(7923840393334086336:ℝ) := hV
    _ ≤ (723427514:ℝ)/1000000000000000 := hle

example : Real.log ((1385479:ℝ)/(1385478:ℝ)) ≤ (721772299:ℝ)/1000000000000000 := by
  have hq : (1385479:ℝ)/(1385478:ℝ) = 1 + (1:ℝ)/(1385478:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1385478:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1385478:ℝ))^(k+1) / (k+1)) = (1439661446809:ℝ)/(1994619981832676514:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1439661446809:ℝ)/(1994619981832676514:ℝ) ≤ (721772299:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1385479:ℝ)/(1385478:ℝ))
      = Real.log (1 + (1:ℝ)/(1385478:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1385478:ℝ))^(k+1) / (k+1) := hL
    _ = (1439661446809:ℝ)/(1994619981832676514:ℝ) := hV
    _ ≤ (721772299:ℝ)/1000000000000000 := hle

example : Real.log ((1388477:ℝ)/(1388476:ℝ)) ≤ (720213847:ℝ)/1000000000000000 := by
  have hq : (1388477:ℝ)/(1388476:ℝ) = 1 + (1:ℝ)/(1388476:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1388476:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1388476:ℝ))^(k+1) / (k+1)) = (5783594725015:ℝ)/(8030385361206942528:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5783594725015:ℝ)/(8030385361206942528:ℝ) ≤ (720213847:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1388477:ℝ)/(1388476:ℝ))
      = Real.log (1 + (1:ℝ)/(1388476:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1388476:ℝ))^(k+1) / (k+1) := hL
    _ = (5783594725015:ℝ)/(8030385361206942528:ℝ) := hV
    _ ≤ (720213847:ℝ)/1000000000000000 := hle

example : Real.log ((1391479:ℝ)/(1391478:ℝ)) ≤ (718660045:ℝ)/1000000000000000 := by
  have hq : (1391479:ℝ)/(1391478:ℝ) = 1 + (1:ℝ)/(1391478:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1391478:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1391478:ℝ))^(k+1) / (k+1)) = (1452157746559:ℝ)/(2020646282945210514:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1452157746559:ℝ)/(2020646282945210514:ℝ) ≤ (718660045:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1391479:ℝ)/(1391478:ℝ))
      = Real.log (1 + (1:ℝ)/(1391478:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1391478:ℝ))^(k+1) / (k+1) := hL
    _ = (1452157746559:ℝ)/(2020646282945210514:ℝ) := hV
    _ ≤ (718660045:ℝ)/1000000000000000 := hle

example : Real.log ((1394539:ℝ)/(1394538:ℝ)) ≤ (717083108:ℝ)/1000000000000000 := by
  have hq : (1394539:ℝ)/(1394538:ℝ) = 1 + (1:ℝ)/(1394538:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1394538:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1394538:ℝ))^(k+1) / (k+1)) = (2917103304263:ℝ)/(4068012866271793308:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2917103304263:ℝ)/(4068012866271793308:ℝ) ≤ (717083108:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1394539:ℝ)/(1394538:ℝ))
      = Real.log (1 + (1:ℝ)/(1394538:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1394538:ℝ))^(k+1) / (k+1) := hL
    _ = (2917103304263:ℝ)/(4068012866271793308:ℝ) := hV
    _ ≤ (717083108:ℝ)/1000000000000000 := hle

example : Real.log ((1397153:ℝ)/(1397152:ℝ)) ≤ (715741483:ℝ)/1000000000000000 := by
  have hq : (1397153:ℝ)/(1397152:ℝ) = 1 + (1:ℝ)/(1397152:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1397152:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1397152:ℝ))^(k+1) / (k+1)) = (5856099037585:ℝ)/(8181863410609127424:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5856099037585:ℝ)/(8181863410609127424:ℝ) ≤ (715741483:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1397153:ℝ)/(1397152:ℝ))
      = Real.log (1 + (1:ℝ)/(1397152:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1397152:ℝ))^(k+1) / (k+1) := hL
    _ = (5856099037585:ℝ)/(8181863410609127424:ℝ) := hV
    _ ≤ (715741483:ℝ)/1000000000000000 := hle

example : Real.log ((1399847:ℝ)/(1399846:ℝ)) ≤ (714364041:ℝ)/1000000000000000 := by
  have hq : (1399847:ℝ)/(1399846:ℝ) = 1 + (1:ℝ)/(1399846:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1399846:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1399846:ℝ))^(k+1) / (k+1)) = (1469676092845:ℝ)/(2057320934702660802:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1469676092845:ℝ)/(2057320934702660802:ℝ) ≤ (714364041:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1399847:ℝ)/(1399846:ℝ))
      = Real.log (1 + (1:ℝ)/(1399846:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1399846:ℝ))^(k+1) / (k+1) := hL
    _ = (1469676092845:ℝ)/(2057320934702660802:ℝ) := hV
    _ ≤ (714364041:ℝ)/1000000000000000 := hle

example : Real.log ((1403189:ℝ)/(1403188:ℝ)) ≤ (712662627:ℝ)/1000000000000000 := by
  have hq : (1403189:ℝ)/(1403188:ℝ) = 1 + (1:ℝ)/(1403188:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1403188:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1403188:ℝ))^(k+1) / (k+1)) = (5906807585251:ℝ)/(8288364475336622016:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5906807585251:ℝ)/(8288364475336622016:ℝ) ≤ (712662627:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1403189:ℝ)/(1403188:ℝ))
      = Real.log (1 + (1:ℝ)/(1403188:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1403188:ℝ))^(k+1) / (k+1) := hL
    _ = (5906807585251:ℝ)/(8288364475336622016:ℝ) := hV
    _ ≤ (712662627:ℝ)/1000000000000000 := hle

example : Real.log ((1406479:ℝ)/(1406478:ℝ)) ≤ (710995584:ℝ)/1000000000000000 := by
  have hq : (1406479:ℝ)/(1406478:ℝ) = 1 + (1:ℝ)/(1406478:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1406478:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1406478:ℝ))^(k+1) / (k+1)) = (741817372967:ℝ)/(1043350186004522757:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (741817372967:ℝ)/(1043350186004522757:ℝ) ≤ (710995584:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1406479:ℝ)/(1406478:ℝ))
      = Real.log (1 + (1:ℝ)/(1406478:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1406478:ℝ))^(k+1) / (k+1) := hL
    _ = (741817372967:ℝ)/(1043350186004522757:ℝ) := hV
    _ ≤ (710995584:ℝ)/1000000000000000 := hle

example : Real.log ((1409467:ℝ)/(1409466:ℝ)) ≤ (709488308:ℝ)/1000000000000000 := by
  have hq : (1409467:ℝ)/(1409466:ℝ) = 1 + (1:ℝ)/(1409466:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1409466:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1409466:ℝ))^(k+1) / (k+1)) = (2979890550635:ℝ)/(4200055904786410044:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2979890550635:ℝ)/(4200055904786410044:ℝ) ≤ (709488308:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1409467:ℝ)/(1409466:ℝ))
      = Real.log (1 + (1:ℝ)/(1409466:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1409466:ℝ))^(k+1) / (k+1) := hL
    _ = (2979890550635:ℝ)/(4200055904786410044:ℝ) := hV
    _ ≤ (709488308:ℝ)/1000000000000000 := hle

example : Real.log ((1412287:ℝ)/(1412286:ℝ)) ≤ (708071629:ℝ)/1000000000000000 := by
  have hq : (1412287:ℝ)/(1412286:ℝ) = 1 + (1:ℝ)/(1412286:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1412286:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1412286:ℝ))^(k+1) / (k+1)) = (747956639870:ℝ)/(1056329065073718621:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (747956639870:ℝ)/(1056329065073718621:ℝ) ≤ (708071629:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1412287:ℝ)/(1412286:ℝ))
      = Real.log (1 + (1:ℝ)/(1412286:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1412286:ℝ))^(k+1) / (k+1) := hL
    _ = (747956639870:ℝ)/(1056329065073718621:ℝ) := hV
    _ ≤ (708071629:ℝ)/1000000000000000 := hle

example : Real.log ((1415753:ℝ)/(1415752:ℝ)) ≤ (706338150:ℝ)/1000000000000000 := by
  have hq : (1415753:ℝ)/(1415752:ℝ) = 1 + (1:ℝ)/(1415752:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1415752:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1415752:ℝ))^(k+1) / (k+1)) = (6013059052885:ℝ)/(8513003386769217024:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6013059052885:ℝ)/(8513003386769217024:ℝ) ≤ (706338150:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1415753:ℝ)/(1415752:ℝ))
      = Real.log (1 + (1:ℝ)/(1415752:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1415752:ℝ))^(k+1) / (k+1) := hL
    _ = (6013059052885:ℝ)/(8513003386769217024:ℝ) := hV
    _ ≤ (706338150:ℝ)/1000000000000000 := hle

example : Real.log ((1418983:ℝ)/(1418982:ℝ)) ≤ (704730328:ℝ)/1000000000000000 := by
  have hq : (1418983:ℝ)/(1418982:ℝ) = 1 + (1:ℝ)/(1418982:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1418982:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1418982:ℝ))^(k+1) / (k+1)) = (1510131905125:ℝ)/(2142850746063946626:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1510131905125:ℝ)/(2142850746063946626:ℝ) ≤ (704730328:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1418983:ℝ)/(1418982:ℝ))
      = Real.log (1 + (1:ℝ)/(1418982:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1418982:ℝ))^(k+1) / (k+1) := hL
    _ = (1510131905125:ℝ)/(2142850746063946626:ℝ) := hV
    _ ≤ (704730328:ℝ)/1000000000000000 := hle

example : Real.log ((1422013:ℝ)/(1422012:ℝ)) ≤ (703228700:ℝ)/1000000000000000 := by
  have hq : (1422013:ℝ)/(1422012:ℝ) = 1 + (1:ℝ)/(1422012:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1422012:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1422012:ℝ))^(k+1) / (k+1)) = (6066352251415:ℝ)/(8626428730914917184:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6066352251415:ℝ)/(8626428730914917184:ℝ) ≤ (703228700:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1422013:ℝ)/(1422012:ℝ))
      = Real.log (1 + (1:ℝ)/(1422012:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1422012:ℝ))^(k+1) / (k+1) := hL
    _ = (6066352251415:ℝ)/(8626428730914917184:ℝ) := hV
    _ ≤ (703228700:ℝ)/1000000000000000 := hle

example : Real.log ((1425049:ℝ)/(1425048:ℝ)) ≤ (701730504:ℝ)/1000000000000000 := by
  have hq : (1425049:ℝ)/(1425048:ℝ) = 1 + (1:ℝ)/(1425048:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1425048:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1425048:ℝ))^(k+1) / (k+1)) = (6092283269341:ℝ)/(8681799134549131776:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6092283269341:ℝ)/(8681799134549131776:ℝ) ≤ (701730504:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1425049:ℝ)/(1425048:ℝ))
      = Real.log (1 + (1:ℝ)/(1425048:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1425048:ℝ))^(k+1) / (k+1) := hL
    _ = (6092283269341:ℝ)/(8681799134549131776:ℝ) := hV
    _ ≤ (701730504:ℝ)/1000000000000000 := hle

example : Real.log ((1428079:ℝ)/(1428078:ℝ)) ≤ (700241620:ℝ)/1000000000000000 := by
  have hq : (1428079:ℝ)/(1428078:ℝ) = 1 + (1:ℝ)/(1428078:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1428078:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1428078:ℝ))^(k+1) / (k+1)) = (764777272517:ℝ)/(1092161980170123957:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (764777272517:ℝ)/(1092161980170123957:ℝ) ≤ (700241620:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1428079:ℝ)/(1428078:ℝ))
      = Real.log (1 + (1:ℝ)/(1428078:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1428078:ℝ))^(k+1) / (k+1) := hL
    _ = (764777272517:ℝ)/(1092161980170123957:ℝ) := hV
    _ ≤ (700241620:ℝ)/1000000000000000 := hle

example : Real.log ((1431139:ℝ)/(1431138:ℝ)) ≤ (698744393:ℝ)/1000000000000000 := by
  have hq : (1431139:ℝ)/(1431138:ℝ) = 1 + (1:ℝ)/(1431138:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1431138:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1431138:ℝ))^(k+1) / (k+1)) = (3072232889213:ℝ)/(4396790768718780108:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3072232889213:ℝ)/(4396790768718780108:ℝ) ≤ (698744393:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1431139:ℝ)/(1431138:ℝ))
      = Real.log (1 + (1:ℝ)/(1431138:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1431138:ℝ))^(k+1) / (k+1) := hL
    _ = (3072232889213:ℝ)/(4396790768718780108:ℝ) := hV
    _ ≤ (698744393:ℝ)/1000000000000000 := hle

example : Real.log ((1434077:ℝ)/(1434076:ℝ)) ≤ (697312871:ℝ)/1000000000000000 := by
  have hq : (1434077:ℝ)/(1434076:ℝ) = 1 + (1:ℝ)/(1434076:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1434076:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1434076:ℝ))^(k+1) / (k+1)) = (6169719770215:ℝ)/(8847850134050372928:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6169719770215:ℝ)/(8847850134050372928:ℝ) ≤ (697312871:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1434077:ℝ)/(1434076:ℝ))
      = Real.log (1 + (1:ℝ)/(1434076:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1434076:ℝ))^(k+1) / (k+1) := hL
    _ = (6169719770215:ℝ)/(8847850134050372928:ℝ) := hV
    _ ≤ (697312871:ℝ)/1000000000000000 := hle

example : Real.log ((1437053:ℝ)/(1437052:ℝ)) ≤ (695868802:ℝ)/1000000000000000 := by
  have hq : (1437053:ℝ)/(1437052:ℝ) = 1 + (1:ℝ)/(1437052:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1437052:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1437052:ℝ))^(k+1) / (k+1)) = (6195353196535:ℝ)/(8903047799463253824:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6195353196535:ℝ)/(8903047799463253824:ℝ) ≤ (695868802:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1437053:ℝ)/(1437052:ℝ))
      = Real.log (1 + (1:ℝ)/(1437052:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1437052:ℝ))^(k+1) / (k+1) := hL
    _ = (6195353196535:ℝ)/(8903047799463253824:ℝ) := hV
    _ ≤ (695868802:ℝ)/1000000000000000 := hle

example : Real.log ((1440037:ℝ)/(1440036:ℝ)) ≤ (694426844:ℝ)/1000000000000000 := by
  have hq : (1440037:ℝ)/(1440036:ℝ) = 1 + (1:ℝ)/(1440036:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1440036:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1440036:ℝ))^(k+1) / (k+1)) = (6221108883835:ℝ)/(8958623863196299968:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6221108883835:ℝ)/(8958623863196299968:ℝ) ≤ (694426844:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1440037:ℝ)/(1440036:ℝ))
      = Real.log (1 + (1:ℝ)/(1440036:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1440036:ℝ))^(k+1) / (k+1) := hL
    _ = (6221108883835:ℝ)/(8958623863196299968:ℝ) := hV
    _ ≤ (694426844:ℝ)/1000000000000000 := hle

example : Real.log ((1443103:ℝ)/(1443102:ℝ)) ≤ (692951472:ℝ)/1000000000000000 := by
  have hq : (1443103:ℝ)/(1443102:ℝ) = 1 + (1:ℝ)/(1443102:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1443102:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1443102:ℝ))^(k+1) / (k+1)) = (780953497820:ℝ)/(1126995945087741453:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (780953497820:ℝ)/(1126995945087741453:ℝ) ≤ (692951472:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1443103:ℝ)/(1443102:ℝ))
      = Real.log (1 + (1:ℝ)/(1443102:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1443102:ℝ))^(k+1) / (k+1) := hL
    _ = (780953497820:ℝ)/(1126995945087741453:ℝ) := hV
    _ ≤ (692951472:ℝ)/1000000000000000 := hle

example : Real.log ((1446059:ℝ)/(1446058:ℝ)) ≤ (691534957:ℝ)/1000000000000000 := by
  have hq : (1446059:ℝ)/(1446058:ℝ) = 1 + (1:ℝ)/(1446058:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1446058:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1446058:ℝ))^(k+1) / (k+1)) = (3136624524503:ℝ)/(4535742554965840668:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3136624524503:ℝ)/(4535742554965840668:ℝ) ≤ (691534957:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1446059:ℝ)/(1446058:ℝ))
      = Real.log (1 + (1:ℝ)/(1446058:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1446058:ℝ))^(k+1) / (k+1) := hL
    _ = (3136624524503:ℝ)/(4535742554965840668:ℝ) := hV
    _ ≤ (691534957:ℝ)/1000000000000000 := hle

example : Real.log ((1449167:ℝ)/(1449166:ℝ)) ≤ (690051835:ℝ)/1000000000000000 := by
  have hq : (1449167:ℝ)/(1449166:ℝ) = 1 + (1:ℝ)/(1449166:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1449166:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1449166:ℝ))^(k+1) / (k+1)) = (787530514115:ℝ)/(1141262838783189861:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (787530514115:ℝ)/(1141262838783189861:ℝ) ≤ (690051835:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1449167:ℝ)/(1449166:ℝ))
      = Real.log (1 + (1:ℝ)/(1449166:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1449166:ℝ))^(k+1) / (k+1) := hL
    _ = (787530514115:ℝ)/(1141262838783189861:ℝ) := hV
    _ ≤ (690051835:ℝ)/1000000000000000 := hle

example : Real.log ((1452149:ℝ)/(1452148:ℝ)) ≤ (688634807:ℝ)/1000000000000000 := by
  have hq : (1452149:ℝ)/(1452148:ℝ) = 1 + (1:ℝ)/(1452148:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1452148:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1452148:ℝ))^(k+1) / (k+1)) = (6326199263491:ℝ)/(9186580771179197376:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6326199263491:ℝ)/(9186580771179197376:ℝ) ≤ (688634807:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1452149:ℝ)/(1452148:ℝ))
      = Real.log (1 + (1:ℝ)/(1452148:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1452148:ℝ))^(k+1) / (k+1) := hL
    _ = (6326199263491:ℝ)/(9186580771179197376:ℝ) := hV
    _ ≤ (688634807:ℝ)/1000000000000000 := hle

example : Real.log ((1455019:ℝ)/(1455018:ℝ)) ≤ (687276486:ℝ)/1000000000000000 := by
  have hq : (1455019:ℝ)/(1455018:ℝ) = 1 + (1:ℝ)/(1455018:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1455018:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1455018:ℝ))^(k+1) / (k+1)) = (3175614979223:ℝ)/(4620578543646398748:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3175614979223:ℝ)/(4620578543646398748:ℝ) ≤ (687276486:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1455019:ℝ)/(1455018:ℝ))
      = Real.log (1 + (1:ℝ)/(1455018:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1455018:ℝ))^(k+1) / (k+1) := hL
    _ = (3175614979223:ℝ)/(4620578543646398748:ℝ) := hV
    _ ≤ (687276486:ℝ)/1000000000000000 := hle

example : Real.log ((1458157:ℝ)/(1458156:ℝ)) ≤ (685797445:ℝ)/1000000000000000 := by
  have hq : (1458157:ℝ)/(1458156:ℝ) = 1 + (1:ℝ)/(1458156:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1458156:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1458156:ℝ))^(k+1) / (k+1)) = (6378654573775:ℝ)/(9301076628004381248:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6378654573775:ℝ)/(9301076628004381248:ℝ) ≤ (685797445:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1458157:ℝ)/(1458156:ℝ))
      = Real.log (1 + (1:ℝ)/(1458156:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1458156:ℝ))^(k+1) / (k+1) := hL
    _ = (6378654573775:ℝ)/(9301076628004381248:ℝ) := hV
    _ ≤ (685797445:ℝ)/1000000000000000 := hle

example : Real.log ((1461403:ℝ)/(1461402:ℝ)) ≤ (684274183:ℝ)/1000000000000000 := by
  have hq : (1461403:ℝ)/(1461402:ℝ) = 1 + (1:ℝ)/(1461402:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1461402:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1461402:ℝ))^(k+1) / (k+1)) = (3203542612355:ℝ)/(4681665182551945212:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3203542612355:ℝ)/(4681665182551945212:ℝ) ≤ (684274183:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1461403:ℝ)/(1461402:ℝ))
      = Real.log (1 + (1:ℝ)/(1461402:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1461402:ℝ))^(k+1) / (k+1) := hL
    _ = (3203542612355:ℝ)/(4681665182551945212:ℝ) := hV
    _ ≤ (684274183:ℝ)/1000000000000000 := hle

example : Real.log ((1464259:ℝ)/(1464258:ℝ)) ≤ (682939523:ℝ)/1000000000000000 := by
  have hq : (1464259:ℝ)/(1464258:ℝ) = 1 + (1:ℝ)/(1464258:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1464258:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1464258:ℝ))^(k+1) / (k+1)) = (3216076137653:ℝ)/(4709166821205392268:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3216076137653:ℝ)/(4709166821205392268:ℝ) ≤ (682939523:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1464259:ℝ)/(1464258:ℝ))
      = Real.log (1 + (1:ℝ)/(1464258:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1464258:ℝ))^(k+1) / (k+1) := hL
    _ = (3216076137653:ℝ)/(4709166821205392268:ℝ) := hV
    _ ≤ (682939523:ℝ)/1000000000000000 := hle

example : Real.log ((1467223:ℝ)/(1467222:ℝ)) ≤ (681559888:ℝ)/1000000000000000 := by
  have hq : (1467223:ℝ)/(1467222:ℝ) = 1 + (1:ℝ)/(1467222:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1467222:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1467222:ℝ))^(k+1) / (k+1)) = (1614554747755:ℝ)/(2368911053387868786:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1614554747755:ℝ)/(2368911053387868786:ℝ) ≤ (681559888:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1467223:ℝ)/(1467222:ℝ))
      = Real.log (1 + (1:ℝ)/(1467222:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1467222:ℝ))^(k+1) / (k+1) := hL
    _ = (1614554747755:ℝ)/(2368911053387868786:ℝ) := hV
    _ ≤ (681559888:ℝ)/1000000000000000 := hle

example : Real.log ((1470493:ℝ)/(1470492:ℝ)) ≤ (680044272:ℝ)/1000000000000000 := by
  have hq : (1470493:ℝ)/(1470492:ℝ) = 1 + (1:ℝ)/(1470492:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1470492:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1470492:ℝ))^(k+1) / (k+1)) = (6487037960455:ℝ)/(9539140668064006464:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6487037960455:ℝ)/(9539140668064006464:ℝ) ≤ (680044272:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1470493:ℝ)/(1470492:ℝ))
      = Real.log (1 + (1:ℝ)/(1470492:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1470492:ℝ))^(k+1) / (k+1) := hL
    _ = (6487037960455:ℝ)/(9539140668064006464:ℝ) := hV
    _ ≤ (680044272:ℝ)/1000000000000000 := hle

example : Real.log ((1473503:ℝ)/(1473502:ℝ)) ≤ (678655111:ℝ)/1000000000000000 := by
  have hq : (1473503:ℝ)/(1473502:ℝ) = 1 + (1:ℝ)/(1473502:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1473502:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1473502:ℝ))^(k+1) / (k+1)) = (814202777720:ℝ)/(1199729828477318253:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (814202777720:ℝ)/(1199729828477318253:ℝ) ≤ (678655111:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1473503:ℝ)/(1473502:ℝ))
      = Real.log (1 + (1:ℝ)/(1473502:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1473502:ℝ))^(k+1) / (k+1) := hL
    _ = (814202777720:ℝ)/(1199729828477318253:ℝ) := hV
    _ ≤ (678655111:ℝ)/1000000000000000 := hle

example : Real.log ((1476799:ℝ)/(1476798:ℝ)) ≤ (677140451:ℝ)/1000000000000000 := by
  have hq : (1476799:ℝ)/(1476798:ℝ) = 1 + (1:ℝ)/(1476798:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1476798:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1476798:ℝ))^(k+1) / (k+1)) = (817849347902:ℝ)/(1207798690207605597:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (817849347902:ℝ)/(1207798690207605597:ℝ) ≤ (677140451:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1476799:ℝ)/(1476798:ℝ))
      = Real.log (1 + (1:ℝ)/(1476798:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1476798:ℝ))^(k+1) / (k+1) := hL
    _ = (817849347902:ℝ)/(1207798690207605597:ℝ) := hV
    _ ≤ (677140451:ℝ)/1000000000000000 := hle

example : Real.log ((1479487:ℝ)/(1479486:ℝ)) ≤ (675910191:ℝ)/1000000000000000 := by
  have hq : (1479487:ℝ)/(1479486:ℝ) = 1 + (1:ℝ)/(1479486:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1479486:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1479486:ℝ))^(k+1) / (k+1)) = (820829281670:ℝ)/(1214405841035416221:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (820829281670:ℝ)/(1214405841035416221:ℝ) ≤ (675910191:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1479487:ℝ)/(1479486:ℝ))
      = Real.log (1 + (1:ℝ)/(1479486:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1479486:ℝ))^(k+1) / (k+1) := hL
    _ = (820829281670:ℝ)/(1214405841035416221:ℝ) := hV
    _ ≤ (675910191:ℝ)/1000000000000000 := hle

example : Real.log ((1482737:ℝ)/(1482736:ℝ)) ≤ (674428668:ℝ)/1000000000000000 := by
  have hq : (1482737:ℝ)/(1482736:ℝ) = 1 + (1:ℝ)/(1482736:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1482736:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1482736:ℝ))^(k+1) / (k+1)) = (6595515912985:ℝ)/(9779412180513312768:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6595515912985:ℝ)/(9779412180513312768:ℝ) ≤ (674428668:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1482737:ℝ)/(1482736:ℝ))
      = Real.log (1 + (1:ℝ)/(1482736:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1482736:ℝ))^(k+1) / (k+1) := hL
    _ = (6595515912985:ℝ)/(9779412180513312768:ℝ) := hV
    _ ≤ (674428668:ℝ)/1000000000000000 := hle

example : Real.log ((1485683:ℝ)/(1485682:ℝ)) ≤ (673091325:ℝ)/1000000000000000 := by
  have hq : (1485683:ℝ)/(1485682:ℝ) = 1 + (1:ℝ)/(1485682:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1485682:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1485682:ℝ))^(k+1) / (k+1)) = (3310875393425:ℝ)/(4918909631691951852:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3310875393425:ℝ)/(4918909631691951852:ℝ) ≤ (673091325:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1485683:ℝ)/(1485682:ℝ))
      = Real.log (1 + (1:ℝ)/(1485682:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1485682:ℝ))^(k+1) / (k+1) := hL
    _ = (3310875393425:ℝ)/(4918909631691951852:ℝ) := hV
    _ ≤ (673091325:ℝ)/1000000000000000 := hle

example : Real.log ((1488797:ℝ)/(1488796:ℝ)) ≤ (671683472:ℝ)/1000000000000000 := by
  have hq : (1488797:ℝ)/(1488796:ℝ) = 1 + (1:ℝ)/(1488796:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1488796:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1488796:ℝ))^(k+1) / (k+1)) = (6649538355655:ℝ)/(9899809430514547008:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6649538355655:ℝ)/(9899809430514547008:ℝ) ≤ (671683472:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1488797:ℝ)/(1488796:ℝ))
      = Real.log (1 + (1:ℝ)/(1488796:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1488796:ℝ))^(k+1) / (k+1) := hL
    _ = (6649538355655:ℝ)/(9899809430514547008:ℝ) := hV
    _ ≤ (671683472:ℝ)/1000000000000000 := hle

example : Real.log ((1491667:ℝ)/(1491666:ℝ)) ≤ (670391138:ℝ)/1000000000000000 := by
  have hq : (1491667:ℝ)/(1491666:ℝ) = 1 + (1:ℝ)/(1491666:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1491666:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1491666:ℝ))^(k+1) / (k+1)) = (3337600064585:ℝ)/(4978586206739094444:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3337600064585:ℝ)/(4978586206739094444:ℝ) ≤ (670391138:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1491667:ℝ)/(1491666:ℝ))
      = Real.log (1 + (1:ℝ)/(1491666:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1491666:ℝ))^(k+1) / (k+1) := hL
    _ = (3337600064585:ℝ)/(4978586206739094444:ℝ) := hV
    _ ≤ (670391138:ℝ)/1000000000000000 := hle

example : Real.log ((1494557:ℝ)/(1494556:ℝ)) ≤ (669094813:ℝ)/1000000000000000 := by
  have hq : (1494557:ℝ)/(1494556:ℝ) = 1 + (1:ℝ)/(1494556:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1494556:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1494556:ℝ))^(k+1) / (k+1)) = (6701090669575:ℝ)/(10015158617302294848:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6701090669575:ℝ)/(10015158617302294848:ℝ) ≤ (669094813:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1494557:ℝ)/(1494556:ℝ))
      = Real.log (1 + (1:ℝ)/(1494556:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1494556:ℝ))^(k+1) / (k+1) := hL
    _ = (6701090669575:ℝ)/(10015158617302294848:ℝ) := hV
    _ ≤ (669094813:ℝ)/1000000000000000 := hle

example : Real.log ((1497619:ℝ)/(1497618:ℝ)) ≤ (667726796:ℝ)/1000000000000000 := by
  have hq : (1497619:ℝ)/(1497618:ℝ) = 1 + (1:ℝ)/(1497618:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1497618:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1497618:ℝ))^(k+1) / (k+1)) = (3364288387673:ℝ)/(5038420528714069548:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3364288387673:ℝ)/(5038420528714069548:ℝ) ≤ (667726796:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1497619:ℝ)/(1497618:ℝ))
      = Real.log (1 + (1:ℝ)/(1497618:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1497618:ℝ))^(k+1) / (k+1) := hL
    _ = (3364288387673:ℝ)/(5038420528714069548:ℝ) := hV
    _ ≤ (667726796:ℝ)/1000000000000000 := hle

example : Real.log ((1500833:ℝ)/(1500832:ℝ)) ≤ (666296873:ℝ)/1000000000000000 := by
  have hq : (1500833:ℝ)/(1500832:ℝ) = 1 + (1:ℝ)/(1500832:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1500832:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1500832:ℝ))^(k+1) / (k+1)) = (6757487825425:ℝ)/(10141857346751791104:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6757487825425:ℝ)/(10141857346751791104:ℝ) ≤ (666296873:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1500833:ℝ)/(1500832:ℝ))
      = Real.log (1 + (1:ℝ)/(1500832:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1500832:ℝ))^(k+1) / (k+1) := hL
    _ = (6757487825425:ℝ)/(10141857346751791104:ℝ) := hV
    _ ≤ (666296873:ℝ)/1000000000000000 := hle

example : Real.log ((1503899:ℝ)/(1503898:ℝ)) ≤ (664938493:ℝ)/1000000000000000 := by
  have hq : (1503899:ℝ)/(1503898:ℝ) = 1 + (1:ℝ)/(1503898:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1503898:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1503898:ℝ))^(k+1) / (k+1)) = (3392562663683:ℝ)/(5102069901068680188:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3392562663683:ℝ)/(5102069901068680188:ℝ) ≤ (664938493:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1503899:ℝ)/(1503898:ℝ))
      = Real.log (1 + (1:ℝ)/(1503898:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1503898:ℝ))^(k+1) / (k+1) := hL
    _ = (3392562663683:ℝ)/(5102069901068680188:ℝ) := hV
    _ ≤ (664938493:ℝ)/1000000000000000 := hle

example : Real.log ((1506689:ℝ)/(1506688:ℝ)) ≤ (663707198:ℝ)/1000000000000000 := by
  have hq : (1506689:ℝ)/(1506688:ℝ) = 1 + (1:ℝ)/(1506688:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1506688:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1506688:ℝ))^(k+1) / (k+1)) = (6810323928001:ℝ)/(10261036743593558016:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6810323928001:ℝ)/(10261036743593558016:ℝ) ≤ (663707198:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1506689:ℝ)/(1506688:ℝ))
      = Real.log (1 + (1:ℝ)/(1506688:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1506688:ℝ))^(k+1) / (k+1) := hL
    _ = (6810323928001:ℝ)/(10261036743593558016:ℝ) := hV
    _ ≤ (663707198:ℝ)/1000000000000000 := hle

example : Real.log ((1509737:ℝ)/(1509736:ℝ)) ≤ (662367242:ℝ)/1000000000000000 := by
  have hq : (1509737:ℝ)/(1509736:ℝ) = 1 + (1:ℝ)/(1509736:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1509736:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1509736:ℝ))^(k+1) / (k+1)) = (6837906104485:ℝ)/(10323436429513440768:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6837906104485:ℝ)/(10323436429513440768:ℝ) ≤ (662367242:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1509737:ℝ)/(1509736:ℝ))
      = Real.log (1 + (1:ℝ)/(1509736:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1509736:ℝ))^(k+1) / (k+1) := hL
    _ = (6837906104485:ℝ)/(10323436429513440768:ℝ) := hV
    _ ≤ (662367242:ℝ)/1000000000000000 := hle

example : Real.log ((1512629:ℝ)/(1512628:ℝ)) ≤ (661100860:ℝ)/1000000000000000 := by
  have hq : (1512629:ℝ)/(1512628:ℝ) = 1 + (1:ℝ)/(1512628:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1512628:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1512628:ℝ))^(k+1) / (k+1)) = (6864128130211:ℝ)/(10382875837408491456:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6864128130211:ℝ)/(10382875837408491456:ℝ) ≤ (661100860:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1512629:ℝ)/(1512628:ℝ))
      = Real.log (1 + (1:ℝ)/(1512628:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1512628:ℝ))^(k+1) / (k+1) := hL
    _ = (6864128130211:ℝ)/(10382875837408491456:ℝ) := hV
    _ ≤ (661100860:ℝ)/1000000000000000 := hle

example : Real.log ((1515823:ℝ)/(1515822:ℝ)) ≤ (659707850:ℝ)/1000000000000000 := by
  have hq : (1515823:ℝ)/(1515822:ℝ) = 1 + (1:ℝ)/(1515822:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1515822:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1515822:ℝ))^(k+1) / (k+1)) = (861643341665:ℝ)/(1306098364270947093:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (861643341665:ℝ)/(1306098364270947093:ℝ) ≤ (659707850:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1515823:ℝ)/(1515822:ℝ))
      = Real.log (1 + (1:ℝ)/(1515822:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1515822:ℝ))^(k+1) / (k+1) := hL
    _ = (861643341665:ℝ)/(1306098364270947093:ℝ) := hV
    _ ≤ (659707850:ℝ)/1000000000000000 := hle

example : Real.log ((1518799:ℝ)/(1518798:ℝ)) ≤ (658415190:ℝ)/1000000000000000 := by
  have hq : (1518799:ℝ)/(1518798:ℝ) = 1 + (1:ℝ)/(1518798:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1518798:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1518798:ℝ))^(k+1) / (k+1)) = (865029977027:ℝ)/(1313806231563594597:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (865029977027:ℝ)/(1313806231563594597:ℝ) ≤ (658415190:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1518799:ℝ)/(1518798:ℝ))
      = Real.log (1 + (1:ℝ)/(1518798:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1518798:ℝ))^(k+1) / (k+1) := hL
    _ = (865029977027:ℝ)/(1313806231563594597:ℝ) := hV
    _ ≤ (658415190:ℝ)/1000000000000000 := hle

example : Real.log ((1522049:ℝ)/(1522048:ℝ)) ≤ (657009289:ℝ)/1000000000000000 := by
  have hq : (1522049:ℝ)/(1522048:ℝ) = 1 + (1:ℝ)/(1522048:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1522048:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1522048:ℝ))^(k+1) / (k+1)) = (6949888059841:ℝ)/(10578066696648523776:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6949888059841:ℝ)/(10578066696648523776:ℝ) ≤ (657009289:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1522049:ℝ)/(1522048:ℝ))
      = Real.log (1 + (1:ℝ)/(1522048:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1522048:ℝ))^(k+1) / (k+1) := hL
    _ = (6949888059841:ℝ)/(10578066696648523776:ℝ) := hV
    _ ≤ (657009289:ℝ)/1000000000000000 := hle

example : Real.log ((1525093:ℝ)/(1525092:ℝ)) ≤ (655697935:ℝ)/1000000000000000 := by
  have hq : (1525093:ℝ)/(1525092:ℝ) = 1 + (1:ℝ)/(1525092:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1525092:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1525092:ℝ))^(k+1) / (k+1)) = (6977714537755:ℝ)/(10641660108670736064:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6977714537755:ℝ)/(10641660108670736064:ℝ) ≤ (655697935:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1525093:ℝ)/(1525092:ℝ))
      = Real.log (1 + (1:ℝ)/(1525092:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1525092:ℝ))^(k+1) / (k+1) := hL
    _ = (6977714537755:ℝ)/(10641660108670736064:ℝ) := hV
    _ ≤ (655697935:ℝ)/1000000000000000 := hle

example : Real.log ((1528229:ℝ)/(1528228:ℝ)) ≤ (654352410:ℝ)/1000000000000000 := by
  have hq : (1528229:ℝ)/(1528228:ℝ) = 1 + (1:ℝ)/(1528228:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1528228:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1528228:ℝ))^(k+1) / (k+1)) = (7006440167611:ℝ)/(10707441547687525056:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7006440167611:ℝ)/(10707441547687525056:ℝ) ≤ (654352410:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1528229:ℝ)/(1528228:ℝ))
      = Real.log (1 + (1:ℝ)/(1528228:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1528228:ℝ))^(k+1) / (k+1) := hL
    _ = (7006440167611:ℝ)/(10707441547687525056:ℝ) := hV
    _ ≤ (654352410:ℝ)/1000000000000000 := hle

example : Real.log ((1531379:ℝ)/(1531378:ℝ)) ≤ (653006427:ℝ)/1000000000000000 := by
  have hq : (1531379:ℝ)/(1531378:ℝ) = 1 + (1:ℝ)/(1531378:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1531378:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1531378:ℝ))^(k+1) / (k+1)) = (3517676719793:ℝ)/(5386894498641333228:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3517676719793:ℝ)/(5386894498641333228:ℝ) ≤ (653006427:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1531379:ℝ)/(1531378:ℝ))
      = Real.log (1 + (1:ℝ)/(1531378:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1531378:ℝ))^(k+1) / (k+1) := hL
    _ = (3517676719793:ℝ)/(5386894498641333228:ℝ) := hV
    _ ≤ (653006427:ℝ)/1000000000000000 := hle

example : Real.log ((1534657:ℝ)/(1534656:ℝ)) ≤ (651611616:ℝ)/1000000000000000 := by
  have hq : (1534657:ℝ)/(1534656:ℝ) = 1 + (1:ℝ)/(1534656:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1534656:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1534656:ℝ))^(k+1) / (k+1)) = (7065504813025:ℝ)/(10843122887089717248:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7065504813025:ℝ)/(10843122887089717248:ℝ) ≤ (651611616:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1534657:ℝ)/(1534656:ℝ))
      = Real.log (1 + (1:ℝ)/(1534656:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1534656:ℝ))^(k+1) / (k+1) := hL
    _ = (7065504813025:ℝ)/(10843122887089717248:ℝ) := hV
    _ ≤ (651611616:ℝ)/1000000000000000 := hle

example : Real.log ((1537799:ℝ)/(1537798:ℝ)) ≤ (650280256:ℝ)/1000000000000000 := by
  have hq : (1537799:ℝ)/(1537798:ℝ) = 1 + (1:ℝ)/(1537798:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1537798:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1537798:ℝ))^(k+1) / (k+1)) = (1773616439929:ℝ)/(2727464700898060194:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1773616439929:ℝ)/(2727464700898060194:ℝ) ≤ (650280256:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1537799:ℝ)/(1537798:ℝ))
      = Real.log (1 + (1:ℝ)/(1537798:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1537798:ℝ))^(k+1) / (k+1) := hL
    _ = (1773616439929:ℝ)/(2727464700898060194:ℝ) := hV
    _ ≤ (650280256:ℝ)/1000000000000000 := hle

example : Real.log ((1540783:ℝ)/(1540782:ℝ)) ≤ (649020872:ℝ)/1000000000000000 := by
  have hq : (1540783:ℝ)/(1540782:ℝ) = 1 + (1:ℝ)/(1540782:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1540782:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1540782:ℝ))^(k+1) / (k+1)) = (890253150425:ℝ)/(1371686474744659413:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (890253150425:ℝ)/(1371686474744659413:ℝ) ≤ (649020872:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1540783:ℝ)/(1540782:ℝ))
      = Real.log (1 + (1:ℝ)/(1540782:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1540782:ℝ))^(k+1) / (k+1) := hL
    _ = (890253150425:ℝ)/(1371686474744659413:ℝ) := hV
    _ ≤ (649020872:ℝ)/1000000000000000 := hle

example : Real.log ((1544177:ℝ)/(1544176:ℝ)) ≤ (647594367:ℝ)/1000000000000000 := by
  have hq : (1544177:ℝ)/(1544176:ℝ) = 1 + (1:ℝ)/(1544176:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1544176:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1544176:ℝ))^(k+1) / (k+1)) = (7153436240665:ℝ)/(11046168137082851328:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7153436240665:ℝ)/(11046168137082851328:ℝ) ≤ (647594367:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1544177:ℝ)/(1544176:ℝ))
      = Real.log (1 + (1:ℝ)/(1544176:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1544176:ℝ))^(k+1) / (k+1) := hL
    _ = (7153436240665:ℝ)/(11046168137082851328:ℝ) := hV
    _ ≤ (647594367:ℝ)/1000000000000000 := hle

example : Real.log ((1547197:ℝ)/(1547196:ℝ)) ≤ (646330316:ℝ)/1000000000000000 := by
  have hq : (1547197:ℝ)/(1547196:ℝ) = 1 + (1:ℝ)/(1547196:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1547196:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1547196:ℝ))^(k+1) / (k+1)) = (7181444066455:ℝ)/(11111105124564556608:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7181444066455:ℝ)/(11111105124564556608:ℝ) ≤ (646330316:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1547197:ℝ)/(1547196:ℝ))
      = Real.log (1 + (1:ℝ)/(1547196:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1547196:ℝ))^(k+1) / (k+1) := hL
    _ = (7181444066455:ℝ)/(11111105124564556608:ℝ) := hV
    _ ≤ (646330316:ℝ)/1000000000000000 := hle

example : Real.log ((1550167:ℝ)/(1550166:ℝ)) ≤ (645091996:ℝ)/1000000000000000 := by
  have hq : (1550167:ℝ)/(1550166:ℝ) = 1 + (1:ℝ)/(1550166:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1550166:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1550166:ℝ))^(k+1) / (k+1)) = (1802260389355:ℝ)/(2793803679854980722:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1802260389355:ℝ)/(2793803679854980722:ℝ) ≤ (645091996:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1550167:ℝ)/(1550166:ℝ))
      = Real.log (1 + (1:ℝ)/(1550166:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1550166:ℝ))^(k+1) / (k+1) := hL
    _ = (1802260389355:ℝ)/(2793803679854980722:ℝ) := hV
    _ ≤ (645091996:ℝ)/1000000000000000 := hle

example : Real.log ((1553129:ℝ)/(1553128:ℝ)) ≤ (643861730:ℝ)/1000000000000000 := by
  have hq : (1553129:ℝ)/(1553128:ℝ) = 1 + (1:ℝ)/(1553128:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1553128:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1553128:ℝ))^(k+1) / (k+1)) = (7236617423461:ℝ)/(11239396763973459456:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7236617423461:ℝ)/(11239396763973459456:ℝ) ≤ (643861730:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1553129:ℝ)/(1553128:ℝ))
      = Real.log (1 + (1:ℝ)/(1553128:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1553128:ℝ))^(k+1) / (k+1) := hL
    _ = (7236617423461:ℝ)/(11239396763973459456:ℝ) := hV
    _ ≤ (643861730:ℝ)/1000000000000000 := hle

example : Real.log ((1556039:ℝ)/(1556038:ℝ)) ≤ (642657622:ℝ)/1000000000000000 := by
  have hq : (1556039:ℝ)/(1556038:ℝ) = 1 + (1:ℝ)/(1556038:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1556038:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1556038:ℝ))^(k+1) / (k+1)) = (1815940109569:ℝ)/(2825672724183485154:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1815940109569:ℝ)/(2825672724183485154:ℝ) ≤ (642657622:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1556039:ℝ)/(1556038:ℝ))
      = Real.log (1 + (1:ℝ)/(1556038:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1556038:ℝ))^(k+1) / (k+1) := hL
    _ = (1815940109569:ℝ)/(2825672724183485154:ℝ) := hV
    _ ≤ (642657622:ℝ)/1000000000000000 := hle

example : Real.log ((1558933:ℝ)/(1558932:ℝ)) ≤ (641464593:ℝ)/1000000000000000 := by
  have hq : (1558933:ℝ)/(1558932:ℝ) = 1 + (1:ℝ)/(1558932:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1558932:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1558932:ℝ))^(k+1) / (k+1)) = (7290804603475:ℝ)/(11365872247506400704:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7290804603475:ℝ)/(11365872247506400704:ℝ) ≤ (641464593:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1558933:ℝ)/(1558932:ℝ))
      = Real.log (1 + (1:ℝ)/(1558932:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1558932:ℝ))^(k+1) / (k+1) := hL
    _ = (7290804603475:ℝ)/(11365872247506400704:ℝ) := hV
    _ ≤ (641464593:ℝ)/1000000000000000 := hle

example : Real.log ((1561753:ℝ)/(1561752:ℝ)) ≤ (640306324:ℝ)/1000000000000000 := by
  have hq : (1561753:ℝ)/(1561752:ℝ) = 1 + (1:ℝ)/(1561752:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1561752:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1561752:ℝ))^(k+1) / (k+1)) = (7317205585885:ℝ)/(11427664116769473024:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7317205585885:ℝ)/(11427664116769473024:ℝ) ≤ (640306324:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1561753:ℝ)/(1561752:ℝ))
      = Real.log (1 + (1:ℝ)/(1561752:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1561752:ℝ))^(k+1) / (k+1) := hL
    _ = (7317205585885:ℝ)/(11427664116769473024:ℝ) := hV
    _ ≤ (640306324:ℝ)/1000000000000000 := hle

example : Real.log ((1565017:ℝ)/(1565016:ℝ)) ≤ (638970901:ℝ)/1000000000000000 := by
  have hq : (1565017:ℝ)/(1565016:ℝ) = 1 + (1:ℝ)/(1565016:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1565016:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1565016:ℝ))^(k+1) / (k+1)) = (7347822893245:ℝ)/(11499464067005772288:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7347822893245:ℝ)/(11499464067005772288:ℝ) ≤ (638970901:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1565017:ℝ)/(1565016:ℝ))
      = Real.log (1 + (1:ℝ)/(1565016:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1565016:ℝ))^(k+1) / (k+1) := hL
    _ = (7347822893245:ℝ)/(11499464067005772288:ℝ) := hV
    _ ≤ (638970901:ℝ)/1000000000000000 := hle

example : Real.log ((1568123:ℝ)/(1568122:ℝ)) ≤ (637705283:ℝ)/1000000000000000 := by
  have hq : (1568123:ℝ)/(1568122:ℝ) = 1 + (1:ℝ)/(1568122:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1568122:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1568122:ℝ))^(k+1) / (k+1)) = (3688508734235:ℝ)/(5784033537600227772:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3688508734235:ℝ)/(5784033537600227772:ℝ) ≤ (637705283:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1568123:ℝ)/(1568122:ℝ))
      = Real.log (1 + (1:ℝ)/(1568122:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1568122:ℝ))^(k+1) / (k+1) := hL
    _ = (3688508734235:ℝ)/(5784033537600227772:ℝ) := hV
    _ ≤ (637705283:ℝ)/1000000000000000 := hle

example : Real.log ((1571233:ℝ)/(1571232:ℝ)) ≤ (636443049:ℝ)/1000000000000000 := by
  have hq : (1571233:ℝ)/(1571232:ℝ) = 1 + (1:ℝ)/(1571232:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1571232:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1571232:ℝ))^(k+1) / (k+1)) = (7406307636625:ℝ)/(11637031263662997504:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7406307636625:ℝ)/(11637031263662997504:ℝ) ≤ (636443049:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1571233:ℝ)/(1571232:ℝ))
      = Real.log (1 + (1:ℝ)/(1571232:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1571232:ℝ))^(k+1) / (k+1) := hL
    _ = (7406307636625:ℝ)/(11637031263662997504:ℝ) := hV
    _ ≤ (636443049:ℝ)/1000000000000000 := hle

example : Real.log ((1574057:ℝ)/(1574056:ℝ)) ≤ (635301212:ℝ)/1000000000000000 := by
  have hq : (1574057:ℝ)/(1574056:ℝ) = 1 + (1:ℝ)/(1574056:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1574056:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1574056:ℝ))^(k+1) / (k+1)) = (7432954512325:ℝ)/(11699890364329102848:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7432954512325:ℝ)/(11699890364329102848:ℝ) ≤ (635301212:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1574057:ℝ)/(1574056:ℝ))
      = Real.log (1 + (1:ℝ)/(1574056:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1574056:ℝ))^(k+1) / (k+1) := hL
    _ = (7432954512325:ℝ)/(11699890364329102848:ℝ) := hV
    _ ≤ (635301212:ℝ)/1000000000000000 := hle

example : Real.log ((1577267:ℝ)/(1577266:ℝ)) ≤ (634008268:ℝ)/1000000000000000 := by
  have hq : (1577267:ℝ)/(1577266:ℝ) = 1 + (1:ℝ)/(1577266:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1577266:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1577266:ℝ))^(k+1) / (k+1)) = (3731650869185:ℝ)/(5885807905661185644:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3731650869185:ℝ)/(5885807905661185644:ℝ) ≤ (634008268:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1577267:ℝ)/(1577266:ℝ))
      = Real.log (1 + (1:ℝ)/(1577266:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1577266:ℝ))^(k+1) / (k+1) := hL
    _ = (3731650869185:ℝ)/(5885807905661185644:ℝ) := hV
    _ ≤ (634008268:ℝ)/1000000000000000 := hle

example : Real.log ((1580459:ℝ)/(1580458:ℝ)) ≤ (632727783:ℝ)/1000000000000000 := by
  have hq : (1580459:ℝ)/(1580458:ℝ) = 1 + (1:ℝ)/(1580458:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1580458:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1580458:ℝ))^(k+1) / (k+1)) = (3746770049303:ℝ)/(5921614571966147868:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3746770049303:ℝ)/(5921614571966147868:ℝ) ≤ (632727783:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1580459:ℝ)/(1580458:ℝ))
      = Real.log (1 + (1:ℝ)/(1580458:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1580458:ℝ))^(k+1) / (k+1) := hL
    _ = (3746770049303:ℝ)/(5921614571966147868:ℝ) := hV
    _ ≤ (632727783:ℝ)/1000000000000000 := hle

example : Real.log ((1583653:ℝ)/(1583652:ℝ)) ≤ (631451662:ℝ)/1000000000000000 := by
  have hq : (1583653:ℝ)/(1583652:ℝ) = 1 + (1:ℝ)/(1583652:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1583652:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1583652:ℝ))^(k+1) / (k+1)) = (7523858595835:ℝ)/(11915177474940191424:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7523858595835:ℝ)/(11915177474940191424:ℝ) ≤ (631451662:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1583653:ℝ)/(1583652:ℝ))
      = Real.log (1 + (1:ℝ)/(1583652:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1583652:ℝ))^(k+1) / (k+1) := hL
    _ = (7523858595835:ℝ)/(11915177474940191424:ℝ) := hV
    _ ≤ (631451662:ℝ)/1000000000000000 := hle

example : Real.log ((1586723:ℝ)/(1586722:ℝ)) ≤ (630229925:ℝ)/1000000000000000 := by
  have hq : (1586723:ℝ)/(1586722:ℝ) = 1 + (1:ℝ)/(1586722:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1586722:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1586722:ℝ))^(k+1) / (k+1)) = (3776528867885:ℝ)/(5992303326572458572:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3776528867885:ℝ)/(5992303326572458572:ℝ) ≤ (630229925:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1586723:ℝ)/(1586722:ℝ))
      = Real.log (1 + (1:ℝ)/(1586722:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1586722:ℝ))^(k+1) / (k+1) := hL
    _ = (3776528867885:ℝ)/(5992303326572458572:ℝ) := hV
    _ ≤ (630229925:ℝ)/1000000000000000 := hle

example : Real.log ((1589683:ℝ)/(1589682:ℝ)) ≤ (629056433:ℝ)/1000000000000000 := by
  have hq : (1589683:ℝ)/(1589682:ℝ) = 1 + (1:ℝ)/(1589682:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1589682:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1589682:ℝ))^(k+1) / (k+1)) = (3790632099425:ℝ)/(6025901512393983852:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3790632099425:ℝ)/(6025901512393983852:ℝ) ≤ (629056433:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1589683:ℝ)/(1589682:ℝ))
      = Real.log (1 + (1:ℝ)/(1589682:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1589682:ℝ))^(k+1) / (k+1) := hL
    _ = (3790632099425:ℝ)/(6025901512393983852:ℝ) := hV
    _ ≤ (629056433:ℝ)/1000000000000000 := hle

example : Real.log ((1593167:ℝ)/(1593166:ℝ)) ≤ (627680787:ℝ)/1000000000000000 := by
  have hq : (1593167:ℝ)/(1593166:ℝ) = 1 + (1:ℝ)/(1593166:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1593166:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1593166:ℝ))^(k+1) / (k+1)) = (951816415115:ℝ)/(1516402026711261861:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (951816415115:ℝ)/(1516402026711261861:ℝ) ≤ (627680787:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1593167:ℝ)/(1593166:ℝ))
      = Real.log (1 + (1:ℝ)/(1593166:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1593166:ℝ))^(k+1) / (k+1) := hL
    _ = (951816415115:ℝ)/(1516402026711261861:ℝ) := hV
    _ ≤ (627680787:ℝ)/1000000000000000 := hle

example : Real.log ((1596013:ℝ)/(1596012:ℝ)) ≤ (626561510:ℝ)/1000000000000000 := by
  have hq : (1596013:ℝ)/(1596012:ℝ) = 1 + (1:ℝ)/(1596012:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1596012:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1596012:ℝ))^(k+1) / (k+1)) = (7641760518415:ℝ)/(12196345309396421184:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7641760518415:ℝ)/(12196345309396421184:ℝ) ≤ (626561510:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1596013:ℝ)/(1596012:ℝ))
      = Real.log (1 + (1:ℝ)/(1596012:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1596012:ℝ))^(k+1) / (k+1) := hL
    _ = (7641760518415:ℝ)/(12196345309396421184:ℝ) := hV
    _ ≤ (626561510:ℝ)/1000000000000000 := hle

example : Real.log ((1599307:ℝ)/(1599306:ℝ)) ≤ (625271017:ℝ)/1000000000000000 := by
  have hq : (1599307:ℝ)/(1599306:ℝ) = 1 + (1:ℝ)/(1599306:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1599306:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1599306:ℝ))^(k+1) / (k+1)) = (3836668322975:ℝ)/(6136008587277816924:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3836668322975:ℝ)/(6136008587277816924:ℝ) ≤ (625271017:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1599307:ℝ)/(1599306:ℝ))
      = Real.log (1 + (1:ℝ)/(1599306:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1599306:ℝ))^(k+1) / (k+1) := hL
    _ = (3836668322975:ℝ)/(6136008587277816924:ℝ) := hV
    _ ≤ (625271017:ℝ)/1000000000000000 := hle

example : Real.log ((1602317:ℝ)/(1602316:ℝ)) ≤ (624096427:ℝ)/1000000000000000 := by
  have hq : (1602317:ℝ)/(1602316:ℝ) = 1 + (1:ℝ)/(1602316:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1602316:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1602316:ℝ))^(k+1) / (k+1)) = (7702247288095:ℝ)/(12341437916794471488:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7702247288095:ℝ)/(12341437916794471488:ℝ) ≤ (624096427:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1602317:ℝ)/(1602316:ℝ))
      = Real.log (1 + (1:ℝ)/(1602316:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1602316:ℝ))^(k+1) / (k+1) := hL
    _ = (7702247288095:ℝ)/(12341437916794471488:ℝ) := hV
    _ ≤ (624096427:ℝ)/1000000000000000 := hle

example : Real.log ((1605187:ℝ)/(1605186:ℝ)) ≤ (622980571:ℝ)/1000000000000000 := by
  have hq : (1605187:ℝ)/(1605186:ℝ) = 1 + (1:ℝ)/(1605186:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1605186:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1605186:ℝ))^(k+1) / (k+1)) = (3864931938005:ℝ)/(6203936570304262284:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3864931938005:ℝ)/(6203936570304262284:ℝ) ≤ (622980571:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1605187:ℝ)/(1605186:ℝ))
      = Real.log (1 + (1:ℝ)/(1605186:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1605186:ℝ))^(k+1) / (k+1) := hL
    _ = (3864931938005:ℝ)/(6203936570304262284:ℝ) := hV
    _ ≤ (622980571:ℝ)/1000000000000000 := hle

example : Real.log ((1608283:ℝ)/(1608282:ℝ)) ≤ (621781312:ℝ)/1000000000000000 := by
  have hq : (1608283:ℝ)/(1608282:ℝ) = 1 + (1:ℝ)/(1608282:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1608282:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1608282:ℝ))^(k+1) / (k+1)) = (3879855281075:ℝ)/(6239903351085302652:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3879855281075:ℝ)/(6239903351085302652:ℝ) ≤ (621781312:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1608283:ℝ)/(1608282:ℝ))
      = Real.log (1 + (1:ℝ)/(1608282:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1608282:ℝ))^(k+1) / (k+1) := hL
    _ = (3879855281075:ℝ)/(6239903351085302652:ℝ) := hV
    _ ≤ (621781312:ℝ)/1000000000000000 := hle

example : Real.log ((1611307:ℝ)/(1611306:ℝ)) ≤ (620614391:ℝ)/1000000000000000 := by
  have hq : (1611307:ℝ)/(1611306:ℝ) = 1 + (1:ℝ)/(1611306:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1611306:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1611306:ℝ))^(k+1) / (k+1)) = (3894459329975:ℝ)/(6275167632374160924:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3894459329975:ℝ)/(6275167632374160924:ℝ) ≤ (620614391:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1611307:ℝ)/(1611306:ℝ))
      = Real.log (1 + (1:ℝ)/(1611306:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1611306:ℝ))^(k+1) / (k+1) := hL
    _ = (3894459329975:ℝ)/(6275167632374160924:ℝ) := hV
    _ ≤ (620614391:ℝ)/1000000000000000 := hle

example : Real.log ((1614593:ℝ)/(1614592:ℝ)) ≤ (619351324:ℝ)/1000000000000000 := by
  have hq : (1614593:ℝ)/(1614592:ℝ) = 1 + (1:ℝ)/(1614592:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1614592:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1614592:ℝ))^(k+1) / (k+1)) = (7820719557505:ℝ)/(12627275142150488064:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7820719557505:ℝ)/(12627275142150488064:ℝ) ≤ (619351324:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1614593:ℝ)/(1614592:ℝ))
      = Real.log (1 + (1:ℝ)/(1614592:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1614592:ℝ))^(k+1) / (k+1) := hL
    _ = (7820719557505:ℝ)/(12627275142150488064:ℝ) := hV
    _ ≤ (619351324:ℝ)/1000000000000000 := hle

example : Real.log ((1617743:ℝ)/(1617742:ℝ)) ≤ (618145349:ℝ)/1000000000000000 := by
  have hq : (1617743:ℝ)/(1617742:ℝ) = 1 + (1:ℝ)/(1617742:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1617742:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1617742:ℝ))^(k+1) / (k+1)) = (981408138635:ℝ)/(1587665655715680933:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (981408138635:ℝ)/(1587665655715680933:ℝ) ≤ (618145349:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1617743:ℝ)/(1617742:ℝ))
      = Real.log (1 + (1:ℝ)/(1617742:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1617742:ℝ))^(k+1) / (k+1) := hL
    _ = (981408138635:ℝ)/(1587665655715680933:ℝ) := hV
    _ ≤ (618145349:ℝ)/1000000000000000 := hle

example : Real.log ((1620677:ℝ)/(1620676:ℝ)) ≤ (617026287:ℝ)/1000000000000000 := by
  have hq : (1620677:ℝ)/(1620676:ℝ) = 1 + (1:ℝ)/(1620676:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1620676:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1620676:ℝ))^(k+1) / (k+1)) = (7879769659915:ℝ)/(12770557513236827328:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7879769659915:ℝ)/(12770557513236827328:ℝ) ≤ (617026287:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1620677:ℝ)/(1620676:ℝ))
      = Real.log (1 + (1:ℝ)/(1620676:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1620676:ℝ))^(k+1) / (k+1) := hL
    _ = (7879769659915:ℝ)/(12770557513236827328:ℝ) := hV
    _ ≤ (617026287:ℝ)/1000000000000000 := hle

example : Real.log ((1623679:ℝ)/(1623678:ℝ)) ≤ (615885474:ℝ)/1000000000000000 := by
  have hq : (1623679:ℝ)/(1623678:ℝ) = 1 + (1:ℝ)/(1623678:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1623678:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1623678:ℝ))^(k+1) / (k+1)) = (988623538442:ℝ)/(1605206783962148157:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (988623538442:ℝ)/(1605206783962148157:ℝ) ≤ (615885474:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1623679:ℝ)/(1623678:ℝ))
      = Real.log (1 + (1:ℝ)/(1623678:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1623678:ℝ))^(k+1) / (k+1) := hL
    _ = (988623538442:ℝ)/(1605206783962148157:ℝ) := hV
    _ ≤ (615885474:ℝ)/1000000000000000 := hle

example : Real.log ((1626617:ℝ)/(1626616:ℝ)) ≤ (614773060:ℝ)/1000000000000000 := by
  have hq : (1626617:ℝ)/(1626616:ℝ) = 1 + (1:ℝ)/(1626616:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1626616:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1626616:ℝ))^(k+1) / (k+1)) = (7937636394445:ℝ)/(12911490330204338688:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7937636394445:ℝ)/(12911490330204338688:ℝ) ≤ (614773060:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1626617:ℝ)/(1626616:ℝ))
      = Real.log (1 + (1:ℝ)/(1626616:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1626616:ℝ))^(k+1) / (k+1) := hL
    _ = (7937636394445:ℝ)/(12911490330204338688:ℝ) := hV
    _ ≤ (614773060:ℝ)/1000000000000000 := hle

example : Real.log ((1629377:ℝ)/(1629376:ℝ)) ≤ (613731696:ℝ)/1000000000000000 := by
  have hq : (1629377:ℝ)/(1629376:ℝ) = 1 + (1:ℝ)/(1629376:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1629376:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1629376:ℝ))^(k+1) / (k+1)) = (7964596004065:ℝ)/(12977325561017008128:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7964596004065:ℝ)/(12977325561017008128:ℝ) ≤ (613731696:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1629377:ℝ)/(1629376:ℝ))
      = Real.log (1 + (1:ℝ)/(1629376:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1629376:ℝ))^(k+1) / (k+1) := hL
    _ = (7964596004065:ℝ)/(12977325561017008128:ℝ) := hV
    _ ≤ (613731696:ℝ)/1000000000000000 := hle

example : Real.log ((1632557:ℝ)/(1632556:ℝ)) ≤ (612536229:ℝ)/1000000000000000 := by
  have hq : (1632557:ℝ)/(1632556:ℝ) = 1 + (1:ℝ)/(1632556:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1632556:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1632556:ℝ))^(k+1) / (k+1)) = (7995714830575:ℝ)/(13053456218801206848:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7995714830575:ℝ)/(13053456218801206848:ℝ) ≤ (612536229:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1632557:ℝ)/(1632556:ℝ))
      = Real.log (1 + (1:ℝ)/(1632556:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1632556:ℝ))^(k+1) / (k+1) := hL
    _ = (7995714830575:ℝ)/(13053456218801206848:ℝ) := hV
    _ ≤ (612536229:ℝ)/1000000000000000 := hle

example : Real.log ((1635307:ℝ)/(1635306:ℝ)) ≤ (611506163:ℝ)/1000000000000000 := by
  have hq : (1635307:ℝ)/(1635306:ℝ) = 1 + (1:ℝ)/(1635306:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1635306:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1635306:ℝ))^(k+1) / (k+1)) = (4011337343975:ℝ)/(6559766032294848924:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4011337343975:ℝ)/(6559766032294848924:ℝ) ≤ (611506163:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1635307:ℝ)/(1635306:ℝ))
      = Real.log (1 + (1:ℝ)/(1635306:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1635306:ℝ))^(k+1) / (k+1) := hL
    _ = (4011337343975:ℝ)/(6559766032294848924:ℝ) := hV
    _ ≤ (611506163:ℝ)/1000000000000000 := hle

example : Real.log ((1638719:ℝ)/(1638718:ℝ)) ≤ (610232937:ℝ)/1000000000000000 := by
  have hq : (1638719:ℝ)/(1638718:ℝ) = 1 + (1:ℝ)/(1638718:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1638718:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1638718:ℝ))^(k+1) / (k+1)) = (1007023449062:ℝ)/(1650227955911655837:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1007023449062:ℝ)/(1650227955911655837:ℝ) ≤ (610232937:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1638719:ℝ)/(1638718:ℝ))
      = Real.log (1 + (1:ℝ)/(1638718:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1638718:ℝ))^(k+1) / (k+1) := hL
    _ = (1007023449062:ℝ)/(1650227955911655837:ℝ) := hV
    _ ≤ (610232937:ℝ)/1000000000000000 := hle

example : Real.log ((1641953:ℝ)/(1641952:ℝ)) ≤ (609031018:ℝ)/1000000000000000 := by
  have hq : (1641953:ℝ)/(1641952:ℝ) = 1 + (1:ℝ)/(1641952:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1641952:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1641952:ℝ))^(k+1) / (k+1)) = (8088016647985:ℝ)/(13280139155200180224:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (8088016647985:ℝ)/(13280139155200180224:ℝ) ≤ (609031018:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1641953:ℝ)/(1641952:ℝ))
      = Real.log (1 + (1:ℝ)/(1641952:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1641952:ℝ))^(k+1) / (k+1) := hL
    _ = (8088016647985:ℝ)/(13280139155200180224:ℝ) := hV
    _ ≤ (609031018:ℝ)/1000000000000000 := hle

example : Real.log ((1645093:ℝ)/(1645092:ℝ)) ≤ (607868556:ℝ)/1000000000000000 := by
  have hq : (1645093:ℝ)/(1645092:ℝ) = 1 + (1:ℝ)/(1645092:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1645092:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1645092:ℝ))^(k+1) / (k+1)) = (8118980597755:ℝ)/(13356474089011856064:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (8118980597755:ℝ)/(13356474089011856064:ℝ) ≤ (607868556:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1645093:ℝ)/(1645092:ℝ))
      = Real.log (1 + (1:ℝ)/(1645092:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1645092:ℝ))^(k+1) / (k+1) := hL
    _ = (8118980597755:ℝ)/(13356474089011856064:ℝ) := hV
    _ ≤ (607868556:ℝ)/1000000000000000 := hle

example : Real.log ((1648039:ℝ)/(1648038:ℝ)) ≤ (606781943:ℝ)/1000000000000000 := by
  have hq : (1648039:ℝ)/(1648038:ℝ) = 1 + (1:ℝ)/(1648038:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1648038:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1648038:ℝ))^(k+1) / (k+1)) = (2037021319069:ℝ)/(3357089559146393154:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2037021319069:ℝ)/(3357089559146393154:ℝ) ≤ (606781943:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1648039:ℝ)/(1648038:ℝ))
      = Real.log (1 + (1:ℝ)/(1648038:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1648038:ℝ))^(k+1) / (k+1) := hL
    _ = (2037021319069:ℝ)/(3357089559146393154:ℝ) := hV
    _ ≤ (606781943:ℝ)/1000000000000000 := hle

example : Real.log ((1651207:ℝ)/(1651206:ℝ)) ≤ (605617773:ℝ)/1000000000000000 := by
  have hq : (1651207:ℝ)/(1651206:ℝ) = 1 + (1:ℝ)/(1651206:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1651206:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1651206:ℝ))^(k+1) / (k+1)) = (2044860321625:ℝ)/(3376486654659187362:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2044860321625:ℝ)/(3376486654659187362:ℝ) ≤ (605617773:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1651207:ℝ)/(1651206:ℝ))
      = Real.log (1 + (1:ℝ)/(1651206:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1651206:ℝ))^(k+1) / (k+1) := hL
    _ = (2044860321625:ℝ)/(3376486654659187362:ℝ) := hV
    _ ≤ (605617773:ℝ)/1000000000000000 := hle

example : Real.log ((1654397:ℝ)/(1654396:ℝ)) ≤ (604450023:ℝ)/1000000000000000 := by
  have hq : (1654397:ℝ)/(1654396:ℝ) = 1 + (1:ℝ)/(1654396:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1654396:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1654396:ℝ))^(k+1) / (k+1)) = (8211075892855:ℝ)/(13584375218373273408:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (8211075892855:ℝ)/(13584375218373273408:ℝ) ≤ (604450023:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1654397:ℝ)/(1654396:ℝ))
      = Real.log (1 + (1:ℝ)/(1654396:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1654396:ℝ))^(k+1) / (k+1) := hL
    _ = (8211075892855:ℝ)/(13584375218373273408:ℝ) := hV
    _ ≤ (604450023:ℝ)/1000000000000000 := hle

example : Real.log ((1657189:ℝ)/(1657188:ℝ)) ≤ (603431657:ℝ)/1000000000000000 := by
  have hq : (1657189:ℝ)/(1657188:ℝ) = 1 + (1:ℝ)/(1657188:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1657188:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1657188:ℝ))^(k+1) / (k+1)) = (8238813716251:ℝ)/(13653267344213006016:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (8238813716251:ℝ)/(13653267344213006016:ℝ) ≤ (603431657:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1657189:ℝ)/(1657188:ℝ))
      = Real.log (1 + (1:ℝ)/(1657188:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1657188:ℝ))^(k+1) / (k+1) := hL
    _ = (8238813716251:ℝ)/(13653267344213006016:ℝ) := hV
    _ ≤ (603431657:ℝ)/1000000000000000 := hle

example : Real.log ((1660507:ℝ)/(1660506:ℝ)) ≤ (602225889:ℝ)/1000000000000000 := by
  have hq : (1660507:ℝ)/(1660506:ℝ) = 1 + (1:ℝ)/(1660506:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1660506:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1660506:ℝ))^(k+1) / (k+1)) = (4135919018675:ℝ)/(6867720413983251324:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4135919018675:ℝ)/(6867720413983251324:ℝ) ≤ (602225889:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1660507:ℝ)/(1660506:ℝ))
      = Real.log (1 + (1:ℝ)/(1660506:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1660506:ℝ))^(k+1) / (k+1) := hL
    _ = (4135919018675:ℝ)/(6867720413983251324:ℝ) := hV
    _ ≤ (602225889:ℝ)/1000000000000000 := hle

example : Real.log ((1663547:ℝ)/(1663546:ℝ)) ≤ (601125368:ℝ)/1000000000000000 := by
  have hq : (1663547:ℝ)/(1663546:ℝ) = 1 + (1:ℝ)/(1663546:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1663546:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1663546:ℝ))^(k+1) / (k+1)) = (4151076693515:ℝ)/(6905509104728243004:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4151076693515:ℝ)/(6905509104728243004:ℝ) ≤ (601125368:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1663547:ℝ)/(1663546:ℝ))
      = Real.log (1 + (1:ℝ)/(1663546:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1663546:ℝ))^(k+1) / (k+1) := hL
    _ = (4151076693515:ℝ)/(6905509104728243004:ℝ) := hV
    _ ≤ (601125368:ℝ)/1000000000000000 := hle

example : Real.log ((1666807:ℝ)/(1666806:ℝ)) ≤ (599949666:ℝ)/1000000000000000 := by
  have hq : (1666807:ℝ)/(1666806:ℝ) = 1 + (1:ℝ)/(1666806:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1666806:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1666806:ℝ))^(k+1) / (k+1)) = (2083681056175:ℝ)/(3473093128359250962:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2083681056175:ℝ)/(3473093128359250962:ℝ) ≤ (599949666:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1666807:ℝ)/(1666806:ℝ))
      = Real.log (1 + (1:ℝ)/(1666806:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1666806:ℝ))^(k+1) / (k+1) := hL
    _ = (2083681056175:ℝ)/(3473093128359250962:ℝ) := hV
    _ ≤ (599949666:ℝ)/1000000000000000 := hle

example : Real.log ((1669589:ℝ)/(1669588:ℝ)) ≤ (598949982:ℝ)/1000000000000000 := by
  have hq : (1669589:ℝ)/(1669588:ℝ) = 1 + (1:ℝ)/(1669588:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1669588:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1669588:ℝ))^(k+1) / (k+1)) = (8362569764851:ℝ)/(13962050309842516416:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (8362569764851:ℝ)/(13962050309842516416:ℝ) ≤ (598949982:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1669589:ℝ)/(1669588:ℝ))
      = Real.log (1 + (1:ℝ)/(1669588:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1669588:ℝ))^(k+1) / (k+1) := hL
    _ = (8362569764851:ℝ)/(13962050309842516416:ℝ) := hV
    _ ≤ (598949982:ℝ)/1000000000000000 := hle

example : Real.log ((1672939:ℝ)/(1672938:ℝ)) ≤ (597750606:ℝ)/1000000000000000 := by
  have hq : (1672939:ℝ)/(1672938:ℝ) = 1 + (1:ℝ)/(1672938:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1672938:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1672938:ℝ))^(k+1) / (k+1)) = (4198081073063:ℝ)/(7023131453248196508:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4198081073063:ℝ)/(7023131453248196508:ℝ) ≤ (597750606:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1672939:ℝ)/(1672938:ℝ))
      = Real.log (1 + (1:ℝ)/(1672938:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1672938:ℝ))^(k+1) / (k+1) := hL
    _ = (4198081073063:ℝ)/(7023131453248196508:ℝ) := hV
    _ ≤ (597750606:ℝ)/1000000000000000 := hle

example : Real.log ((1675759:ℝ)/(1675758:ℝ)) ≤ (596744699:ℝ)/1000000000000000 := by
  have hq : (1675759:ℝ)/(1675758:ℝ) = 1 + (1:ℝ)/(1675758:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1675758:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1675758:ℝ))^(k+1) / (k+1)) = (1053061513757:ℝ)/(1764676782701107317:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1053061513757:ℝ)/(1764676782701107317:ℝ) ≤ (596744699:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1675759:ℝ)/(1675758:ℝ))
      = Real.log (1 + (1:ℝ)/(1675758:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1675758:ℝ))^(k+1) / (k+1) := hL
    _ = (1053061513757:ℝ)/(1764676782701107317:ℝ) := hV
    _ ≤ (596744699:ℝ)/1000000000000000 := hle

example : Real.log ((1678879:ℝ)/(1678878:ℝ)) ≤ (595635719:ℝ)/1000000000000000 := by
  have hq : (1678879:ℝ)/(1678878:ℝ) = 1 + (1:ℝ)/(1678878:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1678878:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1678878:ℝ))^(k+1) / (k+1)) = (1056986437292:ℝ)/(1774551804361084557:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1056986437292:ℝ)/(1774551804361084557:ℝ) ≤ (595635719:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1678879:ℝ)/(1678878:ℝ))
      = Real.log (1 + (1:ℝ)/(1678878:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1678878:ℝ))^(k+1) / (k+1) := hL
    _ = (1056986437292:ℝ)/(1774551804361084557:ℝ) := hV
    _ ≤ (595635719:ℝ)/1000000000000000 := hle

example : Real.log ((1682123:ℝ)/(1682122:ℝ)) ≤ (594487026:ℝ)/1000000000000000 := by
  have hq : (1682123:ℝ)/(1682122:ℝ) = 1 + (1:ℝ)/(1682122:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1682122:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1682122:ℝ))^(k+1) / (k+1)) = (4244300372735:ℝ)/(7139433153735719772:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4244300372735:ℝ)/(7139433153735719772:ℝ) ≤ (594487026:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1682123:ℝ)/(1682122:ℝ))
      = Real.log (1 + (1:ℝ)/(1682122:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1682122:ℝ))^(k+1) / (k+1) := hL
    _ = (4244300372735:ℝ)/(7139433153735719772:ℝ) := hV
    _ ≤ (594487026:ℝ)/1000000000000000 := hle

example : Real.log ((1685323:ℝ)/(1685322:ℝ)) ≤ (593358246:ℝ)/1000000000000000 := by
  have hq : (1685323:ℝ)/(1685322:ℝ) = 1 + (1:ℝ)/(1685322:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1685322:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1685322:ℝ))^(k+1) / (k+1)) = (4260464101535:ℝ)/(7180256010759009372:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4260464101535:ℝ)/(7180256010759009372:ℝ) ≤ (593358246:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1685323:ℝ)/(1685322:ℝ))
      = Real.log (1 + (1:ℝ)/(1685322:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1685322:ℝ))^(k+1) / (k+1) := hL
    _ = (4260464101535:ℝ)/(7180256010759009372:ℝ) := hV
    _ ≤ (593358246:ℝ)/1000000000000000 := hle

example : Real.log ((1688189:ℝ)/(1688188:ℝ)) ≤ (592350915:ℝ)/1000000000000000 := by
  have hq : (1688189:ℝ)/(1688188:ℝ) = 1 + (1:ℝ)/(1688188:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1688188:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1688188:ℝ))^(k+1) / (k+1)) = (8549933637751:ℝ)/(14433899643013982016:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (8549933637751:ℝ)/(14433899643013982016:ℝ) ≤ (592350915:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1688189:ℝ)/(1688188:ℝ))
      = Real.log (1 + (1:ℝ)/(1688188:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1688188:ℝ))^(k+1) / (k+1) := hL
    _ = (8549933637751:ℝ)/(14433899643013982016:ℝ) := hV
    _ ≤ (592350915:ℝ)/1000000000000000 := hle

example : Real.log ((1691359:ℝ)/(1691358:ℝ)) ≤ (591240711:ℝ)/1000000000000000 := by
  have hq : (1691359:ℝ)/(1691358:ℝ) = 1 + (1:ℝ)/(1691358:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1691358:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1691358:ℝ))^(k+1) / (k+1)) = (1072759139432:ℝ)/(1814420288930945517:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1072759139432:ℝ)/(1814420288930945517:ℝ) ≤ (591240711:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1691359:ℝ)/(1691358:ℝ))
      = Real.log (1 + (1:ℝ)/(1691358:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1691358:ℝ))^(k+1) / (k+1) := hL
    _ = (1072759139432:ℝ)/(1814420288930945517:ℝ) := hV
    _ ≤ (591240711:ℝ)/1000000000000000 := hle

example : Real.log ((1694423:ℝ)/(1694422:ℝ)) ≤ (590171579:ℝ)/1000000000000000 := by
  have hq : (1694423:ℝ)/(1694422:ℝ) = 1 + (1:ℝ)/(1694422:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1694422:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1694422:ℝ))^(k+1) / (k+1)) = (2153298800155:ℝ)/(3648597936205529586:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2153298800155:ℝ)/(3648597936205529586:ℝ) ≤ (590171579:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1694423:ℝ)/(1694422:ℝ))
      = Real.log (1 + (1:ℝ)/(1694422:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1694422:ℝ))^(k+1) / (k+1) := hL
    _ = (2153298800155:ℝ)/(3648597936205529586:ℝ) := hV
    _ ≤ (590171579:ℝ)/1000000000000000 := hle

example : Real.log ((1697737:ℝ)/(1697736:ℝ)) ≤ (589019558:ℝ)/1000000000000000 := by
  have hq : (1697737:ℝ)/(1697736:ℝ) = 1 + (1:ℝ)/(1697736:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1697736:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1697736:ℝ))^(k+1) / (k+1)) = (8646920030485:ℝ)/(14680191748335072768:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (8646920030485:ℝ)/(14680191748335072768:ℝ) ≤ (589019558:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1697737:ℝ)/(1697736:ℝ))
      = Real.log (1 + (1:ℝ)/(1697736:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1697736:ℝ))^(k+1) / (k+1) := hL
    _ = (8646920030485:ℝ)/(14680191748335072768:ℝ) := hV
    _ ≤ (589019558:ℝ)/1000000000000000 := hle

example : Real.log ((1700593:ℝ)/(1700592:ℝ)) ≤ (588030350:ℝ)/1000000000000000 := by
  have hq : (1700593:ℝ)/(1700592:ℝ) = 1 + (1:ℝ)/(1700592:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1700592:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1700592:ℝ))^(k+1) / (k+1)) = (8676036900505:ℝ)/(14754403282721624064:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (8676036900505:ℝ)/(14754403282721624064:ℝ) ≤ (588030350:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1700593:ℝ)/(1700592:ℝ))
      = Real.log (1 + (1:ℝ)/(1700592:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1700592:ℝ))^(k+1) / (k+1) := hL
    _ = (8676036900505:ℝ)/(14754403282721624064:ℝ) := hV
    _ ≤ (588030350:ℝ)/1000000000000000 := hle

example : Real.log ((1703599:ℝ)/(1703598:ℝ)) ≤ (586992770:ℝ)/1000000000000000 := by
  have hq : (1703599:ℝ)/(1703598:ℝ) = 1 + (1:ℝ)/(1703598:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1703598:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1703598:ℝ))^(k+1) / (k+1)) = (1088341985177:ℝ)/(1854097773434506197:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1088341985177:ℝ)/(1854097773434506197:ℝ) ≤ (586992770:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1703599:ℝ)/(1703598:ℝ))
      = Real.log (1 + (1:ℝ)/(1703598:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1703598:ℝ))^(k+1) / (k+1) := hL
    _ = (1088341985177:ℝ)/(1854097773434506197:ℝ) := hV
    _ ≤ (586992770:ℝ)/1000000000000000 := hle

example : Real.log ((1706843:ℝ)/(1706842:ℝ)) ≤ (585877140:ℝ)/1000000000000000 := by
  have hq : (1706843:ℝ)/(1706842:ℝ) = 1 + (1:ℝ)/(1706842:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1706842:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1706842:ℝ))^(k+1) / (k+1)) = (4369963139315:ℝ)/(7458838809616049532:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4369963139315:ℝ)/(7458838809616049532:ℝ) ≤ (585877140:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1706843:ℝ)/(1706842:ℝ))
      = Real.log (1 + (1:ℝ)/(1706842:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1706842:ℝ))^(k+1) / (k+1) := hL
    _ = (4369963139315:ℝ)/(7458838809616049532:ℝ) := hV
    _ ≤ (585877140:ℝ)/1000000000000000 := hle

example : Real.log ((1709767:ℝ)/(1709766:ℝ)) ≤ (584875188:ℝ)/1000000000000000 := by
  have hq : (1709767:ℝ)/(1709766:ℝ) = 1 + (1:ℝ)/(1709766:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1709766:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1709766:ℝ))^(k+1) / (k+1)) = (2192474189905:ℝ)/(3748618922014100322:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2192474189905:ℝ)/(3748618922014100322:ℝ) ≤ (584875188:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1709767:ℝ)/(1709766:ℝ))
      = Real.log (1 + (1:ℝ)/(1709766:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1709766:ℝ))^(k+1) / (k+1) := hL
    _ = (2192474189905:ℝ)/(3748618922014100322:ℝ) := hV
    _ ≤ (584875188:ℝ)/1000000000000000 := hle

example : Real.log ((1712927:ℝ)/(1712926:ℝ)) ≤ (583796212:ℝ)/1000000000000000 := by
  have hq : (1712927:ℝ)/(1712926:ℝ) = 1 + (1:ℝ)/(1712926:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1712926:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1712926:ℝ))^(k+1) / (k+1)) = (1100292984380:ℝ)/(1884721010708534541:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1100292984380:ℝ)/(1884721010708534541:ℝ) ≤ (583796212:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1712927:ℝ)/(1712926:ℝ))
      = Real.log (1 + (1:ℝ)/(1712926:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1712926:ℝ))^(k+1) / (k+1) := hL
    _ = (1100292984380:ℝ)/(1884721010708534541:ℝ) := hV
    _ ≤ (583796212:ℝ)/1000000000000000 := hle

example : Real.log ((1716047:ℝ)/(1716046:ℝ)) ≤ (582734793:ℝ)/1000000000000000 := by
  have hq : (1716047:ℝ)/(1716046:ℝ) = 1 + (1:ℝ)/(1716046:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1716046:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1716046:ℝ))^(k+1) / (k+1)) = (1104304881035:ℝ)/(1895038526032974501:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1104304881035:ℝ)/(1895038526032974501:ℝ) ≤ (582734793:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1716047:ℝ)/(1716046:ℝ))
      = Real.log (1 + (1:ℝ)/(1716046:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1716046:ℝ))^(k+1) / (k+1) := hL
    _ = (1104304881035:ℝ)/(1895038526032974501:ℝ) := hV
    _ ≤ (582734793:ℝ)/1000000000000000 := hle

example : Real.log ((1719197:ℝ)/(1719196:ℝ)) ≤ (581667077:ℝ)/1000000000000000 := by
  have hq : (1719197:ℝ)/(1719196:ℝ) = 1 + (1:ℝ)/(1719196:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1719196:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1719196:ℝ))^(k+1) / (k+1)) = (8866902080455:ℝ)/(15243947022560524608:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (8866902080455:ℝ)/(15243947022560524608:ℝ) ≤ (581667077:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1719197:ℝ)/(1719196:ℝ))
      = Real.log (1 + (1:ℝ)/(1719196:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1719196:ℝ))^(k+1) / (k+1) := hL
    _ = (8866902080455:ℝ)/(15243947022560524608:ℝ) := hV
    _ ≤ (581667077:ℝ)/1000000000000000 := hle

example : Real.log ((1722067:ℝ)/(1722066:ℝ)) ≤ (580697669:ℝ)/1000000000000000 := by
  have hq : (1722067:ℝ)/(1722066:ℝ) = 1 + (1:ℝ)/(1722066:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1722066:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1722066:ℝ))^(k+1) / (k+1)) = (4448265670985:ℝ)/(7660209295103075244:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4448265670985:ℝ)/(7660209295103075244:ℝ) ≤ (580697669:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1722067:ℝ)/(1722066:ℝ))
      = Real.log (1 + (1:ℝ)/(1722066:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1722066:ℝ))^(k+1) / (k+1) := hL
    _ = (4448265670985:ℝ)/(7660209295103075244:ℝ) := hV
    _ ≤ (580697669:ℝ)/1000000000000000 := hle

example : Real.log ((1725259:ℝ)/(1725258:ℝ)) ≤ (579623287:ℝ)/1000000000000000 := by
  have hq : (1725259:ℝ)/(1725258:ℝ) = 1 + (1:ℝ)/(1725258:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1725258:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1725258:ℝ))^(k+1) / (k+1)) = (4464771455903:ℝ)/(7702884904853810268:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4464771455903:ℝ)/(7702884904853810268:ℝ) ≤ (579623287:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1725259:ℝ)/(1725258:ℝ))
      = Real.log (1 + (1:ℝ)/(1725258:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1725258:ℝ))^(k+1) / (k+1) := hL
    _ = (4464771455903:ℝ)/(7702884904853810268:ℝ) := hV
    _ ≤ (579623287:ℝ)/1000000000000000 := hle

example : Real.log ((1728323:ℝ)/(1728322:ℝ)) ≤ (578595721:ℝ)/1000000000000000 := by
  have hq : (1728323:ℝ)/(1728322:ℝ) = 1 + (1:ℝ)/(1728322:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1728322:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1728322:ℝ))^(k+1) / (k+1)) = (4480644107285:ℝ)/(7743998025112863372:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4480644107285:ℝ)/(7743998025112863372:ℝ) ≤ (578595721:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1728323:ℝ)/(1728322:ℝ))
      = Real.log (1 + (1:ℝ)/(1728322:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1728322:ℝ))^(k+1) / (k+1) := hL
    _ = (4480644107285:ℝ)/(7743998025112863372:ℝ) := hV
    _ ≤ (578595721:ℝ)/1000000000000000 := hle

example : Real.log ((1731617:ℝ)/(1731616:ℝ)) ≤ (577495076:ℝ)/1000000000000000 := by
  have hq : (1731617:ℝ)/(1731616:ℝ) = 1 + (1:ℝ)/(1731616:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1731616:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1731616:ℝ))^(k+1) / (k+1)) = (8995479316945:ℝ)/(15576720410630258688:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (8995479316945:ℝ)/(15576720410630258688:ℝ) ≤ (577495076:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1731617:ℝ)/(1731616:ℝ))
      = Real.log (1 + (1:ℝ)/(1731616:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1731616:ℝ))^(k+1) / (k+1) := hL
    _ = (8995479316945:ℝ)/(15576720410630258688:ℝ) := hV
    _ ≤ (577495076:ℝ)/1000000000000000 := hle

example : Real.log ((1734769:ℝ)/(1734768:ℝ)) ≤ (576445792:ℝ)/1000000000000000 := by
  have hq : (1734769:ℝ)/(1734768:ℝ) = 1 + (1:ℝ)/(1734768:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1734768:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1734768:ℝ))^(k+1) / (k+1)) = (9028257439321:ℝ)/(15661936615624298496:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (9028257439321:ℝ)/(15661936615624298496:ℝ) ≤ (576445792:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1734769:ℝ)/(1734768:ℝ))
      = Real.log (1 + (1:ℝ)/(1734768:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1734768:ℝ))^(k+1) / (k+1) := hL
    _ = (9028257439321:ℝ)/(15661936615624298496:ℝ) := hV
    _ ≤ (576445792:ℝ)/1000000000000000 := hle

example : Real.log ((1738129:ℝ)/(1738128:ℝ)) ≤ (575331457:ℝ)/1000000000000000 := by
  have hq : (1738129:ℝ)/(1738128:ℝ) = 1 + (1:ℝ)/(1738128:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1738128:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1738128:ℝ))^(k+1) / (k+1)) = (9063264225961:ℝ)/(15753117854172819456:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (9063264225961:ℝ)/(15753117854172819456:ℝ) ≤ (575331457:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1738129:ℝ)/(1738128:ℝ))
      = Real.log (1 + (1:ℝ)/(1738128:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1738128:ℝ))^(k+1) / (k+1) := hL
    _ = (9063264225961:ℝ)/(15753117854172819456:ℝ) := hV
    _ ≤ (575331457:ℝ)/1000000000000000 := hle

example : Real.log ((1741249:ℝ)/(1741248:ℝ)) ≤ (574300568:ℝ)/1000000000000000 := by
  have hq : (1741249:ℝ)/(1741248:ℝ) = 1 + (1:ℝ)/(1741248:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1741248:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1741248:ℝ))^(k+1) / (k+1)) = (9095831180641:ℝ)/(15838102399543934976:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (9095831180641:ℝ)/(15838102399543934976:ℝ) ≤ (574300568:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1741249:ℝ)/(1741248:ℝ))
      = Real.log (1 + (1:ℝ)/(1741248:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1741248:ℝ))^(k+1) / (k+1) := hL
    _ = (9095831180641:ℝ)/(15838102399543934976:ℝ) := hV
    _ ≤ (574300568:ℝ)/1000000000000000 := hle

example : Real.log ((1744517:ℝ)/(1744516:ℝ)) ≤ (573224732:ℝ)/1000000000000000 := by
  have hq : (1744517:ℝ)/(1744516:ℝ) = 1 + (1:ℝ)/(1744516:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1744516:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1744516:ℝ))^(k+1) / (k+1)) = (9130005605995:ℝ)/(15927445424750340288:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (9130005605995:ℝ)/(15927445424750340288:ℝ) ≤ (573224732:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1744517:ℝ)/(1744516:ℝ))
      = Real.log (1 + (1:ℝ)/(1744516:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1744516:ℝ))^(k+1) / (k+1) := hL
    _ = (9130005605995:ℝ)/(15927445424750340288:ℝ) := hV
    _ ≤ (573224732:ℝ)/1000000000000000 := hle

example : Real.log ((1747433:ℝ)/(1747432:ℝ)) ≤ (572268172:ℝ)/1000000000000000 := by
  have hq : (1747433:ℝ)/(1747432:ℝ) = 1 + (1:ℝ)/(1747432:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1747432:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1747432:ℝ))^(k+1) / (k+1)) = (9160553162725:ℝ)/(16007448314523016704:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (9160553162725:ℝ)/(16007448314523016704:ℝ) ≤ (572268172:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1747433:ℝ)/(1747432:ℝ))
      = Real.log (1 + (1:ℝ)/(1747432:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1747432:ℝ))^(k+1) / (k+1) := hL
    _ = (9160553162725:ℝ)/(16007448314523016704:ℝ) := hV
    _ ≤ (572268172:ℝ)/1000000000000000 := hle

example : Real.log ((1750319:ℝ)/(1750318:ℝ)) ≤ (571324592:ℝ)/1000000000000000 := by
  have hq : (1750319:ℝ)/(1750318:ℝ) = 1 + (1:ℝ)/(1750318:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1750318:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1750318:ℝ))^(k+1) / (k+1)) = (1148854584737:ℝ)/(2010861433474934037:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1148854584737:ℝ)/(2010861433474934037:ℝ) ≤ (571324592:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1750319:ℝ)/(1750318:ℝ))
      = Real.log (1 + (1:ℝ)/(1750318:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1750318:ℝ))^(k+1) / (k+1) := hL
    _ = (1148854584737:ℝ)/(2010861433474934037:ℝ) := hV
    _ ≤ (571324592:ℝ)/1000000000000000 := hle

example : Real.log ((1753403:ℝ)/(1753402:ℝ)) ≤ (570319708:ℝ)/1000000000000000 := by
  have hq : (1753403:ℝ)/(1753402:ℝ) = 1 + (1:ℝ)/(1753402:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1753402:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1753402:ℝ))^(k+1) / (k+1)) = (4611626545355:ℝ)/(8086037513691601212:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4611626545355:ℝ)/(8086037513691601212:ℝ) ≤ (570319708:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1753403:ℝ)/(1753402:ℝ))
      = Real.log (1 + (1:ℝ)/(1753402:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1753402:ℝ))^(k+1) / (k+1) := hL
    _ = (4611626545355:ℝ)/(8086037513691601212:ℝ) := hV
    _ ≤ (570319708:ℝ)/1000000000000000 := hle

example : Real.log ((1756519:ℝ)/(1756518:ℝ)) ≤ (569307982:ℝ)/1000000000000000 := by
  have hq : (1756519:ℝ)/(1756518:ℝ) = 1 + (1:ℝ)/(1756518:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1756518:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1756518:ℝ))^(k+1) / (k+1)) = (2314015954549:ℝ)/(4064611833460367874:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2314015954549:ℝ)/(4064611833460367874:ℝ) ≤ (569307982:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1756519:ℝ)/(1756518:ℝ))
      = Real.log (1 + (1:ℝ)/(1756518:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1756518:ℝ))^(k+1) / (k+1) := hL
    _ = (2314015954549:ℝ)/(4064611833460367874:ℝ) := hV
    _ ≤ (569307982:ℝ)/1000000000000000 := hle

example : Real.log ((1759607:ℝ)/(1759606:ℝ)) ≤ (568308882:ℝ)/1000000000000000 := by
  have hq : (1759607:ℝ)/(1759606:ℝ) = 1 + (1:ℝ)/(1759606:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1759606:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1759606:ℝ))^(k+1) / (k+1)) = (2322159296575:ℝ)/(4086086592288687762:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2322159296575:ℝ)/(4086086592288687762:ℝ) ≤ (568308882:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1759607:ℝ)/(1759606:ℝ))
      = Real.log (1 + (1:ℝ)/(1759606:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1759606:ℝ))^(k+1) / (k+1) := hL
    _ = (2322159296575:ℝ)/(4086086592288687762:ℝ) := hV
    _ ≤ (568308882:ℝ)/1000000000000000 := hle

example : Real.log ((1763089:ℝ)/(1763088:ℝ)) ≤ (567186504:ℝ)/1000000000000000 := by
  have hq : (1763089:ℝ)/(1763088:ℝ) = 1 + (1:ℝ)/(1763088:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1763088:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1763088:ℝ))^(k+1) / (k+1)) = (9325435242601:ℝ)/(16441567633724092416:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (9325435242601:ℝ)/(16441567633724092416:ℝ) ≤ (567186504:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1763089:ℝ)/(1763088:ℝ))
      = Real.log (1 + (1:ℝ)/(1763088:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1763088:ℝ))^(k+1) / (k+1) := hL
    _ = (9325435242601:ℝ)/(16441567633724092416:ℝ) := hV
    _ ≤ (567186504:ℝ)/1000000000000000 := hle

example : Real.log ((1766087:ℝ)/(1766086:ℝ)) ≤ (566223683:ℝ)/1000000000000000 := by
  have hq : (1766087:ℝ)/(1766086:ℝ) = 1 + (1:ℝ)/(1766086:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1766086:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1766086:ℝ))^(k+1) / (k+1)) = (2339294157265:ℝ)/(4131395830674483042:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2339294157265:ℝ)/(4131395830674483042:ℝ) ≤ (566223683:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1766087:ℝ)/(1766086:ℝ))
      = Real.log (1 + (1:ℝ)/(1766086:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1766086:ℝ))^(k+1) / (k+1) := hL
    _ = (2339294157265:ℝ)/(4131395830674483042:ℝ) := hV
    _ ≤ (566223683:ℝ)/1000000000000000 := hle

example : Real.log ((1769093:ℝ)/(1769092:ℝ)) ≤ (565261569:ℝ)/1000000000000000 := by
  have hq : (1769093:ℝ)/(1769092:ℝ) = 1 + (1:ℝ)/(1769092:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1769092:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1769092:ℝ))^(k+1) / (k+1)) = (9389056859755:ℝ)/(16610110072665680064:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (9389056859755:ℝ)/(16610110072665680064:ℝ) ≤ (565261569:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1769093:ℝ)/(1769092:ℝ))
      = Real.log (1 + (1:ℝ)/(1769092:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1769092:ℝ))^(k+1) / (k+1) := hL
    _ = (9389056859755:ℝ)/(16610110072665680064:ℝ) := hV
    _ ≤ (565261569:ℝ)/1000000000000000 := hle

example : Real.log ((1772359:ℝ)/(1772358:ℝ)) ≤ (564219938:ℝ)/1000000000000000 := by
  have hq : (1772359:ℝ)/(1772358:ℝ) = 1 + (1:ℝ)/(1772358:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1772358:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1772358:ℝ))^(k+1) / (k+1)) = (2355938995489:ℝ)/(4175568504136280034:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2355938995489:ℝ)/(4175568504136280034:ℝ) ≤ (564219938:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1772359:ℝ)/(1772358:ℝ))
      = Real.log (1 + (1:ℝ)/(1772358:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1772358:ℝ))^(k+1) / (k+1) := hL
    _ = (2355938995489:ℝ)/(4175568504136280034:ℝ) := hV
    _ ≤ (564219938:ℝ)/1000000000000000 := hle

example : Real.log ((1775317:ℝ)/(1775316:ℝ)) ≤ (563279845:ℝ)/1000000000000000 := by
  have hq : (1775317:ℝ)/(1775316:ℝ) = 1 + (1:ℝ)/(1775316:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1775316:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1775316:ℝ))^(k+1) / (k+1)) = (9455238036595:ℝ)/(16786040097794263488:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (9455238036595:ℝ)/(16786040097794263488:ℝ) ≤ (563279845:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1775317:ℝ)/(1775316:ℝ))
      = Real.log (1 + (1:ℝ)/(1775316:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1775316:ℝ))^(k+1) / (k+1) := hL
    _ = (9455238036595:ℝ)/(16786040097794263488:ℝ) := hV
    _ ≤ (563279845:ℝ)/1000000000000000 := hle

example : Real.log ((1778417:ℝ)/(1778416:ℝ)) ≤ (562297978:ℝ)/1000000000000000 := by
  have hq : (1778417:ℝ)/(1778416:ℝ) = 1 + (1:ℝ)/(1778416:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1778416:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1778416:ℝ))^(k+1) / (k+1)) = (9488287739545:ℝ)/(16874127472754085888:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (9488287739545:ℝ)/(16874127472754085888:ℝ) ≤ (562297978:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1778417:ℝ)/(1778416:ℝ))
      = Real.log (1 + (1:ℝ)/(1778416:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1778416:ℝ))^(k+1) / (k+1) := hL
    _ = (9488287739545:ℝ)/(16874127472754085888:ℝ) := hV
    _ ≤ (562297978:ℝ)/1000000000000000 := hle

example : Real.log ((1781407:ℝ)/(1781406:ℝ)) ≤ (561354190:ℝ)/1000000000000000 := by
  have hq : (1781407:ℝ)/(1781406:ℝ) = 1 + (1:ℝ)/(1781406:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1781406:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1781406:ℝ))^(k+1) / (k+1)) = (1190027417300:ℝ)/(2119922576356376781:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1190027417300:ℝ)/(2119922576356376781:ℝ) ≤ (561354190:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1781407:ℝ)/(1781406:ℝ))
      = Real.log (1 + (1:ℝ)/(1781406:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1781406:ℝ))^(k+1) / (k+1) := hL
    _ = (1190027417300:ℝ)/(2119922576356376781:ℝ) := hV
    _ ≤ (561354190:ℝ)/1000000000000000 := hle

example : Real.log ((1784567:ℝ)/(1784566:ℝ)) ≤ (560360179:ℝ)/1000000000000000 := by
  have hq : (1784567:ℝ)/(1784566:ℝ) = 1 + (1:ℝ)/(1784566:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1784566:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1784566:ℝ))^(k+1) / (k+1)) = (2388506187055:ℝ)/(4262448126460975122:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2388506187055:ℝ)/(4262448126460975122:ℝ) ≤ (560360179:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1784567:ℝ)/(1784566:ℝ))
      = Real.log (1 + (1:ℝ)/(1784566:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1784566:ℝ))^(k+1) / (k+1) := hL
    _ = (2388506187055:ℝ)/(4262448126460975122:ℝ) := hV
    _ ≤ (560360179:ℝ)/1000000000000000 := hle

example : Real.log ((1787659:ℝ)/(1787658:ℝ)) ≤ (559390959:ℝ)/1000000000000000 := by
  have hq : (1787659:ℝ)/(1787658:ℝ) = 1 + (1:ℝ)/(1787658:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1787658:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1787658:ℝ))^(k+1) / (k+1)) = (4793580346703:ℝ)/(8569284652216341468:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4793580346703:ℝ)/(8569284652216341468:ℝ) ≤ (559390959:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1787659:ℝ)/(1787658:ℝ))
      = Real.log (1 + (1:ℝ)/(1787658:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1787658:ℝ))^(k+1) / (k+1) := hL
    _ = (4793580346703:ℝ)/(8569284652216341468:ℝ) := hV
    _ ≤ (559390959:ℝ)/1000000000000000 := hle

