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

-- t276 GENERATED (gen_bridge_slice_t276.py, mode micro100): 100 prime instances.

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

example : Real.log ((23459:ℝ)/(23458:ℝ)) ≤ (42628471564:ℝ)/1000000000000000 := by
  have hq : (23459:ℝ)/(23458:ℝ) = 1 + (1:ℝ)/(23458:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(23458:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(23458:ℝ))^(k+1) / (k+1)) = (825399053:ℝ)/(19362623681868:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (825399053:ℝ)/(19362623681868:ℝ) ≤ (42628471564:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((23459:ℝ)/(23458:ℝ))
      = Real.log (1 + (1:ℝ)/(23458:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(23458:ℝ))^(k+1) / (k+1) := hL
    _ = (825399053:ℝ)/(19362623681868:ℝ) := hV
    _ ≤ (42628471564:ℝ)/1000000000000000 := hle

example : Real.log ((45307:ℝ)/(45306:ℝ)) ≤ (22071888142:ℝ)/1000000000000000 := by
  have hq : (45307:ℝ)/(45306:ℝ) = 1 + (1:ℝ)/(45306:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(45306:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(45306:ℝ))^(k+1) / (k+1)) = (3078916475:ℝ)/(139494929268924:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3078916475:ℝ)/(139494929268924:ℝ) ≤ (22071888142:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((45307:ℝ)/(45306:ℝ))
      = Real.log (1 + (1:ℝ)/(45306:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(45306:ℝ))^(k+1) / (k+1) := hL
    _ = (3078916475:ℝ)/(139494929268924:ℝ) := hV
    _ ≤ (22071888142:ℝ)/1000000000000000 := hle

example : Real.log ((68447:ℝ)/(68446:ℝ)) ≤ (14609950839:ℝ)/1000000000000000 := by
  have hq : (68447:ℝ)/(68446:ℝ) = 1 + (1:ℝ)/(68446:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(68446:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(68446:ℝ))^(k+1) / (k+1)) = (1756807760:ℝ)/(120247342342701:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1756807760:ℝ)/(120247342342701:ℝ) ≤ (14609950839:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((68447:ℝ)/(68446:ℝ))
      = Real.log (1 + (1:ℝ)/(68446:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(68446:ℝ))^(k+1) / (k+1) := hL
    _ = (1756807760:ℝ)/(120247342342701:ℝ) := hV
    _ ≤ (14609950839:ℝ)/1000000000000000 := hle

example : Real.log ((92219:ℝ)/(92218:ℝ)) ≤ (10843811167:ℝ)/1000000000000000 := by
  have hq : (92219:ℝ)/(92218:ℝ) = 1 + (1:ℝ)/(92218:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(92218:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(92218:ℝ))^(k+1) / (k+1)) = (12756170123:ℝ)/(1176354874476348:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (12756170123:ℝ)/(1176354874476348:ℝ) ≤ (10843811167:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((92219:ℝ)/(92218:ℝ))
      = Real.log (1 + (1:ℝ)/(92218:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(92218:ℝ))^(k+1) / (k+1) := hL
    _ = (12756170123:ℝ)/(1176354874476348:ℝ) := hV
    _ ≤ (10843811167:ℝ)/1000000000000000 := hle

example : Real.log ((116639:ℝ)/(116638:ℝ)) ≤ (8573498460:ℝ)/1000000000000000 := by
  have hq : (116639:ℝ)/(116638:ℝ) = 1 + (1:ℝ)/(116638:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(116638:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(116638:ℝ))^(k+1) / (k+1)) = (5101636772:ℝ)/(595047260627277:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5101636772:ℝ)/(595047260627277:ℝ) ≤ (8573498460:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((116639:ℝ)/(116638:ℝ))
      = Real.log (1 + (1:ℝ)/(116638:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(116638:ℝ))^(k+1) / (k+1) := hL
    _ = (5101636772:ℝ)/(595047260627277:ℝ) := hV
    _ ≤ (8573498460:ℝ)/1000000000000000 := hle

example : Real.log ((141269:ℝ)/(141268:ℝ)) ≤ (7078718895:ℝ)/1000000000000000 := by
  have hq : (141269:ℝ)/(141268:ℝ) = 1 + (1:ℝ)/(141268:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(141268:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(141268:ℝ))^(k+1) / (k+1)) = (59869731571:ℝ)/(8457707174402496:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (59869731571:ℝ)/(8457707174402496:ℝ) ≤ (7078718895:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((141269:ℝ)/(141268:ℝ))
      = Real.log (1 + (1:ℝ)/(141268:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(141268:ℝ))^(k+1) / (k+1) := hL
    _ = (59869731571:ℝ)/(8457707174402496:ℝ) := hV
    _ ≤ (7078718895:ℝ)/1000000000000000 := hle

example : Real.log ((166667:ℝ)/(166666:ℝ)) ≤ (6000006002:ℝ)/1000000000000000 := by
  have hq : (166667:ℝ)/(166666:ℝ) = 1 + (1:ℝ)/(166666:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(166666:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(166666:ℝ))^(k+1) / (k+1)) = (41666208335:ℝ)/(6944361111444444:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (41666208335:ℝ)/(6944361111444444:ℝ) ≤ (6000006002:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((166667:ℝ)/(166666:ℝ))
      = Real.log (1 + (1:ℝ)/(166666:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(166666:ℝ))^(k+1) / (k+1) := hL
    _ = (41666208335:ℝ)/(6944361111444444:ℝ) := hV
    _ ≤ (6000006002:ℝ)/1000000000000000 := hle

example : Real.log ((191773:ℝ)/(191772:ℝ)) ≤ (5214511988:ℝ)/1000000000000000 := by
  have hq : (191773:ℝ)/(191772:ℝ) = 1 + (1:ℝ)/(191772:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(191772:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(191772:ℝ))^(k+1) / (k+1)) = (110329212295:ℝ)/(21158108864794944:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (110329212295:ℝ)/(21158108864794944:ℝ) ≤ (5214511988:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((191773:ℝ)/(191772:ℝ))
      = Real.log (1 + (1:ℝ)/(191772:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(191772:ℝ))^(k+1) / (k+1) := hL
    _ = (110329212295:ℝ)/(21158108864794944:ℝ) := hV
    _ ≤ (5214511988:ℝ)/1000000000000000 := hle

example : Real.log ((217463:ℝ)/(217462:ℝ)) ≤ (4598493995:ℝ)/1000000000000000 := by
  have hq : (217463:ℝ)/(217462:ℝ) = 1 + (1:ℝ)/(217462:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(217462:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(217462:ℝ))^(k+1) / (k+1)) = (35467209535:ℝ)/(7712788053491346:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (35467209535:ℝ)/(7712788053491346:ℝ) ≤ (4598493995:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((217463:ℝ)/(217462:ℝ))
      = Real.log (1 + (1:ℝ)/(217462:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(217462:ℝ))^(k+1) / (k+1) := hL
    _ = (35467209535:ℝ)/(7712788053491346:ℝ) := hV
    _ ≤ (4598493995:ℝ)/1000000000000000 := hle

example : Real.log ((243533:ℝ)/(243532:ℝ)) ≤ (4106228123:ℝ)/1000000000000000 := by
  have hq : (243533:ℝ)/(243532:ℝ) = 1 + (1:ℝ)/(243532:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(243532:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(243532:ℝ))^(k+1) / (k+1)) = (177923139775:ℝ)/(43330067037194304:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (177923139775:ℝ)/(43330067037194304:ℝ) ≤ (4106228123:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((243533:ℝ)/(243532:ℝ))
      = Real.log (1 + (1:ℝ)/(243532:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(243532:ℝ))^(k+1) / (k+1) := hL
    _ = (177923139775:ℝ)/(43330067037194304:ℝ) := hV
    _ ≤ (4106228123:ℝ)/1000000000000000 := hle

example : Real.log ((269663:ℝ)/(269662:ℝ)) ≤ (3708339129:ℝ)/1000000000000000 := by
  have hq : (269663:ℝ)/(269662:ℝ) = 1 + (1:ℝ)/(269662:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(269662:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(269662:ℝ))^(k+1) / (k+1)) = (27269047280:ℝ)/(7353439462134573:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (27269047280:ℝ)/(7353439462134573:ℝ) ≤ (3708339129:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((269663:ℝ)/(269662:ℝ))
      = Real.log (1 + (1:ℝ)/(269662:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(269662:ℝ))^(k+1) / (k+1) := hL
    _ = (27269047280:ℝ)/(7353439462134573:ℝ) := hV
    _ ≤ (3708339129:ℝ)/1000000000000000 := hle

example : Real.log ((296183:ℝ)/(296182:ℝ)) ≤ (3376296710:ℝ)/1000000000000000 := by
  have hq : (296183:ℝ)/(296182:ℝ) = 1 + (1:ℝ)/(296182:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(296182:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(296182:ℝ))^(k+1) / (k+1)) = (65792721775:ℝ)/(19486652817105426:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (65792721775:ℝ)/(19486652817105426:ℝ) ≤ (3376296710:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((296183:ℝ)/(296182:ℝ))
      = Real.log (1 + (1:ℝ)/(296182:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(296182:ℝ))^(k+1) / (k+1) := hL
    _ = (65792721775:ℝ)/(19486652817105426:ℝ) := hV
    _ ≤ (3376296710:ℝ)/1000000000000000 := hle

example : Real.log ((322549:ℝ)/(322548:ℝ)) ≤ (3100308947:ℝ)/1000000000000000 := by
  have hq : (322549:ℝ)/(322548:ℝ) = 1 + (1:ℝ)/(322548:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(322548:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(322548:ℝ))^(k+1) / (k+1)) = (312111153091:ℝ)/(100670984262691776:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (312111153091:ℝ)/(100670984262691776:ℝ) ≤ (3100308947:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((322549:ℝ)/(322548:ℝ))
      = Real.log (1 + (1:ℝ)/(322548:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(322548:ℝ))^(k+1) / (k+1) := hL
    _ = (312111153091:ℝ)/(100670984262691776:ℝ) := hV
    _ ≤ (3100308947:ℝ)/1000000000000000 := hle

example : Real.log ((349379:ℝ)/(349378:ℝ)) ≤ (2862225353:ℝ)/1000000000000000 := by
  have hq : (349379:ℝ)/(349378:ℝ) = 1 + (1:ℝ)/(349378:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(349378:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(349378:ℝ))^(k+1) / (k+1)) = (183097218293:ℝ)/(63970231481337228:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (183097218293:ℝ)/(63970231481337228:ℝ) ≤ (2862225353:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((349379:ℝ)/(349378:ℝ))
      = Real.log (1 + (1:ℝ)/(349378:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(349378:ℝ))^(k+1) / (k+1) := hL
    _ = (183097218293:ℝ)/(63970231481337228:ℝ) := hV
    _ ≤ (2862225353:ℝ)/1000000000000000 := hle

example : Real.log ((376529:ℝ)/(376528:ℝ)) ≤ (2655841458:ℝ)/1000000000000000 := by
  have hq : (376529:ℝ)/(376528:ℝ) = 1 + (1:ℝ)/(376528:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(376528:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(376528:ℝ))^(k+1) / (k+1)) = (425319439561:ℝ)/(160144890598649856:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (425319439561:ℝ)/(160144890598649856:ℝ) ≤ (2655841458:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((376529:ℝ)/(376528:ℝ))
      = Real.log (1 + (1:ℝ)/(376528:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(376528:ℝ))^(k+1) / (k+1) := hL
    _ = (425319439561:ℝ)/(160144890598649856:ℝ) := hV
    _ ≤ (2655841458:ℝ)/1000000000000000 := hle

example : Real.log ((403687:ℝ)/(403686:ℝ)) ≤ (2477169785:ℝ)/1000000000000000 := by
  have hq : (403687:ℝ)/(403686:ℝ) = 1 + (1:ℝ)/(403686:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(403686:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(403686:ℝ))^(k+1) / (k+1)) = (122221638565:ℝ)/(49339225496544642:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (122221638565:ℝ)/(49339225496544642:ℝ) ≤ (2477169785:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((403687:ℝ)/(403686:ℝ))
      = Real.log (1 + (1:ℝ)/(403686:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(403686:ℝ))^(k+1) / (k+1) := hL
    _ = (122221638565:ℝ)/(49339225496544642:ℝ) := hV
    _ ≤ (2477169785:ℝ)/1000000000000000 := hle

example : Real.log ((430987:ℝ)/(430986:ℝ)) ≤ (2320258293:ℝ)/1000000000000000 := by
  have hq : (430987:ℝ)/(430986:ℝ) = 1 + (1:ℝ)/(430986:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(430986:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(430986:ℝ))^(k+1) / (k+1)) = (278623075055:ℝ)/(120082783937137884:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (278623075055:ℝ)/(120082783937137884:ℝ) ≤ (2320258293:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((430987:ℝ)/(430986:ℝ))
      = Real.log (1 + (1:ℝ)/(430986:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(430986:ℝ))^(k+1) / (k+1) := hL
    _ = (278623075055:ℝ)/(120082783937137884:ℝ) := hV
    _ ≤ (2320258293:ℝ)/1000000000000000 := hle

example : Real.log ((458357:ℝ)/(458356:ℝ)) ≤ (2181707908:ℝ)/1000000000000000 := by
  have hq : (458357:ℝ)/(458356:ℝ) = 1 + (1:ℝ)/(458356:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(458356:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(458356:ℝ))^(k+1) / (k+1)) = (630269980675:ℝ)/(288888342397146048:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (630269980675:ℝ)/(288888342397146048:ℝ) ≤ (2181707908:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((458357:ℝ)/(458356:ℝ))
      = Real.log (1 + (1:ℝ)/(458356:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(458356:ℝ))^(k+1) / (k+1) := hL
    _ = (630269980675:ℝ)/(288888342397146048:ℝ) := hV
    _ ≤ (2181707908:ℝ)/1000000000000000 := hle

example : Real.log ((486103:ℝ)/(486102:ℝ)) ≤ (2057179300:ℝ)/1000000000000000 := by
  have hq : (486103:ℝ)/(486102:ℝ) = 1 + (1:ℝ)/(486102:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(486102:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(486102:ℝ))^(k+1) / (k+1)) = (177221183515:ℝ)/(86147660359569906:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (177221183515:ℝ)/(86147660359569906:ℝ) ≤ (2057179300:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((486103:ℝ)/(486102:ℝ))
      = Real.log (1 + (1:ℝ)/(486102:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(486102:ℝ))^(k+1) / (k+1) := hL
    _ = (177221183515:ℝ)/(86147660359569906:ℝ) := hV
    _ ≤ (2057179300:ℝ)/1000000000000000 := hle

example : Real.log ((513529:ℝ)/(513528:ℝ)) ≤ (1947311592:ℝ)/1000000000000000 := by
  have hq : (513529:ℝ)/(513528:ℝ) = 1 + (1:ℝ)/(513528:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(513528:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(513528:ℝ))^(k+1) / (k+1)) = (791132250061:ℝ)/(406268957675321856:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (791132250061:ℝ)/(406268957675321856:ℝ) ≤ (1947311592:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((513529:ℝ)/(513528:ℝ))
      = Real.log (1 + (1:ℝ)/(513528:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(513528:ℝ))^(k+1) / (k+1) := hL
    _ = (791132250061:ℝ)/(406268957675321856:ℝ) := hV
    _ ≤ (1947311592:ℝ)/1000000000000000 := hle

example : Real.log ((541283:ℝ)/(541282:ℝ)) ≤ (1847464126:ℝ)/1000000000000000 := by
  have hq : (541283:ℝ)/(541282:ℝ) = 1 + (1:ℝ)/(541282:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(541282:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(541282:ℝ))^(k+1) / (k+1)) = (439478899325:ℝ)/(237882237323816652:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (439478899325:ℝ)/(237882237323816652:ℝ) ≤ (1847464126:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((541283:ℝ)/(541282:ℝ))
      = Real.log (1 + (1:ℝ)/(541282:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(541282:ℝ))^(k+1) / (k+1) := hL
    _ = (439478899325:ℝ)/(237882237323816652:ℝ) := hV
    _ ≤ (1847464126:ℝ)/1000000000000000 := hle

example : Real.log ((569369:ℝ)/(569368:ℝ)) ≤ (1756331797:ℝ)/1000000000000000 := by
  have hq : (569369:ℝ)/(569368:ℝ) = 1 + (1:ℝ)/(569368:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(569368:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(569368:ℝ))^(k+1) / (k+1)) = (972538904221:ℝ)/(553733017087812096:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (972538904221:ℝ)/(553733017087812096:ℝ) ≤ (1756331797:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((569369:ℝ)/(569368:ℝ))
      = Real.log (1 + (1:ℝ)/(569368:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(569368:ℝ))^(k+1) / (k+1) := hL
    _ = (972538904221:ℝ)/(553733017087812096:ℝ) := hV
    _ ≤ (1756331797:ℝ)/1000000000000000 := hle

example : Real.log ((596737:ℝ)/(596736:ℝ)) ≤ (1675781523:ℝ)/1000000000000000 := by
  have hq : (596737:ℝ)/(596736:ℝ) = 1 + (1:ℝ)/(596736:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(596736:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(596736:ℝ))^(k+1) / (k+1)) = (1068280665985:ℝ)/(637482065637408768:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1068280665985:ℝ)/(637482065637408768:ℝ) ≤ (1675781523:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((596737:ℝ)/(596736:ℝ))
      = Real.log (1 + (1:ℝ)/(596736:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(596736:ℝ))^(k+1) / (k+1) := hL
    _ = (1068280665985:ℝ)/(637482065637408768:ℝ) := hV
    _ ≤ (1675781523:ℝ)/1000000000000000 := hle

example : Real.log ((624467:ℝ)/(624466:ℝ)) ≤ (1601366928:ℝ)/1000000000000000 := by
  have hq : (624467:ℝ)/(624466:ℝ) = 1 + (1:ℝ)/(624466:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(624466:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(624466:ℝ))^(k+1) / (k+1)) = (584936209385:ℝ)/(365273067397840044:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (584936209385:ℝ)/(365273067397840044:ℝ) ≤ (1601366928:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((624467:ℝ)/(624466:ℝ))
      = Real.log (1 + (1:ℝ)/(624466:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(624466:ℝ))^(k+1) / (k+1) := hL
    _ = (584936209385:ℝ)/(365273067397840044:ℝ) := hV
    _ ≤ (1601366928:ℝ)/1000000000000000 := hle

example : Real.log ((652787:ℝ)/(652786:ℝ)) ≤ (1531894426:ℝ)/1000000000000000 := by
  have hq : (652787:ℝ)/(652786:ℝ) = 1 + (1:ℝ)/(652786:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(652786:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(652786:ℝ))^(k+1) / (k+1)) = (639193853105:ℝ)/(417257118189845484:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (639193853105:ℝ)/(417257118189845484:ℝ) ≤ (1531894426:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((652787:ℝ)/(652786:ℝ))
      = Real.log (1 + (1:ℝ)/(652786:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(652786:ℝ))^(k+1) / (k+1) := hL
    _ = (639193853105:ℝ)/(417257118189845484:ℝ) := hV
    _ ≤ (1531894426:ℝ)/1000000000000000 := hle

example : Real.log ((680989:ℝ)/(680988:ℝ)) ≤ (1468453580:ℝ)/1000000000000000 := by
  have hq : (680989:ℝ)/(680988:ℝ) = 1 + (1:ℝ)/(680988:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(680988:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(680988:ℝ))^(k+1) / (k+1)) = (1391232946951:ℝ)/(947413637694570816:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1391232946951:ℝ)/(947413637694570816:ℝ) ≤ (1468453580:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((680989:ℝ)/(680988:ℝ))
      = Real.log (1 + (1:ℝ)/(680988:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(680988:ℝ))^(k+1) / (k+1) := hL
    _ = (1391232946951:ℝ)/(947413637694570816:ℝ) := hV
    _ ≤ (1468453580:ℝ)/1000000000000000 := hle

example : Real.log ((709097:ℝ)/(709096:ℝ)) ≤ (1410245293:ℝ)/1000000000000000 := by
  have hq : (709097:ℝ)/(709096:ℝ) = 1 + (1:ℝ)/(709096:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(709096:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(709096:ℝ))^(k+1) / (k+1)) = (1508450348005:ℝ)/(1069636862193950208:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1508450348005:ℝ)/(1069636862193950208:ℝ) ≤ (1410245293:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((709097:ℝ)/(709096:ℝ))
      = Real.log (1 + (1:ℝ)/(709096:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(709096:ℝ))^(k+1) / (k+1) := hL
    _ = (1508450348005:ℝ)/(1069636862193950208:ℝ) := hV
    _ ≤ (1410245293:ℝ)/1000000000000000 := hle

example : Real.log ((737479:ℝ)/(737478:ℝ)) ≤ (1355971735:ℝ)/1000000000000000 := by
  have hq : (737479:ℝ)/(737478:ℝ) = 1 + (1:ℝ)/(737478:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(737478:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(737478:ℝ))^(k+1) / (k+1)) = (407905073809:ℝ)/(300821221975004514:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (407905073809:ℝ)/(300821221975004514:ℝ) ≤ (1355971735:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((737479:ℝ)/(737478:ℝ))
      = Real.log (1 + (1:ℝ)/(737478:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(737478:ℝ))^(k+1) / (k+1) := hL
    _ = (407905073809:ℝ)/(300821221975004514:ℝ) := hV
    _ ≤ (1355971735:ℝ)/1000000000000000 := hle

example : Real.log ((765913:ℝ)/(765912:ℝ)) ≤ (1305632172:ℝ)/1000000000000000 := by
  have hq : (765913:ℝ)/(765912:ℝ) = 1 + (1:ℝ)/(765912:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(765912:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(765912:ℝ))^(k+1) / (k+1)) = (1759862426365:ℝ)/(1347900630633091584:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1759862426365:ℝ)/(1347900630633091584:ℝ) ≤ (1305632172:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((765913:ℝ)/(765912:ℝ))
      = Real.log (1 + (1:ℝ)/(765912:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(765912:ℝ))^(k+1) / (k+1) := hL
    _ = (1759862426365:ℝ)/(1347900630633091584:ℝ) := hV
    _ ≤ (1305632172:ℝ)/1000000000000000 := hle

example : Real.log ((794383:ℝ)/(794382:ℝ)) ≤ (1258839415:ℝ)/1000000000000000 := by
  have hq : (794383:ℝ)/(794382:ℝ) = 1 + (1:ℝ)/(794382:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(794382:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(794382:ℝ))^(k+1) / (k+1)) = (236640886775:ℝ)/(187983379238516613:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (236640886775:ℝ)/(187983379238516613:ℝ) ≤ (1258839415:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((794383:ℝ)/(794382:ℝ))
      = Real.log (1 + (1:ℝ)/(794382:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(794382:ℝ))^(k+1) / (k+1) := hL
    _ = (236640886775:ℝ)/(187983379238516613:ℝ) := hV
    _ ≤ (1258839415:ℝ)/1000000000000000 := hle

example : Real.log ((823219:ℝ)/(823218:ℝ)) ≤ (1214744325:ℝ)/1000000000000000 := by
  have hq : (823219:ℝ)/(823218:ℝ) = 1 + (1:ℝ)/(823218:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(823218:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(823218:ℝ))^(k+1) / (k+1)) = (1016531195873:ℝ)/(836827286269674348:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1016531195873:ℝ)/(836827286269674348:ℝ) ≤ (1214744325:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((823219:ℝ)/(823218:ℝ))
      = Real.log (1 + (1:ℝ)/(823218:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(823218:ℝ))^(k+1) / (k+1) := hL
    _ = (1016531195873:ℝ)/(836827286269674348:ℝ) := hV
    _ ≤ (1214744325:ℝ)/1000000000000000 := hle

example : Real.log ((851899:ℝ)/(851898:ℝ)) ≤ (1173848764:ℝ)/1000000000000000 := by
  have hq : (851899:ℝ)/(851898:ℝ) = 1 + (1:ℝ)/(851898:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(851898:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(851898:ℝ))^(k+1) / (k+1)) = (1088594664683:ℝ)/(927372161951344188:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1088594664683:ℝ)/(927372161951344188:ℝ) ≤ (1173848764:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((851899:ℝ)/(851898:ℝ))
      = Real.log (1 + (1:ℝ)/(851898:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(851898:ℝ))^(k+1) / (k+1) := hL
    _ = (1088594664683:ℝ)/(927372161951344188:ℝ) := hV
    _ ≤ (1173848764:ℝ)/1000000000000000 := hle

example : Real.log ((880367:ℝ)/(880366:ℝ)) ≤ (1135890565:ℝ)/1000000000000000 := by
  have hq : (880367:ℝ)/(880366:ℝ) = 1 + (1:ℝ)/(880366:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(880366:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(880366:ℝ))^(k+1) / (k+1)) = (290641445165:ℝ)/(255870991834825461:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (290641445165:ℝ)/(255870991834825461:ℝ) ≤ (1135890565:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((880367:ℝ)/(880366:ℝ))
      = Real.log (1 + (1:ℝ)/(880366:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(880366:ℝ))^(k+1) / (k+1) := hL
    _ = (290641445165:ℝ)/(255870991834825461:ℝ) := hV
    _ ≤ (1135890565:ℝ)/1000000000000000 := hle

example : Real.log ((909289:ℝ)/(909288:ℝ)) ≤ (1099760968:ℝ)/1000000000000000 := by
  have hq : (909289:ℝ)/(909288:ℝ) = 1 + (1:ℝ)/(909288:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(909288:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(909288:ℝ))^(k+1) / (k+1)) = (2480412636901:ℝ)/(2255410685988527616:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2480412636901:ℝ)/(2255410685988527616:ℝ) ≤ (1099760968:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((909289:ℝ)/(909288:ℝ))
      = Real.log (1 + (1:ℝ)/(909288:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(909288:ℝ))^(k+1) / (k+1) := hL
    _ = (2480412636901:ℝ)/(2255410685988527616:ℝ) := hV
    _ ≤ (1099760968:ℝ)/1000000000000000 := hle

example : Real.log ((938309:ℝ)/(938308:ℝ)) ≤ (1065747567:ℝ)/1000000000000000 := by
  have hq : (938309:ℝ)/(938308:ℝ) = 1 + (1:ℝ)/(938308:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(938308:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(938308:ℝ))^(k+1) / (k+1)) = (2641264301131:ℝ)/(2478320744497542336:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2641264301131:ℝ)/(2478320744497542336:ℝ) ≤ (1065747567:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((938309:ℝ)/(938308:ℝ))
      = Real.log (1 + (1:ℝ)/(938308:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(938308:ℝ))^(k+1) / (k+1) := hL
    _ = (2641264301131:ℝ)/(2478320744497542336:ℝ) := hV
    _ ≤ (1065747567:ℝ)/1000000000000000 := hle

example : Real.log ((967819:ℝ)/(967818:ℝ)) ≤ (1033251587:ℝ)/1000000000000000 := by
  have hq : (967819:ℝ)/(967818:ℝ) = 1 + (1:ℝ)/(967818:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(967818:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(967818:ℝ))^(k+1) / (k+1)) = (1405006795823:ℝ)/(1359791569623101148:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1405006795823:ℝ)/(1359791569623101148:ℝ) ≤ (1033251587:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((967819:ℝ)/(967818:ℝ))
      = Real.log (1 + (1:ℝ)/(967818:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(967818:ℝ))^(k+1) / (k+1) := hL
    _ = (1405006795823:ℝ)/(1359791569623101148:ℝ) := hV
    _ ≤ (1033251587:ℝ)/1000000000000000 := hle

example : Real.log ((997219:ℝ)/(997218:ℝ)) ≤ (1002789260:ℝ)/1000000000000000 := by
  have hq : (997219:ℝ)/(997218:ℝ) = 1 + (1:ℝ)/(997218:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(997218:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(997218:ℝ))^(k+1) / (k+1)) = (1491664861373:ℝ)/(1487515795560966348:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1491664861373:ℝ)/(1487515795560966348:ℝ) ≤ (1002789260:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((997219:ℝ)/(997218:ℝ))
      = Real.log (1 + (1:ℝ)/(997218:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(997218:ℝ))^(k+1) / (k+1) := hL
    _ = (1491664861373:ℝ)/(1487515795560966348:ℝ) := hV
    _ ≤ (1002789260:ℝ)/1000000000000000 := hle

example : Real.log ((1025803:ℝ)/(1025802:ℝ)) ≤ (974846524:ℝ)/1000000000000000 := by
  have hq : (1025803:ℝ)/(1025802:ℝ) = 1 + (1:ℝ)/(1025802:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1025802:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1025802:ℝ))^(k+1) / (k+1)) = (1578403845455:ℝ)/(1619130610677224412:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1578403845455:ℝ)/(1619130610677224412:ℝ) ≤ (974846524:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1025803:ℝ)/(1025802:ℝ))
      = Real.log (1 + (1:ℝ)/(1025802:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1025802:ℝ))^(k+1) / (k+1) := hL
    _ = (1578403845455:ℝ)/(1619130610677224412:ℝ) := hV
    _ ≤ (974846524:ℝ)/1000000000000000 := hle

example : Real.log ((1055189:ℝ)/(1055188:ℝ)) ≤ (947697972:ℝ)/1000000000000000 := by
  have hq : (1055189:ℝ)/(1055188:ℝ) = 1 + (1:ℝ)/(1055188:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1055188:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1055188:ℝ))^(k+1) / (k+1)) = (3340263563251:ℝ)/(3524607698911214016:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3340263563251:ℝ)/(3524607698911214016:ℝ) ≤ (947697972:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1055189:ℝ)/(1055188:ℝ))
      = Real.log (1 + (1:ℝ)/(1055188:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1055188:ℝ))^(k+1) / (k+1) := hL
    _ = (3340263563251:ℝ)/(3524607698911214016:ℝ) := hV
    _ ≤ (947697972:ℝ)/1000000000000000 := hle

example : Real.log ((1084493:ℝ)/(1084492:ℝ)) ≤ (922090288:ℝ)/1000000000000000 := by
  have hq : (1084493:ℝ)/(1084492:ℝ) = 1 + (1:ℝ)/(1084492:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1084492:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1084492:ℝ))^(k+1) / (k+1)) = (3528367067455:ℝ)/(3826487621901670464:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3528367067455:ℝ)/(3826487621901670464:ℝ) ≤ (922090288:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1084493:ℝ)/(1084492:ℝ))
      = Real.log (1 + (1:ℝ)/(1084492:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1084492:ℝ))^(k+1) / (k+1) := hL
    _ = (3528367067455:ℝ)/(3826487621901670464:ℝ) := hV
    _ ≤ (922090288:ℝ)/1000000000000000 := hle

example : Real.log ((1113257:ℝ)/(1113256:ℝ)) ≤ (898265585:ℝ)/1000000000000000 := by
  have hq : (1113257:ℝ)/(1113256:ℝ) = 1 + (1:ℝ)/(1113256:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1113256:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1113256:ℝ))^(k+1) / (k+1)) = (3718015094725:ℝ)/(4139104471300443648:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3718015094725:ℝ)/(4139104471300443648:ℝ) ≤ (898265585:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1113257:ℝ)/(1113256:ℝ))
      = Real.log (1 + (1:ℝ)/(1113256:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1113256:ℝ))^(k+1) / (k+1) := hL
    _ = (3718015094725:ℝ)/(4139104471300443648:ℝ) := hV
    _ ≤ (898265585:ℝ)/1000000000000000 := hle

example : Real.log ((1142837:ℝ)/(1142836:ℝ)) ≤ (875015806:ℝ)/1000000000000000 := by
  have hq : (1142837:ℝ)/(1142836:ℝ) = 1 + (1:ℝ)/(1142836:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1142836:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1142836:ℝ))^(k+1) / (k+1)) = (3918220654435:ℝ)/(4477885578941919168:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3918220654435:ℝ)/(4477885578941919168:ℝ) ≤ (875015806:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1142837:ℝ)/(1142836:ℝ))
      = Real.log (1 + (1:ℝ)/(1142836:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1142836:ℝ))^(k+1) / (k+1) := hL
    _ = (3918220654435:ℝ)/(4477885578941919168:ℝ) := hV
    _ ≤ (875015806:ℝ)/1000000000000000 := hle

example : Real.log ((1172009:ℝ)/(1172008:ℝ)) ≤ (853236134:ℝ)/1000000000000000 := by
  have hq : (1172009:ℝ)/(1172008:ℝ) = 1 + (1:ℝ)/(1172008:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1172008:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1172008:ℝ))^(k+1) / (k+1)) = (4120806498181:ℝ)/(4829620242723073536:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4120806498181:ℝ)/(4829620242723073536:ℝ) ≤ (853236134:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1172009:ℝ)/(1172008:ℝ))
      = Real.log (1 + (1:ℝ)/(1172008:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1172008:ℝ))^(k+1) / (k+1) := hL
    _ = (4120806498181:ℝ)/(4829620242723073536:ℝ) := hV
    _ ≤ (853236134:ℝ)/1000000000000000 := hle

example : Real.log ((1201043:ℝ)/(1201042:ℝ)) ≤ (832610005:ℝ)/1000000000000000 := by
  have hq : (1201043:ℝ)/(1201042:ℝ) = 1 + (1:ℝ)/(1201042:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1201042:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1201042:ℝ))^(k+1) / (k+1)) = (2163751927865:ℝ)/(2598758024822649132:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2163751927865:ℝ)/(2598758024822649132:ℝ) ≤ (832610005:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1201043:ℝ)/(1201042:ℝ))
      = Real.log (1 + (1:ℝ)/(1201042:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1201042:ℝ))^(k+1) / (k+1) := hL
    _ = (2163751927865:ℝ)/(2598758024822649132:ℝ) := hV
    _ ≤ (832610005:ℝ)/1000000000000000 := hle

example : Real.log ((1230233:ℝ)/(1230232:ℝ)) ≤ (812854482:ℝ)/1000000000000000 := by
  have hq : (1230233:ℝ)/(1230232:ℝ) = 1 + (1:ℝ)/(1230232:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1230232:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1230232:ℝ))^(k+1) / (k+1)) = (4540410476125:ℝ)/(5585760531069141504:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4540410476125:ℝ)/(5585760531069141504:ℝ) ≤ (812854482:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1230233:ℝ)/(1230232:ℝ))
      = Real.log (1 + (1:ℝ)/(1230232:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1230232:ℝ))^(k+1) / (k+1) := hL
    _ = (4540410476125:ℝ)/(5585760531069141504:ℝ) := hV
    _ ≤ (812854482:ℝ)/1000000000000000 := hle

example : Real.log ((1259899:ℝ)/(1259898:ℝ)) ≤ (793714733:ℝ)/1000000000000000 := by
  have hq : (1259899:ℝ)/(1259898:ℝ) = 1 + (1:ℝ)/(1259898:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1259898:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1259898:ℝ))^(k+1) / (k+1)) = (2381013510683:ℝ)/(2999835350589088188:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2381013510683:ℝ)/(2999835350589088188:ℝ) ≤ (793714733:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1259899:ℝ)/(1259898:ℝ))
      = Real.log (1 + (1:ℝ)/(1259898:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1259898:ℝ))^(k+1) / (k+1) := hL
    _ = (2381013510683:ℝ)/(2999835350589088188:ℝ) := hV
    _ ≤ (793714733:ℝ)/1000000000000000 := hle

example : Real.log ((1289513:ℝ)/(1289512:ℝ)) ≤ (775486862:ℝ)/1000000000000000 := by
  have hq : (1289513:ℝ)/(1289512:ℝ) = 1 + (1:ℝ)/(1289512:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1289512:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1289512:ℝ))^(k+1) / (k+1)) = (4988521660165:ℝ)/(6432761037303197184:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4988521660165:ℝ)/(6432761037303197184:ℝ) ≤ (775486862:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1289513:ℝ)/(1289512:ℝ))
      = Real.log (1 + (1:ℝ)/(1289512:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1289512:ℝ))^(k+1) / (k+1) := hL
    _ = (4988521660165:ℝ)/(6432761037303197184:ℝ) := hV
    _ ≤ (775486862:ℝ)/1000000000000000 := hle

example : Real.log ((1319443:ℝ)/(1319442:ℝ)) ≤ (757895855:ℝ)/1000000000000000 := by
  have hq : (1319443:ℝ)/(1319442:ℝ) = 1 + (1:ℝ)/(1319442:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1319442:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1319442:ℝ))^(k+1) / (k+1)) = (2611389797465:ℝ)/(3445578682841548332:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2611389797465:ℝ)/(3445578682841548332:ℝ) ≤ (757895855:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1319443:ℝ)/(1319442:ℝ))
      = Real.log (1 + (1:ℝ)/(1319442:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1319442:ℝ))^(k+1) / (k+1) := hL
    _ = (2611389797465:ℝ)/(3445578682841548332:ℝ) := hV
    _ ≤ (757895855:ℝ)/1000000000000000 := hle

example : Real.log ((1349317:ℝ)/(1349316:ℝ)) ≤ (741115967:ℝ)/1000000000000000 := by
  have hq : (1349317:ℝ)/(1349316:ℝ) = 1 + (1:ℝ)/(1349316:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1349316:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1349316:ℝ))^(k+1) / (k+1)) = (5461958979595:ℝ)/(7369911373490359488:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (5461958979595:ℝ)/(7369911373490359488:ℝ) ≤ (741115967:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1349317:ℝ)/(1349316:ℝ))
      = Real.log (1 + (1:ℝ)/(1349316:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1349316:ℝ))^(k+1) / (k+1) := hL
    _ = (5461958979595:ℝ)/(7369911373490359488:ℝ) := hV
    _ ≤ (741115967:ℝ)/1000000000000000 := hle

example : Real.log ((1378859:ℝ)/(1378858:ℝ)) ≤ (725237580:ℝ)/1000000000000000 := by
  have hq : (1378859:ℝ)/(1378858:ℝ) = 1 + (1:ℝ)/(1378858:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1378858:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1378858:ℝ))^(k+1) / (k+1)) = (2851873042103:ℝ)/(3932329385024407068:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2851873042103:ℝ)/(3932329385024407068:ℝ) ≤ (725237580:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1378859:ℝ)/(1378858:ℝ))
      = Real.log (1 + (1:ℝ)/(1378858:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1378858:ℝ))^(k+1) / (k+1) := hL
    _ = (2851873042103:ℝ)/(3932329385024407068:ℝ) := hV
    _ ≤ (725237580:ℝ)/1000000000000000 := hle

example : Real.log ((1408027:ℝ)/(1408026:ℝ)) ≤ (710213907:ℝ)/1000000000000000 := by
  have hq : (1408027:ℝ)/(1408026:ℝ) = 1 + (1:ℝ)/(1408026:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1408026:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1408026:ℝ))^(k+1) / (k+1)) = (2973804768995:ℝ)/(4187195920571162364:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2973804768995:ℝ)/(4187195920571162364:ℝ) ≤ (710213907:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1408027:ℝ)/(1408026:ℝ))
      = Real.log (1 + (1:ℝ)/(1408026:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1408026:ℝ))^(k+1) / (k+1) := hL
    _ = (2973804768995:ℝ)/(4187195920571162364:ℝ) := hV
    _ ≤ (710213907:ℝ)/1000000000000000 := hle

example : Real.log ((1438069:ℝ)/(1438068:ℝ)) ≤ (695377169:ℝ)/1000000000000000 := by
  have hq : (1438069:ℝ)/(1438068:ℝ) = 1 + (1:ℝ)/(1438068:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1438068:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1438068:ℝ))^(k+1) / (k+1)) = (6204116560771:ℝ)/(8921944596372751296:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6204116560771:ℝ)/(8921944596372751296:ℝ) ≤ (695377169:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1438069:ℝ)/(1438068:ℝ))
      = Real.log (1 + (1:ℝ)/(1438068:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1438068:ℝ))^(k+1) / (k+1) := hL
    _ = (6204116560771:ℝ)/(8921944596372751296:ℝ) := hV
    _ ≤ (695377169:ℝ)/1000000000000000 := hle

example : Real.log ((1467629:ℝ)/(1467628:ℝ)) ≤ (681371343:ℝ)/1000000000000000 := by
  have hq : (1467629:ℝ)/(1467628:ℝ) = 1 + (1:ℝ)/(1467628:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1467628:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1467628:ℝ))^(k+1) / (k+1)) = (6461793637711:ℝ)/(9483512503822971456:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6461793637711:ℝ)/(9483512503822971456:ℝ) ≤ (681371343:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1467629:ℝ)/(1467628:ℝ))
      = Real.log (1 + (1:ℝ)/(1467628:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1467628:ℝ))^(k+1) / (k+1) := hL
    _ = (6461793637711:ℝ)/(9483512503822971456:ℝ) := hV
    _ ≤ (681371343:ℝ)/1000000000000000 := hle

example : Real.log ((1497317:ℝ)/(1497316:ℝ)) ≤ (667861472:ℝ)/1000000000000000 := by
  have hq : (1497317:ℝ)/(1497316:ℝ) = 1 + (1:ℝ)/(1497316:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1497316:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1497316:ℝ))^(k+1) / (k+1)) = (6725863365595:ℝ)/(10070746194050551488:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (6725863365595:ℝ)/(10070746194050551488:ℝ) ≤ (667861472:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1497317:ℝ)/(1497316:ℝ))
      = Real.log (1 + (1:ℝ)/(1497316:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1497316:ℝ))^(k+1) / (k+1) := hL
    _ = (6725863365595:ℝ)/(10070746194050551488:ℝ) := hV
    _ ≤ (667861472:ℝ)/1000000000000000 := hle

example : Real.log ((1527443:ℝ)/(1527442:ℝ)) ≤ (654689131:ℝ)/1000000000000000 := by
  have hq : (1527443:ℝ)/(1527442:ℝ) = 1 + (1:ℝ)/(1527442:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1527442:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1527442:ℝ))^(k+1) / (k+1)) = (3499617449465:ℝ)/(5345464426054252332:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (3499617449465:ℝ)/(5345464426054252332:ℝ) ≤ (654689131:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1527443:ℝ)/(1527442:ℝ))
      = Real.log (1 + (1:ℝ)/(1527442:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1527442:ℝ))^(k+1) / (k+1) := hL
    _ = (3499617449465:ℝ)/(5345464426054252332:ℝ) := hV
    _ ≤ (654689131:ℝ)/1000000000000000 := hle

example : Real.log ((1557607:ℝ)/(1557606:ℝ)) ≤ (642010676:ℝ)/1000000000000000 := by
  have hq : (1557607:ℝ)/(1557606:ℝ) = 1 + (1:ℝ)/(1557606:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1557606:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1557606:ℝ))^(k+1) / (k+1)) = (1819601754325:ℝ)/(2834223519947925762:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1819601754325:ℝ)/(2834223519947925762:ℝ) ≤ (642010676:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1557607:ℝ)/(1557606:ℝ))
      = Real.log (1 + (1:ℝ)/(1557606:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1557606:ℝ))^(k+1) / (k+1) := hL
    _ = (1819601754325:ℝ)/(2834223519947925762:ℝ) := hV
    _ ≤ (642010676:ℝ)/1000000000000000 := hle

example : Real.log ((1587829:ℝ)/(1587828:ℝ)) ≤ (629790939:ℝ)/1000000000000000 := by
  have hq : (1587829:ℝ)/(1587828:ℝ) = 1 + (1:ℝ)/(1587828:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1587828:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1587828:ℝ))^(k+1) / (k+1)) = (7563590891011:ℝ)/(12009685179087262656:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (7563590891011:ℝ)/(12009685179087262656:ℝ) ≤ (629790939:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1587829:ℝ)/(1587828:ℝ))
      = Real.log (1 + (1:ℝ)/(1587828:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1587828:ℝ))^(k+1) / (k+1) := hL
    _ = (7563590891011:ℝ)/(12009685179087262656:ℝ) := hV
    _ ≤ (629790939:ℝ)/1000000000000000 := hle

example : Real.log ((1618007:ℝ)/(1618006:ℝ)) ≤ (618044490:ℝ)/1000000000000000 := by
  have hq : (1618007:ℝ)/(1618006:ℝ) = 1 + (1:ℝ)/(1618006:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1618006:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1618006:ℝ))^(k+1) / (k+1)) = (1963456955275:ℝ)/(3176886116105058162:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (1963456955275:ℝ)/(3176886116105058162:ℝ) ≤ (618044490:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1618007:ℝ)/(1618006:ℝ))
      = Real.log (1 + (1:ℝ)/(1618006:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1618006:ℝ))^(k+1) / (k+1) := hL
    _ = (1963456955275:ℝ)/(3176886116105058162:ℝ) := hV
    _ ≤ (618044490:ℝ)/1000000000000000 := hle

example : Real.log ((1647719:ℝ)/(1647718:ℝ)) ≤ (606899784:ℝ)/1000000000000000 := by
  have hq : (1647719:ℝ)/(1647718:ℝ) = 1 + (1:ℝ)/(1647718:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1647718:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1647718:ℝ))^(k+1) / (k+1)) = (2036230337749:ℝ)/(3355134397770172674:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (2036230337749:ℝ)/(3355134397770172674:ℝ) ≤ (606899784:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1647719:ℝ)/(1647718:ℝ))
      = Real.log (1 + (1:ℝ)/(1647718:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1647718:ℝ))^(k+1) / (k+1) := hL
    _ = (2036230337749:ℝ)/(3355134397770172674:ℝ) := hV
    _ ≤ (606899784:ℝ)/1000000000000000 := hle

example : Real.log ((1678073:ℝ)/(1678072:ℝ)) ≤ (595921811:ℝ)/1000000000000000 := by
  have hq : (1678073:ℝ)/(1678072:ℝ) = 1 + (1:ℝ)/(1678072:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1678072:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1678072:ℝ))^(k+1) / (k+1)) = (8447774394445:ℝ)/(14175977897521887744:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (8447774394445:ℝ)/(14175977897521887744:ℝ) ≤ (595921811:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1678073:ℝ)/(1678072:ℝ))
      = Real.log (1 + (1:ℝ)/(1678072:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1678072:ℝ))^(k+1) / (k+1) := hL
    _ = (8447774394445:ℝ)/(14175977897521887744:ℝ) := hV
    _ ≤ (595921811:ℝ)/1000000000000000 := hle

example : Real.log ((1708307:ℝ)/(1708306:ℝ)) ≤ (585375050:ℝ)/1000000000000000 := by
  have hq : (1708307:ℝ)/(1708306:ℝ) = 1 + (1:ℝ)/(1708306:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1708306:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1708306:ℝ))^(k+1) / (k+1)) = (4377462803225:ℝ)/(7478048160257274924:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (4377462803225:ℝ)/(7478048160257274924:ℝ) ≤ (585375050:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1708307:ℝ)/(1708306:ℝ))
      = Real.log (1 + (1:ℝ)/(1708306:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1708306:ℝ))^(k+1) / (k+1) := hL
    _ = (4377462803225:ℝ)/(7478048160257274924:ℝ) := hV
    _ ≤ (585375050:ℝ)/1000000000000000 := hle

example : Real.log ((1738973:ℝ)/(1738972:ℝ)) ≤ (575052223:ℝ)/1000000000000000 := by
  have hq : (1738973:ℝ)/(1738972:ℝ) = 1 + (1:ℝ)/(1738972:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1738972:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1738972:ℝ))^(k+1) / (k+1)) = (9072068241895:ℝ)/(15776077190778318144:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (9072068241895:ℝ)/(15776077190778318144:ℝ) ≤ (575052223:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1738973:ℝ)/(1738972:ℝ))
      = Real.log (1 + (1:ℝ)/(1738972:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1738972:ℝ))^(k+1) / (k+1) := hL
    _ = (9072068241895:ℝ)/(15776077190778318144:ℝ) := hV
    _ ≤ (575052223:ℝ)/1000000000000000 := hle

example : Real.log ((1769333:ℝ)/(1769332:ℝ)) ≤ (565184895:ℝ)/1000000000000000 := by
  have hq : (1769333:ℝ)/(1769332:ℝ) = 1 + (1:ℝ)/(1769332:ℝ) := by norm_num
  have hL := log_one_add_le_altSum ((1:ℝ)/(1769332:ℝ)) (by positivity) 3 (by decide)
  have hV : (∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1769332:ℝ))^(k+1) / (k+1)) = (9391604524675:ℝ)/(16616871112654087104:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : (9391604524675:ℝ)/(16616871112654087104:ℝ) ≤ (565184895:ℝ)/1000000000000000 := by norm_num
  calc Real.log ((1769333:ℝ)/(1769332:ℝ))
      = Real.log (1 + (1:ℝ)/(1769332:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range 3, (-1:ℝ)^k * ((1:ℝ)/(1769332:ℝ))^(k+1) / (k+1) := hL
    _ = (9391604524675:ℝ)/(16616871112654087104:ℝ) := hV
    _ ≤ (565184895:ℝ)/1000000000000000 := hle

