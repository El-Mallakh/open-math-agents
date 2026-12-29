/-- Two points equidistant (r, s) from two distinct points: at most two positions.
@DavidZag lineage (reductions/...H3.R1.lean, also copied in OMA.Free396). -/
lemma two_distances_dz {a b c d e : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist c a = r) (hb : dist d a = r) (he : dist e a = r)
    (ha' : dist c b = s) (hb' : dist d b = s) (he' : dist e b = s) :
    e = c ∨ e = d :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd ha hb he ha' hb' he'

/-- Four distinct points of X on one circle contradict NoFourConcyclic. -/
lemma no_four_on_circle (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    {p q s t : ℝ²} (hpX : p ∈ X) (hqX : q ∈ X) (hsX : s ∈ X) (htX : t ∈ X)
    (hpq : p ≠ q) (hps : p ≠ s) (hpt : p ≠ t) (hqs : q ≠ s) (hqt : q ≠ t) (hst : s ≠ t)
    (c : ℝ²) (r : ℝ) (hc : ∀ w ∈ ({p, q, s, t} : Finset ℝ²), dist w c = r) : False := by
  have hcard : ({p, q, s, t} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · intro h; simp only [mem_singleton] at h; tauto
    · intro h; simp only [mem_insert, mem_singleton] at h; tauto
    · intro h; simp only [mem_insert, mem_singleton] at h; tauto
  have hsub : (({p, q, s, t} : Finset ℝ²) : Set ℝ²) ⊆ (X : Set ℝ²) := by
    intro w hw
    have hw' : w ∈ ({p, q, s, t} : Finset ℝ²) := hw
    simp only [mem_insert, mem_singleton] at hw'
    rcases hw' with rfl | rfl | rfl | rfl <;> assumption
  have hnc : (({p, q, s, t} : Finset ℝ²) : Set ℝ²).ncard = 4 := by
    rw [Set.ncard_coe_finset, hcard]
  exact gp.2 _ hsub hnc (cospherical_def _ |>.mpr ⟨c, r, hc⟩)

/-- **Route A ingredient (kernel-checked).** For distinct u != v in X and radius rho,
at most two points x outside {u,v} form a triangle {u,v,x} of circumradius rho. -/
theorem pair_radius_fiber {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {u v : ℝ²} (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v) (ρ : ℝ) :
    (((X.erase u).erase v).filter (fun x => OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ)).card ≤ 2 := by
  set S := ((X.erase u).erase v).filter (fun x => OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ) with hSdef
  by_contra! h3
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hxe : 1 < (S.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase x).card)
  obtain ⟨hyx', hyS⟩ := mem_erase.mp hy
  have hze : 0 < ((S.erase x).erase y).card := by rw [card_erase_of_mem hy]; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hze
  obtain ⟨hzy, hzyS⟩ := mem_erase.mp hz
  obtain ⟨hzx', hzS⟩ := mem_erase.mp hzyS
  obtain ⟨hxX, hxO⟩ := by rw [hSdef] at hx; exact mem_filter.mp hx
  obtain ⟨hxv, hxX1⟩ := mem_erase.mp hxX
  obtain ⟨hxu, hxX2⟩ := mem_erase.mp hxX1
  obtain ⟨hyX, hyO⟩ := by rw [hSdef] at hyS; exact mem_filter.mp hyS
  obtain ⟨hyv, hyX1⟩ := mem_erase.mp hyX
  obtain ⟨hyu, hyX2⟩ := mem_erase.mp hyX1
  obtain ⟨hzX, hzO⟩ := by rw [hSdef] at hzS; exact mem_filter.mp hzS
  obtain ⟨hzv, hzX1⟩ := mem_erase.mp hzX
  obtain ⟨hzu, hzX2⟩ := mem_erase.mp hzX1
  obtain ⟨cx, hcx⟩ := hxO
  obtain ⟨cy, hcy⟩ := hyO
  obtain ⟨cz, hcz⟩ := hzO
  have hux : dist cx u = ρ := by rw [dist_comm]; exact hcx u (by simp)
  have hvx : dist cx v = ρ := by rw [dist_comm]; exact hcx v (by simp)
  have huy : dist cy u = ρ := by rw [dist_comm]; exact hcy u (by simp)
  have hvy : dist cy v = ρ := by rw [dist_comm]; exact hcy v (by simp)
  have huz : dist cz u = ρ := by rw [dist_comm]; exact hcz u (by simp)
  have hvz : dist cz v = ρ := by rw [dist_comm]; exact hcz v (by simp)

  by_cases hcc : cx = cy
  · exact no_four_on_circle X gp hu hv hxX2 hyX2 huv
      (Ne.symm hxu) (Ne.symm hyu) (Ne.symm hxv) (Ne.symm hyv) (Ne.symm hyx')
      cx ρ (by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with h | h | h | h
        · rw [h]; exact hcx u (by simp)
        · rw [h]; exact hcx v (by simp)
        · rw [h]; exact hcx x (by simp)
        · rw [h, hcc]; exact hcy y (by simp))
  · obtain hczz | hczz := two_distances_dz huv hcc hux huy huz hvx hvy hvz
    · exact no_four_on_circle X gp hu hv hxX2 hzX2 huv
        (Ne.symm hxu) (Ne.symm hzu) (Ne.symm hxv) (Ne.symm hzv) (Ne.symm hzx')
        cx ρ (by
          intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with h | h | h | h
          · rw [h]; exact hcx u (by simp)
          · rw [h]; exact hcx v (by simp)
          · rw [h]; exact hcx x (by simp)
          · rw [h, ← hczz]; exact hcz z (by simp))
    · exact no_four_on_circle X gp hu hv hyX2 hzX2 huv
        (Ne.symm hyu) (Ne.symm hzu) (Ne.symm hyv) (Ne.symm hzv) (Ne.symm hzy)
        cy ρ (by
          intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with h | h | h | h
          · rw [h]; exact hcy u (by simp)
          · rw [h]; exact hcy v (by simp)
          · rw [h]; exact hcy y (by simp)
          · rw [h, ← hczz]; exact hcz z (by simp))

