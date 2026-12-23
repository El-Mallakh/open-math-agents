
-- ============================================================================
-- t356 (2026-12-18): OMA.RadTransport827 - the well-defined circumradius map,
-- spliced from the t355/t356 probes (.oma/scratch/t356_radtransport.lean; kit
-- = unsloth-tmp/circuniq_kit_t355.lean r4-GREEN bytes). Namespaced; the kit's
-- `abbrev Plane` dropped (leaf's OMA.OrthoClass.Plane reused via the open
-- below); the probe's local OnCircleOfRadius/HasDistinctCircumradii defs
-- dropped (bare names resolve to the pinned Erdos827 defs - this file opens
-- Erdos827 globally). Gives OMA.solution's closure the radius-transport tools:
-- circumradiusOf, the bridge to OnCircleOfRadius, bad_witness_rad(_of_eq/_gp),
-- and hasDistinctCircumradii_iff_radiusInj.
-- ============================================================================
open OMA.OrthoClass
open Finset AffineSubspace EuclideanGeometry Set Erdos827
open scoped Real InnerProductSpace

noncomputable section

namespace OMA.RadTransport827

private theorem mem_affineSpan_of_forall_dist_eq {a b d c : Plane}
    (hnc : ¬ Collinear ℝ ({a, b, d} : Set Plane))
    {r : ℝ} (hc : ∀ p ∈ ({a, b, d} : Finset Plane), dist p c = r) :
    c ∈ affineSpan ℝ (Set.range (![a, b, d] : Fin 3 → Plane)) := by
  have hai : AffineIndependent ℝ (![a, b, d] : Fin 3 → Plane) :=
    affineIndependent_iff_not_collinear_set.mpr hnc
  let s : Affine.Simplex ℝ Plane 2 := ⟨![a, b, d], hai⟩
  -- squared distances from the circumcenter (all equal the circumradius)
  have e0 : ‖a -ᵥ s.circumcenter‖ ^ 2 = s.circumradius ^ 2 := by
    have h0 := s.dist_circumcenter_eq_circumradius (0 : Fin 3)
    rw [dist_eq_norm_vsub] at h0
    have e : s.points (0 : Fin 3) = a := by simp [s]
    rw [e] at h0
    exact congrArg (· ^ 2) h0
  have e1 : ‖b -ᵥ s.circumcenter‖ ^ 2 = s.circumradius ^ 2 := by
    have h0 := s.dist_circumcenter_eq_circumradius (1 : Fin 3)
    rw [dist_eq_norm_vsub] at h0
    have e : s.points (1 : Fin 3) = b := by simp [s]
    rw [e] at h0
    exact congrArg (· ^ 2) h0
  have e2 : ‖d -ᵥ s.circumcenter‖ ^ 2 = s.circumradius ^ 2 := by
    have h0 := s.dist_circumcenter_eq_circumradius (2 : Fin 3)
    rw [dist_eq_norm_vsub] at h0
    have e : s.points (2 : Fin 3) = d := by simp [s]
    rw [e] at h0
    exact congrArg (· ^ 2) h0
  -- squared distances from c (all equal r)
  have ea : ‖a -ᵥ c‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm_vsub, hc a (by simp)]
  have eb : ‖b -ᵥ c‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm_vsub, hc b (by simp)]
  have ed : ‖d -ᵥ c‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm_vsub, hc d (by simp)]
  set w := c -ᵥ s.circumcenter
  have key1 : a -ᵥ c = (a -ᵥ s.circumcenter) - w := by simp [w]
  have key2 : b -ᵥ c = (b -ᵥ s.circumcenter) - w := by simp [w]
  have key3 : d -ᵥ c = (d -ᵥ s.circumcenter) - w := by simp [w]
  rw [key1, norm_sub_sq_real] at ea
  rw [key2, norm_sub_sq_real] at eb
  rw [key3, norm_sub_sq_real] at ed
  have hRab : ‖a -ᵥ s.circumcenter‖ ^ 2 = ‖b -ᵥ s.circumcenter‖ ^ 2 := by rw [e0, e1]
  have hab0 : ⟪a -ᵥ b, w⟫_ℝ = 0 := by
    have hsub : (a -ᵥ s.circumcenter) - (b -ᵥ s.circumcenter) = a -ᵥ b := by simp
    have h1 : ⟪a -ᵥ b, w⟫_ℝ = ⟪a -ᵥ s.circumcenter, w⟫_ℝ - ⟪b -ᵥ s.circumcenter, w⟫_ℝ := by
      rw [← hsub, inner_sub_left]
    linarith
  have had0 : ⟪a -ᵥ d, w⟫_ℝ = 0 := by
    have hsub : (a -ᵥ s.circumcenter) - (d -ᵥ s.circumcenter) = a -ᵥ d := by simp
    have h1 : ⟪a -ᵥ d, w⟫_ℝ = ⟪a -ᵥ s.circumcenter, w⟫_ℝ - ⟪d -ᵥ s.circumcenter, w⟫_ℝ := by
      rw [← hsub, inner_sub_left]
    linarith
  -- w is orthogonal to the whole vector span
  have hwperp : w ∈ (vectorSpan ℝ ({a, b, d} : Set Plane))ᗮ := by
    rw [vectorSpan_eq_span_vsub_set_left ℝ (p := a)
      (show (a : Plane) ∈ ({a, b, d} : Set Plane) by simp), Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun x _ => ⟪x, w⟫_ℝ = 0) ?_ ?_ ?_ ?_ hu
    · rintro x ⟨y, hy, rfl⟩
      simp at hy
      rcases hy with rfl | rfl | rfl
      · simp
      · exact hab0
      · exact had0
    · simp
    · rintro x y _ _ hx hy
      simp [inner_add_left, hx, hy]
    · rintro t x _ hx
      simp [inner_smul_left, hx]
  -- the vector span of a non-collinear triple is everything (dim 2 ESSENTIAL)
  have hrng : Set.range (![a, b, d] : Fin 3 → Plane) = ({a, b, d} : Set Plane) := by
    ext x
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · simp at hi; subst hi; simp
      · simp at hi; subst hi; simp
      · simp at hi; subst hi; simp
    · intro hx
      simp at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨2, by simp⟩
  have htop : vectorSpan ℝ ({a, b, d} : Set Plane) = ⊤ := by
    rw [← hrng]
    exact hai.vectorSpan_eq_top_of_card_eq_finrank_add_one (by simp)
  have hw0 : w = 0 := by
    rw [htop, Submodule.mem_orthogonal] at hwperp
    have h2 : ⟪w, w⟫_ℝ = 0 := hwperp w (by simp)
    exact real_inner_self_nonpos.mp (le_of_eq h2)
  have hco : c = s.circumcenter := by
    have hw0' : c -ᵥ s.circumcenter = 0 := hw0
    have h2 := AddTorsor.vsub_vadd' c s.circumcenter
    rw [hw0'] at h2
    rw [zero_vadd] at h2
    exact h2.symm
  rw [hco]
  exact s.circumcenter_mem_affineSpan

/-- **Kit item (rad-transport):** a 3-element, non-collinear subset of the plane
has a UNIQUE circumradius: two circles through the same 3 non-collinear points
coincide. -/
theorem circumradius_unique (T : Finset Plane) (hT : T.card = 3)
    (hnc : ¬ Collinear ℝ (T : Set Plane)) {r r' : ℝ}
    (h : ∃ c, ∀ p ∈ T, dist p c = r) (h' : ∃ c', ∀ p ∈ T, dist p c' = r') :
    r = r' := by
  obtain ⟨a, b, d, _hab, _hac, _hbc, rfl⟩ := Finset.card_eq_three.mp hT
  have hncS : ¬ Collinear ℝ ({a, b, d} : Set Plane) := by simpa using hnc
  have hai : AffineIndependent ℝ (![a, b, d] : Fin 3 → Plane) :=
    affineIndependent_iff_not_collinear_set.mpr hncS
  let s : Affine.Simplex ℝ Plane 2 := ⟨![a, b, d], hai⟩
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  have hcS : ∀ i : Fin 3, dist (s.points i) c = r := by
    intro i
    have hmem : s.points i ∈ ({a, b, d} : Finset Plane) := by
      fin_cases i <;> simp [s]
    exact hc _ hmem
  have hc'S : ∀ i : Fin 3, dist (s.points i) c' = r' := by
    intro i
    have hmem : s.points i ∈ ({a, b, d} : Finset Plane) := by
      fin_cases i <;> simp [s]
    exact hc' _ hmem
  have hspan : c ∈ affineSpan ℝ (Set.range s.points) :=
    mem_affineSpan_of_forall_dist_eq hncS hc
  have hspan' : c' ∈ affineSpan ℝ (Set.range s.points) :=
    mem_affineSpan_of_forall_dist_eq hncS hc'
  have h1 := s.eq_circumradius_of_dist_eq hspan hcS
  have h2 := s.eq_circumradius_of_dist_eq hspan' hc'S
  exact h1.trans h2.symm

/-- **Existence half:** every 3-element non-collinear subset of the plane lies on
a circle (the Simplex circumsphere). -/
theorem exists_onCircleOfRadius (T : Finset Plane)
    (hT : T.card = 3) (hnc : ¬ Collinear ℝ (T : Set Plane)) :
    ∃ r c, ∀ p ∈ T, dist p c = r := by
  obtain ⟨a, b, d, _hab, _hac, _hbc, rfl⟩ := Finset.card_eq_three.mp hT
  have hncS : ¬ Collinear ℝ ({a, b, d} : Set Plane) := by simpa using hnc
  have hai : AffineIndependent ℝ (![a, b, d] : Fin 3 → Plane) :=
    affineIndependent_iff_not_collinear_set.mpr hncS
  let s : Affine.Simplex ℝ Plane 2 := ⟨![a, b, d], hai⟩
  refine ⟨s.circumradius, s.circumcenter, ?_⟩
  intro p hp
  simp at hp
  rcases hp with rfl | rfl | rfl
  · have := s.dist_circumcenter_eq_circumradius (0 : Fin 3)
    simpa [s] using this
  · have := s.dist_circumcenter_eq_circumradius (1 : Fin 3)
    simpa [s] using this
  · have := s.dist_circumcenter_eq_circumradius (2 : Fin 3)
    simpa [s] using this

/-- **The rad-transport package:** the radius of a 3-point non-collinear subset
is well-defined (exists unique r with a circle-of-radius-r witness). -/
theorem existsUnique_onCircleOfRadius (T : Finset Plane)
    (hT : T.card = 3) (hnc : ¬ Collinear ℝ (T : Set Plane)) :
    ∃! r, ∃ c, ∀ p ∈ T, dist p c = r := by
  obtain ⟨r, c, hc⟩ := exists_onCircleOfRadius T hT hnc
  refine ⟨r, ⟨c, hc⟩, ?_⟩
  intro r' hr'
  obtain ⟨c', hc'⟩ := hr'
  exact (circumradius_unique T hT hnc ⟨c, hc⟩ ⟨c', hc'⟩).symm

#print axioms circumradius_unique
#print axioms exists_onCircleOfRadius
#print axioms existsUnique_onCircleOfRadius


-- ============================================================================
-- t356 (2026-12-18): rad-transport bad_witness - the well-defined circumradius
-- map (t355 kit queue item (1)). `circumradiusOf` := Classical.choose on
-- `exists_onCircleOfRadius`; the bridge `onCircleOfRadius_iff_eq_circumradiusOf`
-- (via the kit's circumradius_unique) makes the circumradius a genuine function
-- of the triple, and the (C) skeleton's bad_witness upgrades to radius-transport
-- form:
--   bad_witness_rad       : ¬HasDistinctCircumradii => two distinct triples
--                           with EQUAL canonical circumradius;
--   bad_witness_rad_of_eq : the converse (equal canonical radii => NOT distinct);
--   hasDistinctCircumradii_iff_radiusInj : the full iff - HasDistinctCircumradii
--     is exactly injectivity of circumradiusOf on 3-subsets.
-- In this probe the two defs below are local verbatim copies (827.lean:41-48);
-- in the LEAF splice they are dropped and the bare names resolve to the pinned
-- Erdos827 defs (the leaf opens Erdos827 globally).
-- ============================================================================

/-- **The canonical circumradius** of a 3-element non-collinear planar subset -
well-defined by the t355 kit (existence + uniqueness of the circumradius). -/
noncomputable def circumradiusOf (T : Finset Plane) (hT : T.card = 3)
    (hnc : ¬ Collinear ℝ (T : Set Plane)) : ℝ :=
  Classical.choose (exists_onCircleOfRadius T hT hnc)

/-- The canonical radius really is a circumradius (Classical.choose_spec). -/
theorem circumradiusOf_spec (T : Finset Plane) (hT : T.card = 3)
    (hnc : ¬ Collinear ℝ (T : Set Plane)) :
    ∃ c, ∀ p ∈ T, dist p c = circumradiusOf T hT hnc :=
  Classical.choose_spec (exists_onCircleOfRadius T hT hnc)

/-- **The rad-transport bridge:** a 3-element non-collinear planar subset lies
on a circle of radius r iff r IS its canonical circumradius. -/
theorem onCircleOfRadius_iff_eq_circumradiusOf (T : Finset Plane) (hT : T.card = 3)
    (hnc : ¬ Collinear ℝ (T : Set Plane)) {r : ℝ} :
    OnCircleOfRadius T r ↔ r = circumradiusOf T hT hnc := by
  constructor
  · intro hr
    exact (circumradius_unique T hT hnc (circumradiusOf_spec T hT hnc) hr).symm
  · intro h
    rw [h]
    exact circumradiusOf_spec T hT hnc

/-- BAD witness extraction (GP-free geometric form; t352 skeleton verbatim). -/
theorem bad_witness {X : Finset Plane}
    (hbad : ¬ HasDistinctCircumradii X) :
    ∃ T U, T ⊆ X ∧ U ⊆ X ∧ T.card = 3 ∧ U.card = 3 ∧ T ≠ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r := by
  by_contra hnone
  apply hbad
  intro T hT U hU hT3 hU3 hne r hrT hrU
  exact hnone ⟨T, U, hT, hU, hT3, hU3, hne, r, hrT, hrU⟩

/-- **RAD-TRANSPORT bad_witness (the t355 queue item):** if a planar set fails
HasDistinctCircumradii and all its triples are non-collinear (so canonical
radii exist), two distinct triples carry EQUAL canonical circumradius. -/
theorem bad_witness_rad {X : Finset Plane}
    (hnc : ∀ T ⊆ X, T.card = 3 → ¬ Collinear ℝ (T : Set Plane))
    (hbad : ¬ HasDistinctCircumradii X) :
    ∃ (T U : Finset Plane) (hTX : T ⊆ X) (hUX : U ⊆ X) (hT : T.card = 3) (hU : U.card = 3),
      T ≠ U ∧ circumradiusOf T hT (hnc T hTX hT) = circumradiusOf U hU (hnc U hUX hU) := by
  obtain ⟨T, U, hTX, hUX, hT, hU, hne, r, hrT, hrU⟩ := bad_witness hbad
  refine ⟨T, U, hTX, hUX, hT, hU, hne, ?_⟩
  have e1 := (onCircleOfRadius_iff_eq_circumradiusOf T hT (hnc T hTX hT)).mp hrT
  have e2 := (onCircleOfRadius_iff_eq_circumradiusOf U hU (hnc U hUX hU)).mp hrU
  exact e1.symm.trans e2

/-- The converse transport: equal canonical circumradii => NOT HasDistinctCircumradii. -/
theorem bad_witness_rad_of_eq {X : Finset Plane}
    (hnc : ∀ T ⊆ X, T.card = 3 → ¬ Collinear ℝ (T : Set Plane))
    {T U : Finset Plane} (hTX : T ⊆ X) (hUX : U ⊆ X) (hT : T.card = 3) (hU : U.card = 3)
    (hne : T ≠ U)
    (heq : circumradiusOf T hT (hnc T hTX hT) = circumradiusOf U hU (hnc U hUX hU)) :
    ¬ HasDistinctCircumradii X := by
  intro hdisj
  have h1 := circumradiusOf_spec T hT (hnc T hTX hT)
  have h2 := circumradiusOf_spec U hU (hnc U hUX hU)
  rw [← heq] at h2
  exact hdisj T hTX U hUX hT hU hne _ h1 h2

/-- **The full package:** under triple non-collinearity, HasDistinctCircumradii
is EXACTLY injectivity of the canonical circumradius map on 3-subsets. -/
theorem hasDistinctCircumradii_iff_radiusInj {X : Finset Plane}
    (hnc : ∀ T ⊆ X, T.card = 3 → ¬ Collinear ℝ (T : Set Plane)) :
    HasDistinctCircumradii X ↔
    ∀ (T : Finset Plane) (hT : T ∈ X.powersetCard 3) (U : Finset Plane) (hU : U ∈ X.powersetCard 3),
      T ≠ U →
      circumradiusOf T (mem_powersetCard.mp hT).2
        (hnc T (mem_powersetCard.mp hT).1 (mem_powersetCard.mp hT).2) ≠
      circumradiusOf U (mem_powersetCard.mp hU).2
        (hnc U (mem_powersetCard.mp hU).1 (mem_powersetCard.mp hU).2) := by
  constructor
  · intro hdisj T hT U hU hne heq
    have hTx : T ⊆ X := (mem_powersetCard.mp hT).1
    have hUx : U ⊆ X := (mem_powersetCard.mp hU).1
    have hT3 : T.card = 3 := (mem_powersetCard.mp hT).2
    have hU3 : U.card = 3 := (mem_powersetCard.mp hU).2
    exact bad_witness_rad_of_eq hnc hTx hUx hT3 hU3 hne heq hdisj
  · intro hinj
    by_contra hbad
    obtain ⟨T, U, hTX, hUX, hT, hU, hne, heq⟩ := bad_witness_rad hnc hbad
    exact hinj T (mem_powersetCard.mpr ⟨hTX, hT⟩) U (mem_powersetCard.mpr ⟨hUX, hU⟩) hne heq


/-- Every 3-subset of a general-position finset is non-collinear (the pinned
InGeneralPosition = NonTrilinear ∧ NoFourConcyclic, Triplewise form). -/
theorem triple_noncollinear_of_gp {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {T : Finset ℝ²} (hTX : T ⊆ X) (hT : T.card = 3) :
    ¬ Collinear ℝ (T : Set ℝ²) := by
  obtain ⟨a, b, d, hab, had, hbd, hTeq⟩ := Finset.card_eq_three.mp hT
  subst hTeq
  have ha : a ∈ (X : Set ℝ²) := Finset.mem_coe.mpr (hTX (by simp))
  have hb : b ∈ (X : Set ℝ²) := Finset.mem_coe.mpr (hTX (by simp))
  have hd : d ∈ (X : Set ℝ²) := Finset.mem_coe.mpr (hTX (by simp))
  have h := gp.1 ha hb hd hab hbd had
  simpa using h

/-- **Leaf-facing rad-transport bad_witness:** a 5-point general-position set
that fails HasDistinctCircumradii has two distinct triples with equal canonical
circumradius (InGeneralPosition supplies the triple non-collinearity). -/
theorem bad_witness_rad_gp {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (hbad : ¬ Erdos827.HasDistinctCircumradii X) :
    ∃ (T U : Finset ℝ²) (hTX : T ⊆ X) (hUX : U ⊆ X) (hT : T.card = 3) (hU : U.card = 3),
      T ≠ U ∧
      circumradiusOf T hT (triple_noncollinear_of_gp gp hTX hT) =
      circumradiusOf U hU (triple_noncollinear_of_gp gp hUX hU) :=
  bad_witness_rad (fun _T hTX hT => triple_noncollinear_of_gp gp hTX hT) hbad

#print axioms triple_noncollinear_of_gp
#print axioms bad_witness_rad_gp

end OMA.RadTransport827
