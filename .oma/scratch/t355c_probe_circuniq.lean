-- t355c probe: circumradius UNIQUENESS kit (the t353 queue item blocking the
-- rad-transport version of bad_witness). Pinned 827.lean's HasDistinctCircumradii
-- docstring claims "every triple lies on exactly one circle" - this file proves
-- the uniqueness half (and existence via Simplex.circumsphere), giving the
-- well-definedness package `existsUnique_onCircleOfRadius` for radius transport.
--
-- Math content: T a 3-element subset of the PLANE, not collinear, on circles of
-- radii r and r' -> r = r'. Proof: T = {a,b,d} affinely independent (bridge:
-- affineIndependent_iff_not_collinear_set) -> Simplex s; centers c, o (circum-
-- center, in the affine span); w := c -ᵥ o; the squared-distance equations at
-- a,b (and d) with norm_sub_sq_real give ⟪a-ᵥb, w⟫ = 0, ⟪a-ᵥd, w⟫ = 0 (linarith
-- with the equal circumradius norms); w ⊥ vectorSpan {a,b,d} = ⊤ (affinely
-- independent, card = finrank+1) -> ⟪w,w⟫ = 0 -> w = 0 -> c = o in the span ->
-- eq_circumradius_of_dist_eq twice. NOTE: dimension 2 is ESSENTIAL (in 3-space
-- the equidistant locus of a non-collinear triple is a LINE -> radii not unique);
-- the EuclideanSpace ℝ (Fin 2) specialization carries finrank = 2 by instance.
--
-- API map (verified against the v4.33.1 pin source):
--   Finset.card_eq_three, affineIndependent_iff_not_collinear_set (Fin 3 bridge),
--   Simplex.mk/points, Simplex.dist_circumcenter_eq_circumradius,
--   Simplex.eq_circumradius_of_dist_eq (needs center ∈ affineSpan!),
--   dist_eq_norm_vsub, norm_sub_sq_real (⟪·,·⟫_ℝ form), inner_sub_left,
--   real_inner_self_nonpos (⟪x,x⟫ ≤ 0 ↔ x = 0), Submodule.mem_orthogonal (ᗮ),
--   vectorSpan_eq_span_vsub_set_left (base point a),
--   AffineIndependent.vectorSpan_eq_top_of_card_eq_finrank_add_one,
--   Submodule.span_induction (generator case), vsub_sub_vsub_cancel_left.
--
-- r1 watch-list (notation/API guesses that may need a second round):
--   (1) ⟪·,·⟫_ℝ notation scope; (2) span_induction argument order; (3) simp
--   reduction of ![a,b,d] i literals; (4) inner_smul_left's star on ℝ; (5)
--   EuclideanSpace.finrank simp in the card = finrank + 1 side condition.
import Mathlib

open Finset AffineSubspace EuclideanGeometry Set
open scoped Real InnerProductSpace

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- **Kit lemma (rad-transport, inner half):** any point equidistant (distance r)
from the three vertices of a non-collinear planar triple lies in their affine
span. Proof: subtract the squared-distance equations at the circumcenter
(via `norm_sub_sq_real`) to get orthogonality of `w := c -ᵥ circumcenter`
against the two edge directions; `w ⊥ vectorSpan = ⊤` (the triple is
affinely independent in the plane, card = finrank + 1) forces `⟪w, w⟫ = 0`,
so `w = 0` and `c = circumcenter ∈ affineSpan`. -/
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
