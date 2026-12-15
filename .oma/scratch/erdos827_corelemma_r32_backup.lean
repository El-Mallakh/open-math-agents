import Mathlib

namespace Erdos827Core

/-- WP1.2 (PLAN #2527183): the MaRo15 core lemma, CircumES.tex line 91 - the ONLY
geometric ingredient of the whole note: "if 3 triangles have the same circumradius and
share an edge, then 4 of their vertices lie on a circle."

Stated with the three circumcenters O1 O2 O3 as DATA (each at distance r from the common
base {A, B} and from its opposite vertex): the two-circles lemma
`eq_of_dist_eq_of_dist_eq_of_finrank_eq_two` (Basic.lean:176) forces two centers to
coincide, and that center's circle (radius r) then contains the four vertices - in the
pinned `OnCircleOfRadius` shape (existence of a common center at distance r).
The Simplex/circumcenter bridge (building O_i from NonTrilinear triples) is WP1.1;
this layer deliberately needs no Simplex API. -/
lemma concyclic_four_of_three_equal_circumradius_shared_edge
    {A B C D E : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hAB : A ≠ B)
    {O₁ O₂ O₃ : EuclideanSpace ℝ (Fin 2)}
    (hO₁A : dist O₁ A = r) (hO₁B : dist O₁ B = r) (hO₁C : dist O₁ C = r)
    (hO₂A : dist O₂ A = r) (hO₂B : dist O₂ B = r) (hO₂D : dist O₂ D = r)
    (hO₃A : dist O₃ A = r) (hO₃B : dist O₃ B = r) (hO₃E : dist O₃ E = r) :
    (∃ c, dist c A = r ∧ dist c B = r ∧ dist c C = r ∧ dist c D = r) ∨
    (∃ c, dist c A = r ∧ dist c B = r ∧ dist c C = r ∧ dist c E = r) ∨
    (∃ c, dist c A = r ∧ dist c B = r ∧ dist c D = r ∧ dist c E = r) := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rcases eq_or_ne O₁ O₂ with h | h
  · exact Or.inl ⟨O₁, hO₁A, hO₁B, hO₁C, by rw [h]; exact hO₂D⟩
  · rcases eq_or_ne O₁ O₃ with h' | h'
    · exact Or.inr (Or.inl ⟨O₁, hO₁A, hO₁B, hO₁C, by rw [h']; exact hO₃E⟩)
    · rcases eq_or_ne O₂ O₃ with h'' | h''
      · exact Or.inr (Or.inr ⟨O₂, hO₂A, hO₂B, hO₂D, by rw [h'']; exact hO₃E⟩)
      · have hcontra := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd hAB h''
            hO₂A hO₃A hO₁A hO₂B hO₃B hO₁B
        rcases hcontra with h2 | h3
        · exact absurd h2 h
        · exact absurd h3 h'

/-- WP1.1 bridge: a non-collinear triple (AffineIndependent, the Mathlib-native form of
"no three collinear" - conversion from the pinned NonTrilinear predicate is WP2 plumbing)
carries its circumcenter data: a center O at distance r > 0 from all three vertices,
in the center-first shape the core lemma consumes. Mathlib route: Triangle := Simplex k P 2
(Simplex/Basic.lean:48-54), circumcenter/circumradius (Circumcenter.lean:207/211),
dist_circumcenter_eq_circumradius (:232), circumradius_pos (:276). -/
lemma triangle_circumcenter_data
    (A B C : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ (![A, B, C] : Fin 3 → EuclideanSpace ℝ (Fin 2))) :
    ∃ (O : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧
      dist O A = r ∧ dist O B = r ∧ dist O C = r := by
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { points := ![A, B, C], independent := h }
  have hpos : 0 < t.circumradius := Affine.Simplex.circumradius_pos t
  have hd : ∀ i : Fin 3, dist t.circumcenter (t.points i) = t.circumradius := fun i => by
    rw [dist_comm]
    exact Affine.Simplex.dist_circumcenter_eq_circumradius t i
  refine ⟨t.circumcenter, t.circumradius, hpos, ?_, ?_, ?_⟩
  · have := hd 0; simpa [t] using this
  · have := hd 1; simpa [t] using this
  · have := hd 2; simpa [t] using this

-- ============================================================
-- WP2 SKELETON + WP3 OPEN JUNCTION (PLAN #2527183)
-- Pinned definitions restated verbatim (formal-conjectures
-- ErdosProblems/827.lean:41-52) so this artifact is standalone;
-- leaf assembly swaps in the pinned names (identical statements).
-- ============================================================

/-- Pinned 827.lean:41-42, verbatim. -/
def OnCircleOfRadius (S : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) : Prop :=
  ∃ c, ∀ p ∈ S, dist p c = r

/-- Pinned 827.lean:44-48, verbatim. -/
def HasDistinctCircumradii (S : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ T ⊆ S, ∀ T' ⊆ S, T.card = 3 → T'.card = 3 → T ≠ T' →
    ∀ r : ℝ, OnCircleOfRadius T r → ¬ OnCircleOfRadius T' r

/-- WP2 toolkit 1: non-rainbow 5-sets carry an explicit equal-radius witness pair
(negation of the pinned HasDistinctCircumradii, hand-push_neg'ed so no tactic
fragility). This is the leaf-assembly bridge from `not exists Y` to the hno data
the skeleton consumes. -/
lemma witness_pair_of_not_hasDistinct (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (h : ¬ HasDistinctCircumradii S) :
    ∃ T U, T ⊆ S ∧ U ⊆ S ∧ T.card = 3 ∧ U.card = 3 ∧ T ≠ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r := by
  by_contra hnone
  apply h
  intro T hT U hU hT3 hU3 hne r hrT hrU
  exact hnone ⟨T, U, hT, hU, hT3, hU3, hne, r, hrT, hrU⟩

/-- WP2 toolkit 2 (the intersection dichotomy): two DISTINCT 3-subsets of a 5-set
meet in exactly 1 or 2 points - the paper's silent |T cap U| = 1 assumption is
made explicit here. (0 is impossible: 3+3 > 5; 3 would force T = U.) -/
lemma intersection_dichotomy (G T U : Finset (EuclideanSpace ℝ (Fin 2)))
    (hT : T ⊆ G) (hU : U ⊆ G) (hG : G.card = 5)
    (hT3 : T.card = 3) (hU3 : U.card = 3) (hne : T ≠ U) :
    (T ∩ U).card = 1 ∨ (T ∩ U).card = 2 := by
  have hsum := Finset.card_union_add_card_inter T U
  have hun : (T ∪ U).card ≤ 5 :=
    Nat.le_trans (Finset.card_le_card (Finset.union_subset hT hU)) (le_of_eq hG)
  have hge : 1 ≤ (T ∩ U).card := by omega
  have hle : (T ∩ U).card ≤ 3 := by
    calc (T ∩ U).card ≤ T.card := Finset.card_le_card Finset.inter_subset_left
    _ = 3 := hT3
  have hne3 : (T ∩ U).card ≠ 3 := by
    intro h3
    have h1 : T ∩ U = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : T ∩ U = U := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (h1.symm.trans h2)
  omega

/-- WP2 toolkit 3: the stitch - three equal-circumradius triangles on a common base
{A, B} plus a NoFourConcyclic-style hypothesis (abstract 4-point form; instantiated
from the pinned predicate at leaf assembly) give False, via the compiled core lemma. -/
lemma three_on_common_edge_contradiction
    {A B C D E : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hAB : A ≠ B)
    (hnc : ∀ (A' B' C' D' : EuclideanSpace ℝ (Fin 2)),
      ¬ ∃ c, dist c A' = r ∧ dist c B' = r ∧ dist c C' = r ∧ dist c D' = r)
    {O₁ O₂ O₃ : EuclideanSpace ℝ (Fin 2)}
    (hO₁A : dist O₁ A = r) (hO₁B : dist O₁ B = r) (hO₁C : dist O₁ C = r)
    (hO₂A : dist O₂ A = r) (hO₂B : dist O₂ B = r) (hO₂D : dist O₂ D = r)
    (hO₃A : dist O₃ A = r) (hO₃B : dist O₃ B = r) (hO₃E : dist O₃ E = r) : False := by
  have h := concyclic_four_of_three_equal_circumradius_shared_edge
    hAB hO₁A hO₁B hO₁C hO₂A hO₂B hO₂D hO₃A hO₃B hO₃E
  rcases h with ⟨c, hcA, hcB, hcC, hcD⟩ | ⟨c, hcA, hcB, hcC, hcE⟩ | ⟨c, hcA, hcB, hcD, hcE⟩
  · exact hnc A B C D ⟨c, hcA, hcB, hcC, hcD⟩
  · exact hnc A B C E ⟨c, hcA, hcB, hcC, hcE⟩
  · exact hnc A B D E ⟨c, hcA, hcB, hcD, hcE⟩

/-- WP2 SKELETON / WP3 OPEN JUNCTION - the contrapositive of the n 5 <= 37 target
(unfold n_le (Nat.sInf_le) + InGeneralPosition conversions are leaf-assembly
plumbing, per PLAN #2527183). hno is exactly the witness data every 5-set carries
when no 5-set is rainbow. The dichotomy wiring below is COMPILED; the single sorry
is the open junction:
  (i) disjoint witnesses ((T cap U).card = 1): theopavlove route (b) - single
      pigeonhole over 2*C(37,5) = 871794 (apex,pair) slots on 37*C(37,2) = 24642
      -> some (A0,P0) slot hit >= 36 times; radius pinned by the triple A0 u P0
      (eq_circumradius_of_dist_eq); disjoint case: 74 > 70 incidences over 35
      points -> a point in >= 3 triangles -> shared edge ->
      three_on_common_edge_contradiction (COMPILED above). Formalization work.
  (ii) overlap witnesses ((T cap U).card = 2): the paper's gap; brennanmceachran
      pricing D + P + 5H <= S with S >= 5216 (#2525949, chain #2497284-2497415,
      #2498582) - the open research piece.
When (i)+(ii) close, the target closes. -/
theorem n_five_le_skeleton (X : Finset (EuclideanSpace ℝ (Fin 2))) (hX : X.card = 37)
    (hno : ∀ G ∈ X.powersetCard 5, ∃ T U : Finset (EuclideanSpace ℝ (Fin 2)),
      T ⊆ G ∧ U ⊆ G ∧ T.card = 3 ∧ U.card = 3 ∧ T ≠ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) : False := by
  -- compiled wiring of the dichotomy into the skeleton context:
  have hdich : ∀ (G : Finset (EuclideanSpace ℝ (Fin 2))), G ∈ X.powersetCard 5 →
      ∀ T U : Finset (EuclideanSpace ℝ (Fin 2)),
      T ⊆ G → U ⊆ G → T.card = 3 → U.card = 3 → T ≠ U →
      (T ∩ U).card = 1 ∨ (T ∩ U).card = 2 := by
    intro G hG T U hT hU hT3 hU3 hne
    have hG5 : G.card = 5 := (Finset.mem_powersetCard.mp hG).2
    exact intersection_dichotomy G T U hT hU hG5 hT3 hU3 hne
  -- OPEN JUNCTION (single sorry, per PLAN #2527183):
  sorry

-- ============================================================
-- WP2(i): disjoint-case geometry (route (b), theopavlove #2523812).
-- The incidence extraction (36 pairs in 34 points -> a point in >= 3) is
-- counting plumbing for the next round; everything GEOMETRIC below is
-- compiled: three witness pairs through a common point W, triangles of a
-- common circumradius R, NoFourConcyclic-form hypothesis => False.
-- Arithmetic pinned to the kernel below (route (b) counts).
-- ============================================================

@[simp] lemma choose37_5 : Nat.choose 37 5 = 435897 := by decide
@[simp] lemma choose37_2 : Nat.choose 37 2 = 666 := by decide
lemma slot_total : 2 * Nat.choose 37 5 = 871794 := by decide
lemma slot_types : 37 * Nat.choose 37 2 = 24642 := by decide
lemma slot_fiber_exceeds : 871794 > 35 * 24642 := by decide  -- fiber >= 36 by pigeonhole
lemma incidence_exceeds : 72 > 68 := by decide  -- 36 pairs x 2 over 34 points -> a point in >= 3

/-- From Q.card = 2 and W in Q: Q = {W, q} with q != W. -/
lemma pair_of_mem_two (Q : Finset (EuclideanSpace ℝ (Fin 2))) (W : EuclideanSpace ℝ (Fin 2))
    (hQ : Q.card = 2) (hW : W ∈ Q) :
    ∃ q, q ≠ W ∧ Q = {W, q} := by
  obtain ⟨a, b, hab, hQab⟩ := Finset.card_eq_two.mp hQ
  rw [hQab] at hW
  simp only [Finset.mem_insert, Finset.mem_singleton] at hW
  rcases hW with h | h
  · exact ⟨b, fun hb' => absurd (h.symm.trans hb'.symm) hab, by rw [hQab, h]⟩
  · exact ⟨a, fun ha' => absurd (ha'.trans h) hab, by rw [hQab, h.symm]; exact Finset.pair_comm a W⟩

/-- WP2(i) main geometry step: three DISTINCT witness pairs Q1, Q2, Q3 (each a 2-set
containing W, each inside X, none containing A0), each triangle {A0, W, q_i} carrying
circumradius R (center-as-data, the bridge shape), A0 != W, and a NoFourConcyclic-form
hypothesis (abstract 4-point equidistance form) give FALSE: the two-circles lemma forces
two circumcenters to coincide, and that center's circle passes through four DISTINCT
points A0, W, q_i, q_j. This is the compiled heart of the disjoint-witness case; the
pigeonhole that produces Q1, Q2, Q3 (36 pairs of X minus 3 points -> 72 > 68 incidences)
is the counting step wired in the skeleton's junction. -/
lemma disjoint_case_contradiction
    {X : Finset (EuclideanSpace ℝ (Fin 2))}
    (A₀ W : EuclideanSpace ℝ (Fin 2)) (hAW : A₀ ≠ W) (hA₀X : A₀ ∈ X) (hWX : W ∈ X)
    (R : ℝ)
    (hnc : ∀ (a b c d : EuclideanSpace ℝ (Fin 2)), a ∈ X → b ∈ X → c ∈ X → d ∈ X →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ ∃ O, dist O a = dist O b ∧ dist O b = dist O c ∧ dist O c = dist O d)
    (Q₁ Q₂ Q₃ : Finset (EuclideanSpace ℝ (Fin 2)))
    (hQ₁ : Q₁.card = 2) (hQ₂ : Q₂.card = 2) (hQ₃ : Q₃.card = 2)
    (hW₁ : W ∈ Q₁) (hW₂ : W ∈ Q₂) (hW₃ : W ∈ Q₃)
    (hQ₁₂ : Q₁ ≠ Q₂) (hQ₁₃ : Q₁ ≠ Q₃) (hQ₂₃ : Q₂ ≠ Q₃)
    (hQ₁X : Q₁ ⊆ X) (hQ₂X : Q₂ ⊆ X) (hQ₃X : Q₃ ⊆ X)
    (hA₀Q₁ : A₀ ∉ Q₁) (hA₀Q₂ : A₀ ∉ Q₂) (hA₀Q₃ : A₀ ∉ Q₃)
    (hR₁ : ∃ O, dist O A₀ = R ∧ ∀ p ∈ Q₁, dist O p = R)
    (hR₂ : ∃ O, dist O A₀ = R ∧ ∀ p ∈ Q₂, dist O p = R)
    (hR₃ : ∃ O, dist O A₀ = R ∧ ∀ p ∈ Q₃, dist O p = R) : False := by
  obtain ⟨q₁, hq₁ne, hQ₁'⟩ := pair_of_mem_two Q₁ W hQ₁ hW₁
  obtain ⟨q₂, hq₂ne, hQ₂'⟩ := pair_of_mem_two Q₂ W hQ₂ hW₂
  obtain ⟨q₃, hq₃ne, hQ₃'⟩ := pair_of_mem_two Q₃ W hQ₃ hW₃
  have hq₁₂ : q₁ ≠ q₂ := by
    intro h; apply hQ₁₂; rw [hQ₁', hQ₂', h]
  have hq₁₃ : q₁ ≠ q₃ := by
    intro h; apply hQ₁₃; rw [hQ₁', hQ₃', h]
  have hq₂₃ : q₂ ≠ q₃ := by
    intro h; apply hQ₂₃; rw [hQ₂', hQ₃', h]
  have hq₁X : q₁ ∈ X := hQ₁X (by rw [hQ₁']; simp)
  have hq₂X : q₂ ∈ X := hQ₂X (by rw [hQ₂']; simp)
  have hq₃X : q₃ ∈ X := hQ₃X (by rw [hQ₃']; simp)
  have hA₀q₁ : A₀ ≠ q₁ := by
    intro h; apply hA₀Q₁; rw [hQ₁']; simp [h]
  have hA₀q₂ : A₀ ≠ q₂ := by
    intro h; apply hA₀Q₂; rw [hQ₂']; simp [h]
  have hA₀q₃ : A₀ ≠ q₃ := by
    intro h; apply hA₀Q₃; rw [hQ₃']; simp [h]
  obtain ⟨O₁, hO₁A, hO₁⟩ := hR₁
  obtain ⟨O₂, hO₂A, hO₂⟩ := hR₂
  obtain ⟨O₃, hO₃A, hO₃⟩ := hR₃
  have hO₁W : dist O₁ W = R := hO₁ W hW₁
  have hO₁q₁ : dist O₁ q₁ = R := hO₁ q₁ (by rw [hQ₁']; simp)
  have hO₂W : dist O₂ W = R := hO₂ W hW₂
  have hO₂q₂ : dist O₂ q₂ = R := hO₂ q₂ (by rw [hQ₂']; simp)
  have hO₃W : dist O₃ W = R := hO₃ W hW₃
  have hO₃q₃ : dist O₃ q₃ = R := hO₃ q₃ (by rw [hQ₃']; simp)
  -- two-circles lemma: O1, O2, O3 all at distance R from A0 and W -> two coincide
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have htwo : O₁ = O₂ ∨ O₁ = O₃ ∨ O₂ = O₃ := by
    rcases eq_or_ne O₂ O₃ with h23 | h23
    · exact Or.inr (Or.inr h23)
    rcases eq_or_ne O₁ O₂ with h12 | h12
    · exact Or.inl h12
    rcases eq_or_ne O₁ O₃ with h13 | h13
    · exact Or.inr (Or.inl h13)
    have hcon := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd hAW h23
      hO₂A hO₃A hO₁A hO₂W hO₃W hO₁W
    rcases hcon with h | h
    · exact absurd h h12
    · exact absurd h h13
  rcases htwo with h | h | h
  · exact hnc A₀ W q₁ q₂ hA₀X hWX hq₁X hq₂X hAW hA₀q₁ hA₀q₂ hq₁ne.symm hq₂ne.symm hq₁₂
      ⟨O₁, by rw [hO₁A, hO₁W], by rw [hO₁W, hO₁q₁], by rw [hO₁q₁, h, hO₂q₂]⟩
  · exact hnc A₀ W q₁ q₃ hA₀X hWX hq₁X hq₃X hAW hA₀q₁ hA₀q₃ hq₁ne.symm hq₃ne.symm hq₁₃
      ⟨O₁, by rw [hO₁A, hO₁W], by rw [hO₁W, hO₁q₁], by rw [hO₁q₁, h, hO₃q₃]⟩
  · exact hnc A₀ W q₂ q₃ hA₀X hWX hq₂X hq₃X hAW hA₀q₂ hA₀q₃ hq₂ne.symm hq₃ne.symm hq₂₃
      ⟨O₂, by rw [hO₂A, hO₂W], by rw [hO₂W, hO₂q₂], by rw [hO₂q₂, h, hO₃q₃]⟩

-- ============================================================
-- WP2(i) COUNTING TOOLKIT: the incidence pigeonhole, fully
-- proved (no sorry): 36 pairs of 2-subsets among 34 points
-- force a point in >= 3 of them (72 > 68). Route: general
-- ite-sum = filter-card identity (hand induction), ∑ swap,
-- filter_mem_eq_inter + inter_eq_left, contrapositive + omega.
-- ============================================================

/-- General indicator-sum identity: summing the 0/1 indicator of a decidable
predicate over a finset equals the filtered card. Hand induction - no library
name dependencies beyond sum_insert / card_insert_of_notMem / mem_filter. -/
lemma ite_one_sum_gen (α : Type*) (S : Finset α) (p : α → Prop) [DecidablePred p] :
    ∑ x ∈ S, (if p x then 1 else 0) = (S.filter p).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
      rw [Finset.sum_insert hx]
      by_cases hpx : p x
      · have hfe : (insert x S).filter p = insert x (S.filter p) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hy | hy, hpy⟩
            · exact Or.inl hy
            · exact Or.inr ⟨hy, hpy⟩
          · rintro (rfl | ⟨hy, hpy⟩)
            · exact ⟨Or.inl rfl, hpx⟩
            · exact ⟨Or.inr hy, hpy⟩
        rw [hfe, Finset.card_insert_of_notMem]
        · rw [if_pos hpx, ih]
          omega
        · intro hm
          exact hx ((Finset.mem_filter.mp hm).1)
      · have hfe : (insert x S).filter p = S.filter p := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hy, hpy⟩
            · exact absurd hpy hpx
            · exact ⟨hy, hpy⟩
          · rintro ⟨hy, hpy⟩
            exact ⟨Or.inr hy, hpy⟩
        rw [hfe, if_neg hpx, ih]
        omega

/-- THE double-counting identity behind the incidence pigeonhole:
sum over holes W of the number of pairs containing W = sum over pairs Q of
their sizes. (All Q lie in the ambient hole set T0.) -/
lemma sum_incidence_identity (α : Type*) [DecidableEq α] (T0 : Finset α) (Qs : Finset (Finset α))
    (hsub : ∀ Q ∈ Qs, Q ⊆ T0) :
    ∑ W ∈ T0, (Qs.filter (fun Q => W ∈ Q)).card = ∑ Q ∈ Qs, Q.card := by
  classical
  calc ∑ W ∈ T0, (Qs.filter (fun Q => W ∈ Q)).card
      = ∑ W ∈ T0, ∑ Q ∈ Qs, (if W ∈ Q then 1 else 0) := by
        simp_rw [← ite_one_sum_gen]
    _ = ∑ Q ∈ Qs, ∑ W ∈ T0, (if W ∈ Q then 1 else 0) := Finset.sum_comm
    _ = ∑ Q ∈ Qs, (T0.filter (fun W => W ∈ Q)).card := by
        simp_rw [ite_one_sum_gen]
    _ = ∑ Q ∈ Qs, Q.card := by
        apply Finset.sum_congr rfl
        intro Q hQ
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub Q hQ)]

/-- THE incidence pigeonhole (route (b) step): 36 distinct 2-subsets inside a
34-point set force a point contained in at least 3 of them (72 incidences
over 34 points, all fibers <= 2 would give 72 <= 68). -/
lemma triple_incidence (T0 : Finset (EuclideanSpace ℝ (Fin 2)))
    (Qs : Finset (Finset (EuclideanSpace ℝ (Fin 2))))
    (hsub : ∀ Q ∈ Qs, Q ⊆ T0) (h2 : ∀ Q ∈ Qs, Q.card = 2)
    (h36 : Qs.card = 36) (hT : T0.card = 34) :
    ∃ W ∈ T0, 3 ≤ (Qs.filter (fun Q => W ∈ Q)).card := by
  have hid : ∑ W ∈ T0, (Qs.filter (fun Q => W ∈ Q)).card = 72 := by
    rw [sum_incidence_identity _ T0 Qs hsub]
    have hcc : ∑ Q ∈ Qs, Q.card = ∑ Q ∈ Qs, 2 :=
      Finset.sum_congr rfl (fun Q hQ => h2 Q hQ)
    rw [hcc, Finset.sum_const, nsmul_eq_mul, h36]
    norm_num
  by_contra hnone
  have hle : ∀ W ∈ T0, (Qs.filter (fun Q => W ∈ Q)).card ≤ 2 := by
    intro W hW
    by_contra hc
    exact hnone ⟨W, hW, by omega⟩
  have hsum := Finset.sum_le_sum hle
  rw [Finset.sum_const, nsmul_eq_mul, hT] at hsum
  omega

-- ============================================================
-- WP2(i) junction layer 1: the witness CHOICE function -
-- Classical.choose lifted to a global assignment G |-> (T G, U G, r G)
-- with all witness properties, so the pigeonhole stages can consume
-- it pointwise.
-- ============================================================

lemma witness_choice (X : Finset (EuclideanSpace ℝ (Fin 2)))
    (hno : ∀ G ∈ X.powersetCard 5, ∃ T U : Finset (EuclideanSpace ℝ (Fin 2)),
      T ⊆ G ∧ U ⊆ G ∧ T.card = 3 ∧ U.card = 3 ∧ T ≠ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) :
    ∃ (T : (G : Finset (EuclideanSpace ℝ (Fin 2))) → G ∈ X.powersetCard 5 →
        Finset (EuclideanSpace ℝ (Fin 2)))
      (U : (G : Finset (EuclideanSpace ℝ (Fin 2))) → G ∈ X.powersetCard 5 →
        Finset (EuclideanSpace ℝ (Fin 2)))
      (r : (G : Finset (EuclideanSpace ℝ (Fin 2))) → G ∈ X.powersetCard 5 → ℝ),
      ∀ (G : Finset (EuclideanSpace ℝ (Fin 2))) (hG : G ∈ X.powersetCard 5),
        T G hG ⊆ G ∧ U G hG ⊆ G ∧ (T G hG).card = 3 ∧ (U G hG).card = 3 ∧
        T G hG ≠ U G hG ∧
        OnCircleOfRadius (T G hG) (r G hG) ∧ OnCircleOfRadius (U G hG) (r G hG) := by
  classical
  choose T U sT sU sT3 sU3 sne rad srT srU using hno
  exact ⟨T, U, rad, fun G hG => ⟨sT G hG, sU G hG, sT3 G hG, sU3 G hG, sne G hG, srT G hG, srU G hG⟩⟩

-- ============================================================
-- WP2(i) junction layer 2: the PURE slot-pigeonhole abstraction.
-- Route (b) step 1: 2 slots per 5-set over C(37,5) (871794 total)
-- into  ≤  24642 = 37*C(37,2) slot types forces a type hit ⟩= 36
-- times (871794 ⟩ 35*24642 = 862470, kernel-pinned in
-- slot_fiber_exceeds). Geometry enters only through the
-- witness_choice layer feeding the assignment.
-- ============================================================

/-- Generalized double-counting identity (arbitrary relation): the same calc
chain as sum_incidence_identity, minus the membership-specific closing step. -/
lemma sum_incidence_identity_rel {α β : Type*} (T0 : Finset α) (Qs : Finset β)
    (rel : β → α → Prop) [∀ (Q : β) (W : α), Decidable (rel Q W)]
    (hsub : ∀ Q ∈ Qs, ∀ W, rel Q W → W ∈ T0) :
    (∑ W ∈ T0, (Qs.filter (fun Q => rel Q W)).card) = (∑ Q ∈ Qs, (T0.filter (rel Q)).card) := by
  classical
  calc (∑ W ∈ T0, (Qs.filter (fun Q => rel Q W)).card)
      = (∑ W ∈ T0, ∑ Q ∈ Qs, (if rel Q W then 1 else 0)) := by
        simp_rw [← ite_one_sum_gen]
    _ = (∑ Q ∈ Qs, ∑ W ∈ T0, (if rel Q W then 1 else 0)) := Finset.sum_comm
    _ = (∑ Q ∈ Qs, (T0.filter (rel Q)).card) := by simp_rw [ite_one_sum_gen]

/-- Slot pigeonhole, pure counting form: some slot type is hit ⟩= 36 times. -/
lemma slot_pigeonhole_abstract {X : Finset (EuclideanSpace ℝ (Fin 2))} (hX : X.card = 37)
    {SlotType : Type*} [DecidableEq SlotType]
    (types : Finset SlotType) (hT : types.card  ≤  24642)
    (assign : Finset (EuclideanSpace ℝ (Fin 2)) → Finset SlotType)
    (hmaps : ∀ G ∈ X.powersetCard 5, ∀ s ∈ assign G, s ∈ types)
    (h2 : ∀ G ∈ X.powersetCard 5, (assign G).card = 2) :
    ∃ s0 ∈ types, 36  ≤  ((X.powersetCard 5).filter (fun G => s0 ∈ assign G)).card := by
  by_contra hnone
  have hle : ∀ s ∈ types, ((X.powersetCard 5).filter (fun G => s ∈ assign G)).card  ≤  35 := by
    intro s hs
    by_contra hc
    exact hnone ⟨s, hs, by omega⟩
  have hid1 : (∑ G ∈ X.powersetCard 5, (assign G).card) = 871794 := by
    have hcc : (∑ G ∈ X.powersetCard 5, (assign G).card) = (∑ G ∈ X.powersetCard 5, 2) :=
      Finset.sum_congr rfl (fun G hG => h2 G hG)
    rw [hcc, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hX, choose37_5]
    norm_num
  have hid2 : (∑ s ∈ types, ((X.powersetCard 5).filter (fun G => s ∈ assign G)).card)
      = (∑ G ∈ X.powersetCard 5, (assign G).card) := by
    have hid2' : (∑ s ∈ types, ((X.powersetCard 5).filter (fun G => s ∈ assign G)).card)
        = (∑ G ∈ X.powersetCard 5, (types.filter (fun s => s ∈ assign G)).card) :=
      sum_incidence_identity_rel types (X.powersetCard 5) (fun G s => s ∈ assign G)
        (fun G hG s hs => hmaps G hG s hs)
    have heq : ∀ G ∈ X.powersetCard 5, types.filter (fun s => s ∈ assign G) = assign G := by
      intro G hG
      ext s
      constructor
      intro hs
      exact (Finset.mem_filter.mp hs).2
      intro hs
      exact Finset.mem_filter.mpr ⟨hmaps G hG s hs, hs⟩
    rw [hid2']
    exact Finset.sum_congr rfl (fun G hG => by rw [heq G hG])
  have hsum : (∑ s ∈ types, ((X.powersetCard 5).filter (fun G => s ∈ assign G)).card)
      ≤ types.card * 35 := by
    have h1 : (∑ s ∈ types, ((X.powersetCard 5).filter (fun G => s ∈ assign G)).card)
        ≤ ∑ _s ∈ types, 35 := Finset.sum_le_sum hle
    have h2 : (∑ _s ∈ types, (35 : ℕ)) = types.card * 35 := by
      rw [Finset.sum_const]
      simp
    omega
  have hbig : (∑ s ∈ types, ((X.powersetCard 5).filter (fun G => s ∈ assign G)).card) = 871794 := by
    rw [hid2, hid1]
  omega

-- ============================================================
-- WP2(i) junction layer 3: the slot-data construction. From the
-- witness pair (T G, U G) of a 5-set G (3-subsets, T != U), the
-- shared vertex apex G exists (|T cap U| >= 3+3-5 = 1 via
-- card_union_add_card_inter), and the other-pairs P1 G = T G \ {apex},
-- P2 G = U G \ {apex} RECONSTRUCT the witnesses:
-- T G = {apex} u P1 G, U G = {apex} u P2 G, both P_i are 2-subsets
-- inside X, P1 != P2. This is exactly the (apex, pair) slot structure
-- slot_pigeonhole_abstract consumes (SlotType = point x Finset).
-- ============================================================

lemma slot_data (X : Finset (EuclideanSpace ℝ (Fin 2)))
    (T U : (G : Finset (EuclideanSpace ℝ (Fin 2))) → G ∈ X.powersetCard 5 →
      Finset (EuclideanSpace ℝ (Fin 2)))
    (hTsub : ∀ G hG, T G hG ⊆ G) (hUsub : ∀ G hG, U G hG ⊆ G)
    (hT3 : ∀ G hG, (T G hG).card = 3) (hU3 : ∀ G hG, (U G hG).card = 3)
    (hne : ∀ G hG, T G hG ≠ U G hG) :
    ∃ (apex : (G : Finset (EuclideanSpace ℝ (Fin 2))) → G ∈ X.powersetCard 5 →
        EuclideanSpace ℝ (Fin 2))
      (P₁ P₂ : (G : Finset (EuclideanSpace ℝ (Fin 2))) → G ∈ X.powersetCard 5 →
        Finset (EuclideanSpace ℝ (Fin 2))),
      ∀ G hG,
        apex G hG ∈ X ∧
        T G hG = {apex G hG} ∪ (T G hG \ {apex G hG}) ∧
        U G hG = {apex G hG} ∪ (U G hG \ {apex G hG}) ∧
        (T G hG \ {apex G hG}).card = 2 ∧
        (U G hG \ {apex G hG}).card = 2 ∧
        T G hG \ {apex G hG} ≠ U G hG \ {apex G hG} := by
  classical
  -- the shared vertex exists: |T cap U| >= 1
  have hex : ∀ (G : Finset (EuclideanSpace ℝ (Fin 2))) (hG : G ∈ X.powersetCard 5),
      ∃ a, a ∈ T G hG ∩ U G hG := by
    intro G hG
    have hGU : T G hG ∪ U G hG ⊆ G := Finset.union_subset (hTsub G hG) (hUsub G hG)
    have hcard5 : G.card = 5 := (Finset.mem_powersetCard.mp hG).2
    have hsum := Finset.card_union_add_card_inter (T G hG) (U G hG)
    have hT3' := hT3 G hG
    have hU3' := hU3 G hG
    have hle : (T G hG ∪ U G hG).card ≤ 5 :=
      Nat.le_trans (Finset.card_le_card hGU) (le_of_eq hcard5)
    have hpos : 0 < (T G hG ∩ U G hG).card := by omega
    exact Finset.card_pos.mp hpos
  choose apex hapex using hex
  refine ⟨apex, fun G hG => T G hG \ {apex G hG}, fun G hG => U G hG \ {apex G hG}, ?_⟩
  intro G hG
  have hGX : G ⊆ X := (Finset.mem_powersetCard.mp hG).1
  have haT : apex G hG ∈ T G hG := (Finset.mem_inter.mp (hapex G hG)).1
  have haU : apex G hG ∈ U G hG := (Finset.mem_inter.mp (hapex G hG)).2
  have hTU1 : T G hG = {apex G hG} ∪ (T G hG \ {apex G hG}) := by
    ext x
    constructor
    · intro hx
      by_cases hxa : x = apex G hG
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr hxa))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hx, fun h => hxa (Finset.mem_singleton.mp h)⟩))
    · intro hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · have hxe : x = apex G hG := Finset.mem_singleton.mp h1
        rw [hxe]
        exact haT
      · exact (Finset.mem_sdiff.mp h2).1
  have hUU1 : U G hG = {apex G hG} ∪ (U G hG \ {apex G hG}) := by
    ext x
    constructor
    · intro hx
      by_cases hxa : x = apex G hG
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr hxa))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hx, fun h => hxa (Finset.mem_singleton.mp h)⟩))
    · intro hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · have hxe : x = apex G hG := Finset.mem_singleton.mp h1
        rw [hxe]
        exact haU
      · exact (Finset.mem_sdiff.mp h2).1
  have hP1card : (T G hG \ {apex G hG}).card = 2 := by
    have h2 : ({apex G hG} : Finset (EuclideanSpace ℝ (Fin 2))) ∩ T G hG = {apex G hG} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, -⟩
        exact h1
      · intro h1
        exact ⟨h1, by rw [h1]; exact haT⟩
    rw [Finset.card_sdiff, hT3 G hG, h2, Finset.card_singleton]
  have hP2card : (U G hG \ {apex G hG}).card = 2 := by
    have h2 : ({apex G hG} : Finset (EuclideanSpace ℝ (Fin 2))) ∩ U G hG = {apex G hG} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, -⟩
        exact h1
      · intro h1
        exact ⟨h1, by rw [h1]; exact haU⟩
    rw [Finset.card_sdiff, hU3 G hG, h2, Finset.card_singleton]
  have hP12 : T G hG \ {apex G hG} ≠ U G hG \ {apex G hG} := by
    intro h
    apply hne G hG
    rw [hTU1, hUU1, h]
  exact ⟨hGX (hTsub G hG haT), hTU1, hUU1, hP1card, hP2card, hP12⟩

-- ============================================================
-- WP2(i) junction layer 4: THE SLOT-PIGEONHOLE INSTANTIATION -
-- the bridge lemma. From the hno witness data: witness_choice
-- (layer 1) -> slot_data (layer 3) -> assign G := the two slots
-- (apex G, T G \ {apex G}) and (apex G, U G \ {apex G}) ->
-- slot_pigeonhole_abstract (layer 2) with types = X x X.powersetCard 2
-- (card = 37 * C(37,2) = 24642) -> a slot (A0, P0) hit >= 36 times,
-- delivered as an explicit fiber with the witness-reconstruction
-- property: every G in the fiber has a witness pair with common
-- radius where one triangle IS {A0} u P0. This is the exact input
-- the disjoint branch (triple_incidence + disjoint_case_contradiction)
-- consumes.
-- ============================================================

lemma slot_fiber_exists (X : Finset (EuclideanSpace ℝ (Fin 2))) (hX : X.card = 37)
    (hno : ∀ G ∈ X.powersetCard 5, ∃ T U : Finset (EuclideanSpace ℝ (Fin 2)),
      T ⊆ G ∧ U ⊆ G ∧ T.card = 3 ∧ U.card = 3 ∧ T ≠ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) :
    ∃ (A₀ : EuclideanSpace ℝ (Fin 2)) (P₀ : Finset (EuclideanSpace ℝ (Fin 2)))
      (fiber : Finset (Finset (EuclideanSpace ℝ (Fin 2)))),
      A₀ ∈ X ∧ P₀ ⊆ X ∧ P₀.card = 2 ∧
      fiber ⊆ X.powersetCard 5 ∧ 36 ≤ fiber.card ∧
      ∀ G ∈ fiber, ∃ T U r, T ⊆ G ∧ U ⊆ G ∧ T.card = 3 ∧ U.card = 3 ∧ T ≠ U ∧
        OnCircleOfRadius T r ∧ OnCircleOfRadius U r ∧ (T = {A₀} ∪ P₀ ∨ U = {A₀} ∪ P₀) := by
  obtain ⟨T, U, r, hspec⟩ := witness_choice X hno
  have hTsub : ∀ G hG, T G hG ⊆ G := fun G hG => (hspec G hG).1
  have hUsub : ∀ G hG, U G hG ⊆ G := fun G hG => (hspec G hG).2.1
  have hT3 : ∀ G hG, (T G hG).card = 3 := fun G hG => (hspec G hG).2.2.1
  have hU3 : ∀ G hG, (U G hG).card = 3 := fun G hG => (hspec G hG).2.2.2.1
  have hneT : ∀ G hG, T G hG ≠ U G hG := fun G hG => (hspec G hG).2.2.2.2.1
  obtain ⟨apex, P₁, P₂, hslot⟩ := slot_data X T U hTsub hUsub hT3 hU3 hneT
  classical
  let assign : Finset (EuclideanSpace ℝ (Fin 2)) →
      Finset (EuclideanSpace ℝ (Fin 2) × Finset (EuclideanSpace ℝ (Fin 2))) :=
    fun G => if hG : G ∈ X.powersetCard 5 then
      {(apex G hG, T G hG \ {apex G hG}), (apex G hG, U G hG \ {apex G hG})} else ∅
  have h2 : ∀ G ∈ X.powersetCard 5, (assign G).card = 2 := by
    intro G hG
    simp only [assign, dif_pos hG]
    have hneP : T G hG \ {apex G hG} ≠ U G hG \ {apex G hG} := (hslot G hG).2.2.2.2.2
    have hnotmem : (apex G hG, T G hG \ {apex G hG}) ∉
        ({(apex G hG, U G hG \ {apex G hG})} : Finset _) := by
      intro hmem
      exact hneP (Prod.mk.inj (Finset.mem_singleton.mp hmem)).2
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_singleton]
  have hmaps : ∀ G ∈ X.powersetCard 5, ∀ s ∈ assign G, s ∈ X ×ˢ X.powersetCard 2 := by
    intro G hG s hs
    have hGX : G ⊆ X := (Finset.mem_powersetCard.mp hG).1
    simp only [assign, dif_pos hG] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · have hsp := hslot G hG
      exact Finset.mem_product.mpr ⟨hsp.1, Finset.mem_powersetCard.mpr ⟨fun x hx => hGX (hTsub G hG (Finset.mem_sdiff.mp hx).1), (hslot G hG).2.2.2.1⟩⟩
    · exact Finset.mem_product.mpr ⟨(hslot G hG).1, Finset.mem_powersetCard.mpr ⟨fun x hx => hGX (hUsub G hG (Finset.mem_sdiff.mp hx).1), (hslot G hG).2.2.2.2.1⟩⟩
  have hTcard : (X ×ˢ X.powersetCard 2).card ≤ 24642 := by
    rw [Finset.card_product, Finset.card_powersetCard, hX, choose37_2]
  obtain ⟨s₀, hs₀, hfiber⟩ := slot_pigeonhole_abstract hX
    (types := X ×ˢ X.powersetCard 2) hTcard assign hmaps h2
  rcases s₀ with ⟨A₀, P₀⟩
  have hprod := Finset.mem_product.mp hs₀
  have hP0 : P₀ ∈ X.powersetCard 2 := hprod.2
  refine ⟨A₀, P₀, (X.powersetCard 5).filter (fun G => (A₀, P₀) ∈ assign G),
    hprod.1, (Finset.mem_powersetCard.mp hP0).1, (Finset.mem_powersetCard.mp hP0).2,
    Finset.filter_subset (fun G => (A₀, P₀) ∈ assign G) (X.powersetCard 5), hfiber, ?_⟩
  intro G hG
  have hG5 : G ∈ X.powersetCard 5 := (Finset.mem_filter.mp hG).1
  have hassign : (A₀, P₀) ∈ assign G := (Finset.mem_filter.mp hG).2
  simp only [assign, dif_pos hG5] at hassign
  simp only [Finset.mem_insert, Finset.mem_singleton] at hassign
  obtain ⟨hT', hU', hT3', hU3', hne', hrT', hrU'⟩ := hspec G hG5
  rcases hassign with h | h
  · have h1 := Prod.mk.inj h
    refine ⟨T G hG5, U G hG5, r G hG5, hT', hU', hT3', hU3', hne', hrT', hrU', Or.inl ?_⟩
    rw [(hslot G hG5).2.1, ← h1.2, ← h1.1]
  · have h1 := Prod.mk.inj h
    refine ⟨T G hG5, U G hG5, r G hG5, hT', hU', hT3', hU3', hne', hrT', hrU', Or.inr ?_⟩
    rw [(hslot G hG5).2.2.1, ← h1.2, ← h1.1]

end Erdos827Core
