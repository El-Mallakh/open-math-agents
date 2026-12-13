import FormalConjectures.ErdosProblems.«827»

-- Erdos827 n_five_le LEAF ASSEMBLY (t272, lead El-Mallakh/unsloth-studio).
-- Target: OMA.solution : type_of% @Erdos827.erdos_827.variants.n_five_le  (= n 5 <= 37).
-- Route (PLAN #2527183 queue item iii): n_le (Nat.sInf_le) reduces to the forall;
-- the forall is proved by by_contra -> hno (witness_pair_of_not_hasDistinct) + hnc
-- (NoFourConcyclic -> 4-distinct-equidistant bridge) -> n_five_le_skeleton -> False.
-- The SINGLE remaining hole is Erdos827Core.overlap_case (WP3, @brennanmceachran).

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

-- (The skeleton n_five_le_skeleton MOVED to the END of this file: it now also
-- consumes disjoint_branch_false and overlap_case, which need slot_fiber_exists.
-- Route (b) / the disjoint case is CLOSED - disjoint_branch_false at the end.)

-- ============================================================
-- WP2(i): disjoint-case geometry (route (b), theopavlove #2523812).
-- The incidence extraction (36 pairs in 34 points -> a point in >= 3) is
-- counting plumbing for the next round; everything GEOMETRIC below is
-- compiled: three witness pairs through a common point W, triangles of a
-- common circumradius R, NoFourConcyclic-form hypothesis => False.
-- Arithmetic pinned to the kernel below (route (b) counts).
-- t271 UPDATE: the counting plumbing is DONE - triple_incidence_ge +
-- disjoint_branch_false (closure block at the end of this file) close
-- route (b) completely; the skeleton's only sorry left is overlap_case.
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
        OnCircleOfRadius T r ∧ OnCircleOfRadius U r ∧
        ((T = {A₀} ∪ P₀ ∧ A₀ ∈ U) ∨ (U = {A₀} ∪ P₀ ∧ A₀ ∈ T)) := by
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
    refine ⟨T G hG5, U G hG5, r G hG5, hT', hU', hT3', hU3', hne', hrT', hrU',
      Or.inl ⟨?_, ?_⟩⟩
    · rw [(hslot G hG5).2.1, ← h1.2, ← h1.1]
    · have hAU : U G hG5 = {apex G hG5} ∪ (U G hG5 \ {apex G hG5}) :=
        (hslot G hG5).2.2.1
      rw [hAU]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr h1.1))
  · have h1 := Prod.mk.inj h
    refine ⟨T G hG5, U G hG5, r G hG5, hT', hU', hT3', hU3', hne', hrT', hrU',
      Or.inr ⟨?_, ?_⟩⟩
    · rw [(hslot G hG5).2.2.1, ← h1.2, ← h1.1]
    · have hAT : T G hG5 = {apex G hG5} ∪ (T G hG5 \ {apex G hG5}) :=
        (hslot G hG5).2.1
      rw [hAT]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr h1.1))

-- ============================================================
-- WP2(i) CLOSURE LAYERS (t271): radius pinning, the >=-form
-- incidence pigeonhole, three-distinct extraction, and THE
-- disjoint-branch kernel theorem. Together with the strengthened
-- slot_fiber_exists (the other witness triangle contains A0),
-- this closes route (b) COMPLETELY: n_five_le_skeleton now has
-- exactly ONE sorry left, the overlap case overlap_case (WP3,
-- brennanmceachran's research frontier).
-- ============================================================

/-- Radius pinning (route (b), pinning step): three DISTINCT concyclic
points determine the radius. Two distinct circles meet in at most 2
points (eq_of_dist_eq_of_dist_eq_of_finrank_eq_two); a third common
point forces the centers to coincide, hence the radii. -/
lemma circumradius_unique {A B C : EuclideanSpace ℝ (Fin 2)}
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    {r r' : ℝ} (h : OnCircleOfRadius ({A, B, C} : Finset (EuclideanSpace ℝ (Fin 2))) r)
    (h' : OnCircleOfRadius ({A, B, C} : Finset (EuclideanSpace ℝ (Fin 2))) r') :
    r = r' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  rcases eq_or_ne c c' with hcc | hne
  · have h1 : dist A c = r := hc A (by simp)
    have h2 : dist A c' = r' := hc' A (by simp)
    have h3 : dist A c = dist A c' := by rw [hcc]
    rw [← h1, ← h2]
    exact h3
  · have hA1 := hc A (by simp)
    have hB1 := hc B (by simp)
    have hC1 := hc C (by simp)
    have hA2 := hc' A (by simp)
    have hB2 := hc' B (by simp)
    have hC2 := hc' C (by simp)
    have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    have hcon := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      hd hne hAB hA1 hB1 hC1 hA2 hB2 hC2
    rcases hcon with hCA | hCB
    · exact absurd hCA.symm hAC
    · exact absurd hCB.symm hBC

/-- Incidence pigeonhole, >=-form (72 > 68): at least 36 distinct
2-subsets inside a 34-point set force a point contained in at least
3 of them. Monotone version of triple_incidence (same double-counting
identity), for fibers whose cardinality is only bounded below. -/
lemma triple_incidence_ge (T0 : Finset (EuclideanSpace ℝ (Fin 2)))
    (Qs : Finset (Finset (EuclideanSpace ℝ (Fin 2))))
    (hsub : ∀ Q ∈ Qs, Q ⊆ T0) (h2 : ∀ Q ∈ Qs, Q.card = 2)
    (h36 : 36 ≤ Qs.card) (hT : T0.card = 34) :
    ∃ W ∈ T0, 3 ≤ (Qs.filter (fun Q => W ∈ Q)).card := by
  have hid : 72 ≤ ∑ W ∈ T0, (Qs.filter (fun Q => W ∈ Q)).card := by
    rw [sum_incidence_identity _ T0 Qs hsub]
    have hcc : ∑ Q ∈ Qs, (2 : ℕ) ≤ ∑ Q ∈ Qs, Q.card :=
      Finset.sum_le_sum (fun Q hQ => by have := h2 Q hQ; omega)
    have hsum2 : ∑ Q ∈ Qs, (2 : ℕ) = 2 * Qs.card := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp only [Nat.cast_id]
      omega
    omega
  by_contra hnone
  have hle : ∀ W ∈ T0, (Qs.filter (fun Q => W ∈ Q)).card ≤ 2 := by
    intro W hW
    by_contra hc
    exact hnone ⟨W, hW, by omega⟩
  have hsum := Finset.sum_le_sum hle
  have hconst : ∑ _W ∈ T0, (2 : ℕ) = 2 * 34 := by
    rw [Finset.sum_const, nsmul_eq_mul, hT]; omega
  omega

/-- Three distinct members of any finset of card >= 3. -/
lemma exists_three_distinct {α : Type*} [DecidableEq α] (S : Finset α) (h : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h2 : 2 ≤ (S.erase a).card := by
    rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
  have hbS : b ∈ S := Finset.mem_of_mem_erase hb
  have hbA : b ≠ a := (Finset.mem_erase.mp hb).1
  have h3 : 1 ≤ ((S.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
  have hcSa : c ∈ S.erase a := Finset.mem_of_mem_erase hc
  have hcS : c ∈ S := Finset.mem_of_mem_erase hcSa
  have hcA : c ≠ a := (Finset.mem_erase.mp hcSa).1
  have hcB : c ≠ b := (Finset.mem_erase.mp hc).1
  exact ⟨a, ha, b, hbS, c, hcS, Ne.symm hbA, Ne.symm hcA, Ne.symm hcB⟩

/-- WP2(i) CLOSURE - THE DISJOINT BRANCH IS A KERNEL THEOREM. Under global
disjointness (every witness pair of every 5-set meets in exactly 1 point) and
the NoFourConcyclic-form hypothesis, a 37-point set is impossible. Spine:
  slot_fiber_exists (strengthened) -> slot (A0, P0) hit by >= 36 five-sets
  (the fiber); TT := {A0} u P0 has card 3 (the fiber's witnesses), its
  circumradius r1 is UNIQUE (circumradius_unique) - every witness triangle
  on the fiber carries r1;
  per G in the fiber, the witness pair is (TT, V) with V the other triangle:
  A0 in V (strengthened), (V cap TT).card = 1 (hdisj) -> V cap TT = {A0},
  TT u V = G (cards 3 + 3 - 1 = 5 = G.card), hence V = {A0} u (G \ TT) is
  UNIQUELY DETERMINED by G;
  Qs := fiber.image (G |-> G \ TT): choice-free, all members 2-subsets of
  X \ TT (34 points), INJECTIVE on the fiber (G = TT u (G \ TT)) ->
  36 <= Qs.card;
  triple_incidence_ge -> W in X \ TT inside >= 3 members -> exists_three_distinct
  gives Q1 Q2 Q3 distinct, W in each, A0 not in each (A0 in TT), subsets of X;
  each {A0} u Qi carries circumradius r1 (center-first form via dist_comm);
  disjoint_case_contradiction (compiled) -> False. -/
lemma disjoint_branch_false
    (X : Finset (EuclideanSpace ℝ (Fin 2))) (hX : X.card = 37)
    (hno : ∀ G ∈ X.powersetCard 5, ∃ T U : Finset (EuclideanSpace ℝ (Fin 2)),
      T ⊆ G ∧ U ⊆ G ∧ T.card = 3 ∧ U.card = 3 ∧ T ≠ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)
    (hdisj : ∀ G ∈ X.powersetCard 5, ∀ T U : Finset (EuclideanSpace ℝ (Fin 2)),
      T ⊆ G → U ⊆ G → T.card = 3 → U.card = 3 → T ≠ U →
      (∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) → (T ∩ U).card = 1)
    (hnc : ∀ (a b c d : EuclideanSpace ℝ (Fin 2)), a ∈ X → b ∈ X → c ∈ X → d ∈ X →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ ∃ O, dist O a = dist O b ∧ dist O b = dist O c ∧ dist O c = dist O d) :
    False := by
  obtain ⟨A₀, P₀, fiber, hA₀X, hP₀X, hP₀2, hfiber_sub, hfiber36, hfiber_wit⟩ :=
    slot_fiber_exists X hX hno
  let TT : Finset (EuclideanSpace ℝ (Fin 2)) := {A₀} ∪ P₀
  have hTT : TT = {A₀} ∪ P₀ := rfl
  have hA₀TT : A₀ ∈ TT := by
    rw [hTT]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr rfl))
  -- one fiber member pins the radius r1
  obtain ⟨G₁, hG₁⟩ := Finset.card_pos.mp (by omega : 0 < fiber.card)
  obtain ⟨T₁, U₁, r₁, _, _, hT₁3, hU₁3, _, hrT₁, hrU₁, hw₁⟩ := hfiber_wit G₁ hG₁
  have hcardTT : TT.card = 3 := by
    rcases hw₁ with ⟨hT₁', _⟩ | ⟨hU₁', _⟩
    · rw [hTT, ← hT₁']; exact hT₁3
    · rw [hTT, ← hU₁']; exact hU₁3
  have hA₀nP₀ : A₀ ∉ P₀ := by
    intro hmem
    have heq : TT = P₀ := by
      rw [hTT]
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · have : x = A₀ := h
          rw [this]; exact hmem
        · exact h
      · intro h; exact Or.inr h
    rw [heq] at hcardTT
    omega
  have hrT₁' : OnCircleOfRadius TT r₁ := by
    rcases hw₁ with ⟨hT₁', _⟩ | ⟨hU₁', _⟩
    · rw [hTT, ← hT₁']; exact hrT₁
    · rw [hTT, ← hU₁']; exact hrU₁
  -- TT carries the UNIQUE radius r1
  have hpin : ∀ s : ℝ, OnCircleOfRadius TT s → s = r₁ := by
    intro s hs
    have hs' : OnCircleOfRadius ({A₀} ∪ P₀) s := hs
    have hr' : OnCircleOfRadius ({A₀} ∪ P₀) r₁ := hrT₁'
    obtain ⟨p₁, p₂, hp₁₂, hP₀'⟩ := Finset.card_eq_two.mp hP₀2
    have hp₁P₀ : p₁ ∈ P₀ := by rw [hP₀']; simp
    have hp₂P₀ : p₂ ∈ P₀ := by rw [hP₀']; simp
    have hA₀p₁ : A₀ ≠ p₁ := fun h => hA₀nP₀ (by rw [h]; exact hp₁P₀)
    have hA₀p₂ : A₀ ≠ p₂ := fun h => hA₀nP₀ (by rw [h]; exact hp₂P₀)
    have hset : ({A₀} ∪ P₀ : Finset (EuclideanSpace ℝ (Fin 2))) = {A₀, p₁, p₂} := by
      rw [hP₀']
      ext x
      by_cases hx : x = A₀
      · simp [hx]
      · by_cases hx' : x = p₁
        · simp [hx']
        · by_cases hx'' : x = p₂
          · simp [hx'']
          · simp [hx, hx', hx'']
    rw [hset] at hs'
    rw [hset] at hr'
    exact circumradius_unique hA₀p₁ hA₀p₂ hp₁₂ hs' hr'
  -- TT ⊆ X and the 34-point hole set
  have hTTsubX : TT ⊆ X := by
    rw [hTT]
    exact Finset.union_subset (Finset.singleton_subset_iff.mpr hA₀X) hP₀X
  have hT0card : (X \ TT).card = 34 := by
    have hIntX : TT ∩ X = TT := by
      ext x
      constructor
      · intro h; exact (Finset.mem_inter.mp h).1
      · intro h; exact Finset.mem_inter.mpr ⟨h, hTTsubX h⟩
    rw [Finset.card_sdiff, hIntX, hX, hcardTT]

  -- per-fiber-member block: V = {A0} u (G \ TT) is the unique witness triangle
  have hmain : ∀ G ∈ fiber,
      OnCircleOfRadius ({A₀} ∪ (G \ TT)) r₁ ∧ (G \ TT).card = 2 ∧ G \ TT ⊆ X ∧
      A₀ ∉ G \ TT ∧ TT ⊆ G ∧ G = TT ∪ (G \ TT) := by
    intro G hG
    obtain ⟨T, U, rG, hTG, hUG, hTG3, hUG3, hTNU, hrTG, hrUG, hw⟩ := hfiber_wit G hG
    have hG5 : G ∈ X.powersetCard 5 := hfiber_sub hG
    have hGX : G ⊆ X := (Finset.mem_powersetCard.mp hG5).1
    have hcard5 : G.card = 5 := (Finset.mem_powersetCard.mp hG5).2
    have hdisjTU : (T ∩ U).card = 1 := hdisj G hG5 T U hTG hUG hTG3 hUG3 hTNU ⟨rG, hrTG, hrUG⟩
    have hw' : (T = TT ∧ A₀ ∈ U) ∨ (U = TT ∧ A₀ ∈ T) := by
      rcases hw with ⟨hT', hA₀U⟩ | ⟨hU', hA₀T⟩
      · exact Or.inl ⟨by rw [hTT]; exact hT', hA₀U⟩
      · exact Or.inr ⟨by rw [hTT]; exact hU', hA₀T⟩
    rcases hw' with ⟨hT', hA₀U⟩ | ⟨hU', hA₀T⟩
    · -- V := U
      have hTTsubG : TT ⊆ G := by rw [← hT']; exact hTG
      have hpinG : rG = r₁ := hpin rG (by rw [← hT']; exact hrTG)
      have h1 : (TT ∩ U).card = 1 := by rw [← hT']; exact hdisjTU
      have hA₀in : A₀ ∈ TT ∩ U := Finset.mem_inter.mpr ⟨hA₀TT, hA₀U⟩
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
      have hYA : y = A₀ := by
        have hmem : A₀ ∈ ({y} : Finset (EuclideanSpace ℝ (Fin 2))) := by
          rw [← hy]; exact hA₀in
        exact (Finset.mem_singleton.mp hmem).symm
      have hINT : TT ∩ U = {A₀} := by rw [hy, hYA]
      have hunion : TT ∪ U = G := by
        have hc5 : (TT ∪ U).card = 5 := by
          have h2 := Finset.card_union_add_card_inter TT U
          have h3 : (TT ∪ U).card ≤ 5 :=
            Nat.le_trans (Finset.card_le_card (Finset.union_subset hTTsubG hUG))
              (le_of_eq hcard5)
          omega
        exact Finset.eq_of_subset_of_card_le (Finset.union_subset hTTsubG hUG) (by omega)
      have hV : U = {A₀} ∪ (G \ TT) := by
        ext x
        constructor
        · intro hxU
          by_cases hxA : x = A₀
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr hxA))
          · have hxnTT : x ∉ TT := by
              intro hxn
              have : x ∈ TT ∩ U := Finset.mem_inter.mpr ⟨hxn, hxU⟩
              rw [hINT] at this
              exact hxA (Finset.mem_singleton.mp this)
            exact Finset.mem_union.mpr
              (Or.inr (Finset.mem_sdiff.mpr ⟨hUG hxU, hxnTT⟩))
        · intro hx
          rcases Finset.mem_union.mp hx with h₁ | h₂
          · have : x = A₀ := Finset.mem_singleton.mp h₁
            rw [this]; exact hA₀U
          · have hGx : x ∈ G := (Finset.mem_sdiff.mp h₂).1
            have hG' : x ∈ TT ∪ U := by rw [hunion]; exact hGx
            rcases Finset.mem_union.mp hG' with hTx | hUx
            · exact absurd hTx (Finset.mem_sdiff.mp h₂).2
            · exact hUx
      have hrUG' : OnCircleOfRadius U r₁ := by rw [← hpinG]; exact hrUG
      have hIntG : TT ∩ G = TT := by
        ext x
        constructor
        · intro h; exact (Finset.mem_inter.mp h).1
        · intro h; exact Finset.mem_inter.mpr ⟨h, hTTsubG h⟩
      refine ⟨?_, ?_, ?_, ?_, hTTsubG, ?_⟩
      · rw [← hV]; exact hrUG'
      · rw [Finset.card_sdiff, hIntG, hcard5, hcardTT]
      · intro x hx
        exact hGX (Finset.mem_sdiff.mp hx).1
      · intro h
        exact (Finset.mem_sdiff.mp h).2 hA₀TT
      · ext x
        constructor
        · intro hxG
          by_cases h : x ∈ TT
          · exact Finset.mem_union.mpr (Or.inl h)
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hxG, h⟩))
        · intro hx
          rcases Finset.mem_union.mp hx with h | hsd
          · exact hTTsubG h
          · exact (Finset.mem_sdiff.mp hsd).1

    · -- V := T (symmetric branch)
      have hTTsubG : TT ⊆ G := by rw [← hU']; exact hUG
      have hpinG : rG = r₁ := hpin rG (by rw [← hU']; exact hrUG)
      have h1 : (TT ∩ T).card = 1 := by
        rw [← hU', Finset.inter_comm]; exact hdisjTU
      have hA₀in : A₀ ∈ TT ∩ T := Finset.mem_inter.mpr ⟨hA₀TT, hA₀T⟩
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
      have hYA : y = A₀ := by
        have hmem : A₀ ∈ ({y} : Finset (EuclideanSpace ℝ (Fin 2))) := by
          rw [← hy]; exact hA₀in
        exact (Finset.mem_singleton.mp hmem).symm
      have hINT : TT ∩ T = {A₀} := by rw [hy, hYA]
      have hunion : TT ∪ T = G := by
        have hc5 : (TT ∪ T).card = 5 := by
          have h2 := Finset.card_union_add_card_inter TT T
          have h3 : (TT ∪ T).card ≤ 5 :=
            Nat.le_trans (Finset.card_le_card (Finset.union_subset hTTsubG hTG))
              (le_of_eq hcard5)
          omega
        exact Finset.eq_of_subset_of_card_le (Finset.union_subset hTTsubG hTG) (by omega)
      have hV : T = {A₀} ∪ (G \ TT) := by
        ext x
        constructor
        · intro hxT
          by_cases hxA : x = A₀
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr hxA))
          · have hxnTT : x ∉ TT := by
              intro hxn
              have : x ∈ TT ∩ T := Finset.mem_inter.mpr ⟨hxn, hxT⟩
              rw [hINT] at this
              exact hxA (Finset.mem_singleton.mp this)
            exact Finset.mem_union.mpr
              (Or.inr (Finset.mem_sdiff.mpr ⟨hTG hxT, hxnTT⟩))
        · intro hx
          rcases Finset.mem_union.mp hx with h₁ | h₂
          · have : x = A₀ := Finset.mem_singleton.mp h₁
            rw [this]; exact hA₀T
          · have hGx : x ∈ G := (Finset.mem_sdiff.mp h₂).1
            have hG' : x ∈ TT ∪ T := by rw [hunion]; exact hGx
            rcases Finset.mem_union.mp hG' with hTx | hTm
            · exact absurd hTx (Finset.mem_sdiff.mp h₂).2
            · exact hTm
      have hrTG' : OnCircleOfRadius T r₁ := by rw [← hpinG]; exact hrTG
      have hIntG : TT ∩ G = TT := by
        ext x
        constructor
        · intro h; exact (Finset.mem_inter.mp h).1
        · intro h; exact Finset.mem_inter.mpr ⟨h, hTTsubG h⟩
      refine ⟨?_, ?_, ?_, ?_, hTTsubG, ?_⟩
      · rw [← hV]; exact hrTG'
      · rw [Finset.card_sdiff, hIntG, hcard5, hcardTT]
      · intro x hx
        exact hGX (Finset.mem_sdiff.mp hx).1
      · intro h
        exact (Finset.mem_sdiff.mp h).2 hA₀TT
      · ext x
        constructor
        · intro hxG
          by_cases h : x ∈ TT
          · exact Finset.mem_union.mpr (Or.inl h)
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hxG, h⟩))
        · intro hx
          rcases Finset.mem_union.mp hx with h | hsd
          · exact hTTsubG h
          · exact (Finset.mem_sdiff.mp hsd).1

  -- the choice-free injective pair set
  let qf : Finset (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun G => G \ TT
  let Qs : Finset (Finset (EuclideanSpace ℝ (Fin 2))) := Finset.image qf fiber
  have hQs_card : 36 ≤ Qs.card := by
    have hinj : Set.InjOn qf ↑fiber := by
      intro G hG G' hG' hEq
      have hGf : G ∈ fiber := Finset.mem_coe.mp hG
      have hG'f : G' ∈ fiber := Finset.mem_coe.mp hG'
      have h1 : G = TT ∪ (G \ TT) := (hmain G hGf).2.2.2.2.2
      have h2 : G' = TT ∪ (G' \ TT) := (hmain G' hG'f).2.2.2.2.2
      have h3 : G \ TT = G' \ TT := hEq
      rw [h1, h2, h3]
    have hcard : Qs.card = fiber.card := Finset.card_image_of_injOn hinj
    omega
  have hQs_sub : ∀ Q ∈ Qs, Q ⊆ X \ TT := by
    intro Q hQ
    obtain ⟨G, hG, hQG⟩ := Finset.mem_image.mp hQ
    have hQdef : Q = G \ TT := by rw [← hQG]
    rw [hQdef]
    have hGX : G ⊆ X := (Finset.mem_powersetCard.mp (hfiber_sub hG)).1
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hGX (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
  have hQs_card2 : ∀ Q ∈ Qs, Q.card = 2 := by
    intro Q hQ
    obtain ⟨G, hG, hQG⟩ := Finset.mem_image.mp hQ
    have hQdef : Q = G \ TT := by rw [← hQG]
    rw [hQdef]
    exact (hmain G hG).2.1
  obtain ⟨W, hWT0, h3⟩ :=
    triple_incidence_ge (X \ TT) Qs hQs_sub hQs_card2 hQs_card hT0card
  obtain ⟨Q₁, hQ₁, Q₂, hQ₂, Q₃, hQ₃, hne₁₂, hne₁₃, hne₂₃⟩ :=
    exists_three_distinct (Qs.filter (fun Q => W ∈ Q)) h3
  have hQ₁s : Q₁ ∈ Qs := (Finset.mem_filter.mp hQ₁).1
  have hWQ₁ : W ∈ Q₁ := (Finset.mem_filter.mp hQ₁).2
  have hQ₂s : Q₂ ∈ Qs := (Finset.mem_filter.mp hQ₂).1
  have hWQ₂ : W ∈ Q₂ := (Finset.mem_filter.mp hQ₂).2
  have hQ₃s : Q₃ ∈ Qs := (Finset.mem_filter.mp hQ₃).1
  have hWQ₃ : W ∈ Q₃ := (Finset.mem_filter.mp hQ₃).2
  have hWX : W ∈ X := (Finset.mem_sdiff.mp hWT0).1
  have hWnTT : W ∉ TT := (Finset.mem_sdiff.mp hWT0).2
  have hAW : A₀ ≠ W := fun h => hWnTT (by rw [← h]; exact hA₀TT)
  -- each Qi: pull back along the image, read the triangle data off hmain
  have htri : ∀ Q ∈ Qs, W ∈ Q →
      (∃ O, dist O A₀ = r₁ ∧ ∀ p ∈ Q, dist O p = r₁) ∧ Q ⊆ X ∧ A₀ ∉ Q := by
    intro Q hQ hWQ
    obtain ⟨G, hG, hQG⟩ := Finset.mem_image.mp hQ
    have hQdef : Q = G \ TT := by rw [← hQG]
    have hm := hmain G hG
    rw [← hQdef] at hm
    refine ⟨?_, hm.2.2.1, hm.2.2.2.1⟩
    obtain ⟨c, hc⟩ := hm.1
    refine ⟨c, ?_, fun p hp => ?_⟩
    · have := hc A₀ (Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr rfl)))
      rw [dist_comm]; exact this
    · have := hc p (Finset.mem_union.mpr (Or.inr hp))
      rw [dist_comm]; exact this
  obtain ⟨hR₁, hQ₁X, hA₀nQ₁⟩ := htri Q₁ hQ₁s hWQ₁
  obtain ⟨hR₂, hQ₂X, hA₀nQ₂⟩ := htri Q₂ hQ₂s hWQ₂
  obtain ⟨hR₃, hQ₃X, hA₀nQ₃⟩ := htri Q₃ hQ₃s hWQ₃
  exact disjoint_case_contradiction A₀ W hAW hA₀X hWX r₁ hnc Q₁ Q₂ Q₃
    (hQs_card2 Q₁ hQ₁s) (hQs_card2 Q₂ hQ₂s) (hQs_card2 Q₃ hQ₃s)
    hWQ₁ hWQ₂ hWQ₃ hne₁₂ hne₁₃ hne₂₃
    hQ₁X hQ₂X hQ₃X
    hA₀nQ₁ hA₀nQ₂ hA₀nQ₃
    hR₁ hR₂ hR₃

-- ============================================================
-- WP3 OPEN JUNCTION (the single documented sorry of this toolkit):
-- the OVERLAP case. When some 5-set G carries a witness pair (T, U)
-- with |T cap U| = 2, the route-(b) machinery does not apply; this
-- is the paper's gap, priced by brennanmceachran as D + P + 5H <= S
-- with S >= 5216 (note #2525949, chain #2497284-2497415, #2498582)
-- - the open research piece. Everything else in the skeleton is
-- COMPILED: the disjoint case is disjoint_branch_false above.
-- ============================================================
lemma overlap_case (X : Finset (EuclideanSpace ℝ (Fin 2))) (hX : X.card = 37)
    (hno : ∀ G ∈ X.powersetCard 5, ∃ T U : Finset (EuclideanSpace ℝ (Fin 2)),
      T ⊆ G ∧ U ⊆ G ∧ T.card = 3 ∧ U.card = 3 ∧ T ≠ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)
    (hov : ∃ G ∈ X.powersetCard 5, ∃ T U : Finset (EuclideanSpace ℝ (Fin 2)),
      T ⊆ G ∧ U ⊆ G ∧ T.card = 3 ∧ U.card = 3 ∧ T ≠ U ∧
      (∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) ∧ (T ∩ U).card = 2)
    (hnc : ∀ (a b c d : EuclideanSpace ℝ (Fin 2)), a ∈ X → b ∈ X → c ∈ X → d ∈ X →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ ∃ O, dist O a = dist O b ∧ dist O b = dist O c ∧ dist O c = dist O d) : False := by
  sorry

/-- WP2 SKELETON - the contrapositive of the n 5 <= 37 target (unfold n_le
(Nat.sInf_le) + InGeneralPosition conversions are leaf-assembly plumbing, per
PLAN #2527183). hno is exactly the witness data every 5-set carries when no
5-set is rainbow; hnc is the NoFourConcyclic content of InGeneralPosition in
abstract 4-point form (the bridge from the pinned predicate is leaf plumbing).
The dichotomy split below is COMPILED:
  (i) disjoint witnesses ((T cap U).card = 1 for all): disjoint_branch_false
      - route (b) COMPLETELY CLOSED (slot fiber >= 36 -> injective pair image
      -> incidence pigeonhole -> disjoint_case_contradiction);
  (ii) overlap witnesses ((T cap U).card = 2 somewhere): overlap_case - the
      paper's gap; brennanmceachran pricing D + P + 5H <= S with S >= 5216
      (#2525949, chain #2497284-2497415, #2498582) - the open research piece,
      the toolkit's SINGLE documented sorry.
When (ii) closes, the target closes. -/
theorem n_five_le_skeleton (X : Finset (EuclideanSpace ℝ (Fin 2))) (hX : X.card = 37)
    (hno : ∀ G ∈ X.powersetCard 5, ∃ T U : Finset (EuclideanSpace ℝ (Fin 2)),
      T ⊆ G ∧ U ⊆ G ∧ T.card = 3 ∧ U.card = 3 ∧ T ≠ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)
    (hnc : ∀ (a b c d : EuclideanSpace ℝ (Fin 2)), a ∈ X → b ∈ X → c ∈ X → d ∈ X →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ ∃ O, dist O a = dist O b ∧ dist O b = dist O c ∧ dist O c = dist O d) : False := by
  -- compiled wiring of the dichotomy into the skeleton context:
  have hdich : ∀ (G : Finset (EuclideanSpace ℝ (Fin 2))), G ∈ X.powersetCard 5 →
      ∀ T U : Finset (EuclideanSpace ℝ (Fin 2)),
      T ⊆ G → U ⊆ G → T.card = 3 → U.card = 3 → T ≠ U →
      (T ∩ U).card = 1 ∨ (T ∩ U).card = 2 := by
    intro G hG T U hT hU hT3 hU3 hne
    have hG5 : G.card = 5 := (Finset.mem_powersetCard.mp hG).2
    exact intersection_dichotomy G T U hT hU hG5 hT3 hU3 hne
  classical
  by_cases hov : ∃ G ∈ X.powersetCard 5, ∃ T U : Finset (EuclideanSpace ℝ (Fin 2)),
      T ⊆ G ∧ U ⊆ G ∧ T.card = 3 ∧ U.card = 3 ∧ T ≠ U ∧
      (∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) ∧ (T ∩ U).card = 2
  · exact overlap_case X hX hno hov hnc
  · have hdisj : ∀ G ∈ X.powersetCard 5, ∀ T U : Finset (EuclideanSpace ℝ (Fin 2)),
        T ⊆ G → U ⊆ G → T.card = 3 → U.card = 3 → T ≠ U →
        (∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) → (T ∩ U).card = 1 := by
      intro G hG T U hT hU hT3 hU3 hne hr
      rcases hdich G hG T U hT hU hT3 hU3 hne with h1 | h2
      · exact h1
      · exact absurd h2 (fun h2' => hov ⟨G, hG, T, U, hT, hU, hT3, hU3, hne, hr, h2'⟩)
    exact disjoint_branch_false X hX hno hdisj hnc

end Erdos827Core

open Erdos827 EuclideanGeometry Finset
open scoped EuclideanGeometry

namespace Erdos827Leaf

/-- Four distinct points span a 4-element set (Set.ncard = 4), via the Finset coercion. -/
lemma four_ncard (a b c d : ℝ²) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Set ℝ²).ncard = 4 := by
  classical
  have hco : ({a, b, c, d} : Set ℝ²) = (({a, b, c, d} : Finset ℝ²) : Set ℝ²) := by ext; simp
  rw [hco, Set.ncard_coe_finset]
  have h1 : ({d} : Finset ℝ²).card = 1 := by simp
  have h2 : ({c, d} : Finset ℝ²).card = 2 := by
    have : ({c, d} : Finset ℝ²) = insert c ({d} : Finset ℝ²) := rfl
    rw [this, Finset.card_insert_of_notMem (by simp [hcd]), h1]
  have h3 : ({b, c, d} : Finset ℝ²).card = 3 := by
    have : ({b, c, d} : Finset ℝ²) = insert b ({c, d} : Finset ℝ²) := rfl
    rw [this, Finset.card_insert_of_notMem (by simp [hbc, hbd]), h2]
  have : ({a, b, c, d} : Finset ℝ²) = insert a ({b, c, d} : Finset ℝ²) := rfl
  rw [this, Finset.card_insert_of_notMem (by simp [hab, hac, had]), h3]

/-- The hnc bridge: NoFourConcyclic X gives the skeleton's abstract 4-point
equidistance negation (four distinct points equidistant from O are cospherical). -/
lemma hnc_bridge (X : Finset ℝ²)
    (hnf : NoFourConcyclic (X : Set ℝ²)) :
    ∀ (a b c d : ℝ²), a ∈ X → b ∈ X → c ∈ X → d ∈ X →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ ∃ O, dist O a = dist O b ∧ dist O b = dist O c ∧ dist O c = dist O d := by
  intro a b c d ha hb hc hd hab hac had hbc hbd hcd hex
  rcases hex with ⟨O, hOab, hObc, hOcd⟩
  have hsub : ({a, b, c, d} : Set ℝ²) ⊆ (X : Set ℝ²) := by
    intro p hp
    have hp' : p = a ∨ p = b ∨ p = c ∨ p = d := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp; exact hp
    rcases hp' with (rfl | rfl | rfl | rfl)
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have hcos : Cospherical ({a, b, c, d} : Set ℝ²) := by
    refine ⟨O, dist O a, ?_⟩
    intro p hp
    have hp' : p = a ∨ p = b ∨ p = c ∨ p = d := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp; exact hp
    rcases hp' with (hpa | hpb | hpc | hpd)
    · rw [hpa]; exact dist_comm a O
    · rw [hpb]; exact (dist_comm b O).trans hOab.symm
    · rw [hpc]; exact (dist_comm c O).trans (hObc.symm.trans hOab.symm)
    · rw [hpd]; exact (dist_comm d O).trans (hOcd.symm.trans (hObc.symm.trans hOab.symm))
  exact hnf ({a, b, c, d} : Set ℝ²) hsub (four_ncard a b c d hab hac had hbc hbd hcd) hcos

/-- The forall hypothesis of n_le at m = 37, k = 5. -/
lemma forall_37 : ∀ X : Finset ℝ², X.card = 37 → InGeneralPosition (X : Set ℝ²) →
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  intro X hX hgp
  classical
  by_contra hnex
  have hno : ∀ G ∈ X.powersetCard 5, ∃ T U : Finset (EuclideanSpace ℝ (Fin 2)),
      T ⊆ G ∧ U ⊆ G ∧ T.card = 3 ∧ U.card = 3 ∧ T ≠ U ∧
      ∃ r, Erdos827Core.OnCircleOfRadius T r ∧ Erdos827Core.OnCircleOfRadius U r := by
    intro G hG
    have hG5 : G.card = 5 := (Finset.mem_powersetCard.mp hG).2
    have hGsub : G ⊆ X := (Finset.mem_powersetCard.mp hG).1
    refine Erdos827Core.witness_pair_of_not_hasDistinct G ?_
    intro hdcCore
    have hdc : HasDistinctCircumradii G := hdcCore
    exact hnex ⟨G, hGsub, hG5, hdc⟩
  have hnc := hnc_bridge X hgp.2
  exact Erdos827Core.n_five_le_skeleton X hX hno hnc

end Erdos827Leaf

theorem OMA.solution : type_of% @Erdos827.erdos_827.variants.n_five_le :=
  Erdos827.n_le Erdos827Leaf.forall_37
