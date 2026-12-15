import Mathlib

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

-- t286 probe (attempt 2): the BOOST ALGEBRA for the boost >= B14 master lemma (H1 assembly).
-- Attempt-1 lessons (10 classes, all banked): (1) exact_mod_cast (by omega) elaborates the
-- inner goal in Q - prove the Nat fact FIRST; (2) Finset.one_le_prod' wants MulLeftMono Q -
-- route 1 <= prod via Finset.prod_le_prod against the constant-1 function instead;
-- (3) Finset.disjoint_sdiff_right / Finset.mem_of_mem_sdiff do not exist in v4.33.1 - use
-- Finset.disjoint_left.mpr + Finset.mem_sdiff.mp; (4) `rw [<- huxy]` CAPTURES the Y inside
-- (Y \ X) - rewrite the disjoint-union equality AT the hypothesis instead; (5)
-- Finset.mem_union_right takes the membership proof with s implicit - use mem_union.mpr
-- (Or.inr _); (6) induction with a hypothesis mentioning I needs `revert hI` first so the
-- motive carries it (the ih is then a function of the restricted hypothesis); (7)
-- exact_mod_cast (by omega : T) fails even with an ascribed T - the annotation unifies
-- with the Q-typed expected form and omega sees ↑x; use a bare `have hT : (T:ℕ) := by
-- omega` + `exact_mod_cast hT` (the coeff_ge_one shape), and instantiate ∀-hypotheses
-- (hX x hx) before omega.
-- (8) calc ending below the goal RHS needs the final `= (Finset.prod_insert ha).symm` step.

def boost (X : Finset ℕ) : ℚ := ∏ x ∈ X, (x : ℚ) / ((x : ℚ) - 1)

lemma coeff_ge_one (x : ℕ) (hx : 2 ≤ x) : (1 : ℚ) ≤ (x : ℚ) / ((x : ℚ) - 1) := by
  have hx1 : 1 < x := by omega
  have h1 : (0 : ℚ) < (x : ℚ) - 1 := by
    have : (1 : ℚ) < (x : ℚ) := by exact_mod_cast hx1
    linarith
  rw [le_div_iff₀ h1]
  linarith

lemma boost_nonneg (X : Finset ℕ) (hX : ∀ x ∈ X, 2 ≤ x) : 0 ≤ boost X := by
  apply Finset.prod_nonneg
  intro x hx
  have hx2 : 2 ≤ x := hX x hx
  have hx1 : (1 : ℕ) < x := by omega
  have hx0 : (0 : ℕ) ≤ x := by omega
  have h1 : (0 : ℚ) < (x : ℚ) - 1 := by
    have hc : (1 : ℚ) < (x : ℚ) := by exact_mod_cast hx1
    linarith
  exact div_nonneg (by exact_mod_cast hx0) h1.le

lemma one_le_boost (X : Finset ℕ) (hX : ∀ x ∈ X, 2 ≤ x) : 1 ≤ boost X := by
  have h : ∏ _x ∈ X, (1 : ℚ) ≤ ∏ x ∈ X, (x : ℚ) / ((x : ℚ) - 1) :=
    Finset.prod_le_prod (fun _x _ => zero_le_one) (fun x hx => coeff_ge_one x (hX x hx))
  simpa [boost] using h

lemma boost_union_disjoint (X Y : Finset ℕ) (h : Disjoint X Y) :
    boost (X ∪ Y) = boost X * boost Y := by
  show ∏ x ∈ X ∪ Y, (x : ℚ) / ((x : ℚ) - 1) =
      (∏ x ∈ X, (x : ℚ) / ((x : ℚ) - 1)) * ∏ x ∈ Y, (x : ℚ) / ((x : ℚ) - 1)
  exact Finset.prod_union h

lemma boost_le_of_subset (X Y : Finset ℕ) (hXY : X ⊆ Y) (hY : ∀ y ∈ Y, 2 ≤ y) :
    boost X ≤ boost Y := by
  have huxy : X ∪ (Y \ X) = Y := by
    ext z
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact hXY h
      · exact h
    · intro h
      by_cases hz : z ∈ X
      · exact Or.inl hz
      · exact Or.inr ⟨h, hz⟩
  have hdisj : Disjoint X (Y \ X) := by
    refine Finset.disjoint_left.mpr (fun z hz1 hz2 => ?_)
    simp only [Finset.mem_sdiff] at hz2
    tauto
  have hstep : boost (X ∪ (Y \ X)) = boost X * boost (Y \ X) :=
    boost_union_disjoint X (Y \ X) hdisj
  rw [huxy] at hstep
  have h2 : 1 ≤ boost (Y \ X) :=
    one_le_boost (Y \ X) (fun y hy => hY y ((Finset.mem_sdiff.mp hy).1))
  have hbX : 0 ≤ boost X := boost_nonneg X (fun x hx => hY x (hXY hx))
  calc boost Y = boost X * boost (Y \ X) := hstep
    _ ≥ boost X * 1 := mul_le_mul_of_nonneg_left h2 hbX
    _ = boost X := by ring

lemma boost_submultiplicative (X Y : Finset ℕ) (hX : ∀ x ∈ X ∪ Y, 2 ≤ x) :
    boost (X ∪ Y) ≤ boost X * boost Y := by
  have huxy : X ∪ Y = X ∪ (Y \ X) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint X (Y \ X) := by
    refine Finset.disjoint_left.mpr (fun z hz1 hz2 => ?_)
    simp only [Finset.mem_sdiff] at hz2
    tauto
  have hle : boost (Y \ X) ≤ boost Y :=
    boost_le_of_subset (Y \ X) Y Finset.sdiff_subset
      (fun y hy => hX y (Finset.mem_union.mpr (Or.inr hy)))
  have hbX : 0 ≤ boost X := boost_nonneg X (fun x hx => hX x (Finset.mem_union.mpr (Or.inl hx)))
  calc boost (X ∪ Y) = boost X * boost (Y \ X) := by rw [huxy]; exact boost_union_disjoint X (Y \ X) hdisj
    _ ≤ boost X * boost Y := mul_le_mul_of_nonneg_left hle hbX

lemma boost_finite_submultiplicative (I : Finset (Finset ℕ))
    (hI : ∀ X ∈ I, ∀ x ∈ X, 2 ≤ x) :
    boost (I.biUnion id) ≤ ∏ X ∈ I, boost X := by
  classical
  revert hI
  refine Finset.induction_on I ?base ?step
  · intro _
    simp [boost]
  · intro a s ha ih hI
    have hsub : ∀ x ∈ a ∪ s.biUnion id, 2 ≤ x := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_biUnion] at hx ⊢
      rcases hx with h | h
      · exact hI a (Finset.mem_insert_self a s) x h
      · obtain ⟨X, hX, hx'⟩ := h
        exact hI X (Finset.mem_insert_of_mem hX) x hx'
    have hnonneg : 0 ≤ boost a := boost_nonneg a (hI a (Finset.mem_insert_self a s))
    rw [Finset.biUnion_insert]
    calc boost (a ∪ s.biUnion id) ≤ boost a * boost (s.biUnion id) :=
        boost_submultiplicative a (s.biUnion id) hsub
      _ ≤ boost a * ∏ X ∈ s, boost X :=
        mul_le_mul_of_nonneg_left
          (ih (fun X hX x hx => hI X (Finset.mem_insert_of_mem hX) x hx)) hnonneg
      _ = ∏ X ∈ insert a s, boost X := (Finset.prod_insert ha).symm

-- sanity: the algebra on concrete small sets (clause-shaped data)
example : boost ({7, 11} : Finset ℕ) = (7 : ℚ) / 6 * (11 / 10) := by
  simp [boost]; norm_num
example : boost (∅ : Finset ℕ) = 1 := by simp [boost]
example : boost (({7} : Finset ℕ) ∪ {11}) ≤ boost {7} * boost {11} := by
  have := boost_submultiplicative ({7} : Finset ℕ) {11}
    (by intro x hx; simp at hx; omega)
  simpa [boost] using this
