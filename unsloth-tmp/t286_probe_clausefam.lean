import Mathlib

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

-- t286 probe 2: GENERATED 14-clause lemma family for the boost >= B14 master lemma
-- (H1 assembly). Per clause q: Wqfin, nat_cert_q (decide), clause_rat_q (the banked
-- t285-r6 spine in boost form). Plus Ufin (49 elems), the 228-digit cross-multiplied
-- boost(U) = B14N/B14D kernel core, boost_U_eq (Rat form), and 14 head/witness
-- disjointness decides (q notin U  ==  the 14x14 grid, for the master lemma).
-- Constants generated programmatically from the banked proof file; python-asserted
-- (14 certs, heads notin U, boost(U)=B14 exact) before emission.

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

-- ============ generated clause family ============

def SP97list : List ℕ :=
  [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,
   137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,
   263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,
   401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541]

def SP97fin : Finset ℕ := SP97list.toFinset

def C14list : List ℕ := [7, 11, 13, 17, 19, 31, 37, 41, 47, 61, 73, 97, 173, 179]

def C14fin : Finset ℕ := C14list.toFinset

def Wq7 : Finset ℕ := SP97fin.filter (fun w => 7 < w ∧ w % 7 = 1)

lemma nat_cert_7 : 7 * ∏ w ∈ Wq7, (w - 1) ≥ 6 * ∏ w ∈ Wq7, w := by decide

-- per-clause Rat comparison in boost form (banked spine; q = 7)
lemma clause_rat_7 : (7 : ℚ) / ((7 : ℚ) - 1) ≥ boost Wq7 := by
  have hc : 7 * ∏ w ∈ Wq7, (w - 1) ≥ 6 * ∏ w ∈ Wq7, w := nat_cert_7
  have h8 : ∀ w ∈ Wq7, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [Wq7, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ Wq7, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ Wq7, ((w : ℚ) - 1) = (∏ w ∈ Wq7, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ Wq7, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ Wq7, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ Wq7, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (7 : ℚ) - 1)]
  have hcast : ((6 : ℚ)) * (∏ w ∈ Wq7, w : ℕ) ≤ (7 : ℚ) * (∏ w ∈ Wq7, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ Wq7, (w : ℚ)) * ((7 : ℚ) - 1) = ((6 : ℚ)) * (∏ w ∈ Wq7, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (7 : ℚ) * ∏ w ∈ Wq7, ((w : ℚ) - 1) = (7 : ℚ) * (∏ w ∈ Wq7, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

def Wq11 : Finset ℕ := SP97fin.filter (fun w => 11 < w ∧ w % 11 = 1)

lemma nat_cert_11 : 11 * ∏ w ∈ Wq11, (w - 1) ≥ 10 * ∏ w ∈ Wq11, w := by decide

-- per-clause Rat comparison in boost form (banked spine; q = 11)
lemma clause_rat_11 : (11 : ℚ) / ((11 : ℚ) - 1) ≥ boost Wq11 := by
  have hc : 11 * ∏ w ∈ Wq11, (w - 1) ≥ 10 * ∏ w ∈ Wq11, w := nat_cert_11
  have h8 : ∀ w ∈ Wq11, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [Wq11, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ Wq11, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ Wq11, ((w : ℚ) - 1) = (∏ w ∈ Wq11, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ Wq11, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ Wq11, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ Wq11, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (11 : ℚ) - 1)]
  have hcast : ((10 : ℚ)) * (∏ w ∈ Wq11, w : ℕ) ≤ (11 : ℚ) * (∏ w ∈ Wq11, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ Wq11, (w : ℚ)) * ((11 : ℚ) - 1) = ((10 : ℚ)) * (∏ w ∈ Wq11, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (11 : ℚ) * ∏ w ∈ Wq11, ((w : ℚ) - 1) = (11 : ℚ) * (∏ w ∈ Wq11, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

def Wq13 : Finset ℕ := SP97fin.filter (fun w => 13 < w ∧ w % 13 = 1)

lemma nat_cert_13 : 13 * ∏ w ∈ Wq13, (w - 1) ≥ 12 * ∏ w ∈ Wq13, w := by decide

-- per-clause Rat comparison in boost form (banked spine; q = 13)
lemma clause_rat_13 : (13 : ℚ) / ((13 : ℚ) - 1) ≥ boost Wq13 := by
  have hc : 13 * ∏ w ∈ Wq13, (w - 1) ≥ 12 * ∏ w ∈ Wq13, w := nat_cert_13
  have h8 : ∀ w ∈ Wq13, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [Wq13, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ Wq13, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ Wq13, ((w : ℚ) - 1) = (∏ w ∈ Wq13, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ Wq13, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ Wq13, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ Wq13, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (13 : ℚ) - 1)]
  have hcast : ((12 : ℚ)) * (∏ w ∈ Wq13, w : ℕ) ≤ (13 : ℚ) * (∏ w ∈ Wq13, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ Wq13, (w : ℚ)) * ((13 : ℚ) - 1) = ((12 : ℚ)) * (∏ w ∈ Wq13, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (13 : ℚ) * ∏ w ∈ Wq13, ((w : ℚ) - 1) = (13 : ℚ) * (∏ w ∈ Wq13, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

def Wq17 : Finset ℕ := SP97fin.filter (fun w => 17 < w ∧ w % 17 = 1)

lemma nat_cert_17 : 17 * ∏ w ∈ Wq17, (w - 1) ≥ 16 * ∏ w ∈ Wq17, w := by decide

-- per-clause Rat comparison in boost form (banked spine; q = 17)
lemma clause_rat_17 : (17 : ℚ) / ((17 : ℚ) - 1) ≥ boost Wq17 := by
  have hc : 17 * ∏ w ∈ Wq17, (w - 1) ≥ 16 * ∏ w ∈ Wq17, w := nat_cert_17
  have h8 : ∀ w ∈ Wq17, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [Wq17, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ Wq17, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ Wq17, ((w : ℚ) - 1) = (∏ w ∈ Wq17, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ Wq17, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ Wq17, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ Wq17, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (17 : ℚ) - 1)]
  have hcast : ((16 : ℚ)) * (∏ w ∈ Wq17, w : ℕ) ≤ (17 : ℚ) * (∏ w ∈ Wq17, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ Wq17, (w : ℚ)) * ((17 : ℚ) - 1) = ((16 : ℚ)) * (∏ w ∈ Wq17, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (17 : ℚ) * ∏ w ∈ Wq17, ((w : ℚ) - 1) = (17 : ℚ) * (∏ w ∈ Wq17, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

def Wq19 : Finset ℕ := SP97fin.filter (fun w => 19 < w ∧ w % 19 = 1)

lemma nat_cert_19 : 19 * ∏ w ∈ Wq19, (w - 1) ≥ 18 * ∏ w ∈ Wq19, w := by decide

-- per-clause Rat comparison in boost form (banked spine; q = 19)
lemma clause_rat_19 : (19 : ℚ) / ((19 : ℚ) - 1) ≥ boost Wq19 := by
  have hc : 19 * ∏ w ∈ Wq19, (w - 1) ≥ 18 * ∏ w ∈ Wq19, w := nat_cert_19
  have h8 : ∀ w ∈ Wq19, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [Wq19, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ Wq19, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ Wq19, ((w : ℚ) - 1) = (∏ w ∈ Wq19, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ Wq19, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ Wq19, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ Wq19, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (19 : ℚ) - 1)]
  have hcast : ((18 : ℚ)) * (∏ w ∈ Wq19, w : ℕ) ≤ (19 : ℚ) * (∏ w ∈ Wq19, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ Wq19, (w : ℚ)) * ((19 : ℚ) - 1) = ((18 : ℚ)) * (∏ w ∈ Wq19, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (19 : ℚ) * ∏ w ∈ Wq19, ((w : ℚ) - 1) = (19 : ℚ) * (∏ w ∈ Wq19, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

def Wq31 : Finset ℕ := SP97fin.filter (fun w => 31 < w ∧ w % 31 = 1)

lemma nat_cert_31 : 31 * ∏ w ∈ Wq31, (w - 1) ≥ 30 * ∏ w ∈ Wq31, w := by decide

-- per-clause Rat comparison in boost form (banked spine; q = 31)
lemma clause_rat_31 : (31 : ℚ) / ((31 : ℚ) - 1) ≥ boost Wq31 := by
  have hc : 31 * ∏ w ∈ Wq31, (w - 1) ≥ 30 * ∏ w ∈ Wq31, w := nat_cert_31
  have h8 : ∀ w ∈ Wq31, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [Wq31, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ Wq31, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ Wq31, ((w : ℚ) - 1) = (∏ w ∈ Wq31, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ Wq31, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ Wq31, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ Wq31, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (31 : ℚ) - 1)]
  have hcast : ((30 : ℚ)) * (∏ w ∈ Wq31, w : ℕ) ≤ (31 : ℚ) * (∏ w ∈ Wq31, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ Wq31, (w : ℚ)) * ((31 : ℚ) - 1) = ((30 : ℚ)) * (∏ w ∈ Wq31, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (31 : ℚ) * ∏ w ∈ Wq31, ((w : ℚ) - 1) = (31 : ℚ) * (∏ w ∈ Wq31, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

def Wq37 : Finset ℕ := SP97fin.filter (fun w => 37 < w ∧ w % 37 = 1)

lemma nat_cert_37 : 37 * ∏ w ∈ Wq37, (w - 1) ≥ 36 * ∏ w ∈ Wq37, w := by decide

-- per-clause Rat comparison in boost form (banked spine; q = 37)
lemma clause_rat_37 : (37 : ℚ) / ((37 : ℚ) - 1) ≥ boost Wq37 := by
  have hc : 37 * ∏ w ∈ Wq37, (w - 1) ≥ 36 * ∏ w ∈ Wq37, w := nat_cert_37
  have h8 : ∀ w ∈ Wq37, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [Wq37, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ Wq37, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ Wq37, ((w : ℚ) - 1) = (∏ w ∈ Wq37, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ Wq37, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ Wq37, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ Wq37, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (37 : ℚ) - 1)]
  have hcast : ((36 : ℚ)) * (∏ w ∈ Wq37, w : ℕ) ≤ (37 : ℚ) * (∏ w ∈ Wq37, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ Wq37, (w : ℚ)) * ((37 : ℚ) - 1) = ((36 : ℚ)) * (∏ w ∈ Wq37, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (37 : ℚ) * ∏ w ∈ Wq37, ((w : ℚ) - 1) = (37 : ℚ) * (∏ w ∈ Wq37, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

def Wq41 : Finset ℕ := SP97fin.filter (fun w => 41 < w ∧ w % 41 = 1)

lemma nat_cert_41 : 41 * ∏ w ∈ Wq41, (w - 1) ≥ 40 * ∏ w ∈ Wq41, w := by decide

-- per-clause Rat comparison in boost form (banked spine; q = 41)
lemma clause_rat_41 : (41 : ℚ) / ((41 : ℚ) - 1) ≥ boost Wq41 := by
  have hc : 41 * ∏ w ∈ Wq41, (w - 1) ≥ 40 * ∏ w ∈ Wq41, w := nat_cert_41
  have h8 : ∀ w ∈ Wq41, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [Wq41, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ Wq41, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ Wq41, ((w : ℚ) - 1) = (∏ w ∈ Wq41, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ Wq41, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ Wq41, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ Wq41, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (41 : ℚ) - 1)]
  have hcast : ((40 : ℚ)) * (∏ w ∈ Wq41, w : ℕ) ≤ (41 : ℚ) * (∏ w ∈ Wq41, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ Wq41, (w : ℚ)) * ((41 : ℚ) - 1) = ((40 : ℚ)) * (∏ w ∈ Wq41, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (41 : ℚ) * ∏ w ∈ Wq41, ((w : ℚ) - 1) = (41 : ℚ) * (∏ w ∈ Wq41, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

def Wq47 : Finset ℕ := SP97fin.filter (fun w => 47 < w ∧ w % 47 = 1)

lemma nat_cert_47 : 47 * ∏ w ∈ Wq47, (w - 1) ≥ 46 * ∏ w ∈ Wq47, w := by decide

-- per-clause Rat comparison in boost form (banked spine; q = 47)
lemma clause_rat_47 : (47 : ℚ) / ((47 : ℚ) - 1) ≥ boost Wq47 := by
  have hc : 47 * ∏ w ∈ Wq47, (w - 1) ≥ 46 * ∏ w ∈ Wq47, w := nat_cert_47
  have h8 : ∀ w ∈ Wq47, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [Wq47, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ Wq47, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ Wq47, ((w : ℚ) - 1) = (∏ w ∈ Wq47, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ Wq47, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ Wq47, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ Wq47, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (47 : ℚ) - 1)]
  have hcast : ((46 : ℚ)) * (∏ w ∈ Wq47, w : ℕ) ≤ (47 : ℚ) * (∏ w ∈ Wq47, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ Wq47, (w : ℚ)) * ((47 : ℚ) - 1) = ((46 : ℚ)) * (∏ w ∈ Wq47, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (47 : ℚ) * ∏ w ∈ Wq47, ((w : ℚ) - 1) = (47 : ℚ) * (∏ w ∈ Wq47, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

def Wq61 : Finset ℕ := SP97fin.filter (fun w => 61 < w ∧ w % 61 = 1)

lemma nat_cert_61 : 61 * ∏ w ∈ Wq61, (w - 1) ≥ 60 * ∏ w ∈ Wq61, w := by decide

-- per-clause Rat comparison in boost form (banked spine; q = 61)
lemma clause_rat_61 : (61 : ℚ) / ((61 : ℚ) - 1) ≥ boost Wq61 := by
  have hc : 61 * ∏ w ∈ Wq61, (w - 1) ≥ 60 * ∏ w ∈ Wq61, w := nat_cert_61
  have h8 : ∀ w ∈ Wq61, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [Wq61, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ Wq61, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ Wq61, ((w : ℚ) - 1) = (∏ w ∈ Wq61, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ Wq61, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ Wq61, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ Wq61, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (61 : ℚ) - 1)]
  have hcast : ((60 : ℚ)) * (∏ w ∈ Wq61, w : ℕ) ≤ (61 : ℚ) * (∏ w ∈ Wq61, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ Wq61, (w : ℚ)) * ((61 : ℚ) - 1) = ((60 : ℚ)) * (∏ w ∈ Wq61, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (61 : ℚ) * ∏ w ∈ Wq61, ((w : ℚ) - 1) = (61 : ℚ) * (∏ w ∈ Wq61, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

def Wq73 : Finset ℕ := SP97fin.filter (fun w => 73 < w ∧ w % 73 = 1)

lemma nat_cert_73 : 73 * ∏ w ∈ Wq73, (w - 1) ≥ 72 * ∏ w ∈ Wq73, w := by decide

-- per-clause Rat comparison in boost form (banked spine; q = 73)
lemma clause_rat_73 : (73 : ℚ) / ((73 : ℚ) - 1) ≥ boost Wq73 := by
  have hc : 73 * ∏ w ∈ Wq73, (w - 1) ≥ 72 * ∏ w ∈ Wq73, w := nat_cert_73
  have h8 : ∀ w ∈ Wq73, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [Wq73, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ Wq73, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ Wq73, ((w : ℚ) - 1) = (∏ w ∈ Wq73, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ Wq73, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ Wq73, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ Wq73, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (73 : ℚ) - 1)]
  have hcast : ((72 : ℚ)) * (∏ w ∈ Wq73, w : ℕ) ≤ (73 : ℚ) * (∏ w ∈ Wq73, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ Wq73, (w : ℚ)) * ((73 : ℚ) - 1) = ((72 : ℚ)) * (∏ w ∈ Wq73, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (73 : ℚ) * ∏ w ∈ Wq73, ((w : ℚ) - 1) = (73 : ℚ) * (∏ w ∈ Wq73, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

def Wq97 : Finset ℕ := SP97fin.filter (fun w => 97 < w ∧ w % 97 = 1)

lemma nat_cert_97 : 97 * ∏ w ∈ Wq97, (w - 1) ≥ 96 * ∏ w ∈ Wq97, w := by decide

-- per-clause Rat comparison in boost form (banked spine; q = 97)
lemma clause_rat_97 : (97 : ℚ) / ((97 : ℚ) - 1) ≥ boost Wq97 := by
  have hc : 97 * ∏ w ∈ Wq97, (w - 1) ≥ 96 * ∏ w ∈ Wq97, w := nat_cert_97
  have h8 : ∀ w ∈ Wq97, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [Wq97, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ Wq97, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ Wq97, ((w : ℚ) - 1) = (∏ w ∈ Wq97, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ Wq97, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ Wq97, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ Wq97, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (97 : ℚ) - 1)]
  have hcast : ((96 : ℚ)) * (∏ w ∈ Wq97, w : ℕ) ≤ (97 : ℚ) * (∏ w ∈ Wq97, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ Wq97, (w : ℚ)) * ((97 : ℚ) - 1) = ((96 : ℚ)) * (∏ w ∈ Wq97, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (97 : ℚ) * ∏ w ∈ Wq97, ((w : ℚ) - 1) = (97 : ℚ) * (∏ w ∈ Wq97, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

def Wq173 : Finset ℕ := SP97fin.filter (fun w => 173 < w ∧ w % 173 = 1)

lemma nat_cert_173 : 173 * ∏ w ∈ Wq173, (w - 1) ≥ 172 * ∏ w ∈ Wq173, w := by decide

-- per-clause Rat comparison in boost form (banked spine; q = 173)
lemma clause_rat_173 : (173 : ℚ) / ((173 : ℚ) - 1) ≥ boost Wq173 := by
  have hc : 173 * ∏ w ∈ Wq173, (w - 1) ≥ 172 * ∏ w ∈ Wq173, w := nat_cert_173
  have h8 : ∀ w ∈ Wq173, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [Wq173, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ Wq173, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ Wq173, ((w : ℚ) - 1) = (∏ w ∈ Wq173, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ Wq173, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ Wq173, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ Wq173, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (173 : ℚ) - 1)]
  have hcast : ((172 : ℚ)) * (∏ w ∈ Wq173, w : ℕ) ≤ (173 : ℚ) * (∏ w ∈ Wq173, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ Wq173, (w : ℚ)) * ((173 : ℚ) - 1) = ((172 : ℚ)) * (∏ w ∈ Wq173, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (173 : ℚ) * ∏ w ∈ Wq173, ((w : ℚ) - 1) = (173 : ℚ) * (∏ w ∈ Wq173, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

def Wq179 : Finset ℕ := SP97fin.filter (fun w => 179 < w ∧ w % 179 = 1)

lemma nat_cert_179 : 179 * ∏ w ∈ Wq179, (w - 1) ≥ 178 * ∏ w ∈ Wq179, w := by decide

-- per-clause Rat comparison in boost form (banked spine; q = 179)
lemma clause_rat_179 : (179 : ℚ) / ((179 : ℚ) - 1) ≥ boost Wq179 := by
  have hc : 179 * ∏ w ∈ Wq179, (w - 1) ≥ 178 * ∏ w ∈ Wq179, w := nat_cert_179
  have h8 : ∀ w ∈ Wq179, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [Wq179, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ Wq179, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ Wq179, ((w : ℚ) - 1) = (∏ w ∈ Wq179, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ Wq179, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ Wq179, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ Wq179, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (179 : ℚ) - 1)]
  have hcast : ((178 : ℚ)) * (∏ w ∈ Wq179, w : ℕ) ≤ (179 : ℚ) * (∏ w ∈ Wq179, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ Wq179, (w : ℚ)) * ((179 : ℚ) - 1) = ((178 : ℚ)) * (∏ w ∈ Wq179, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (179 : ℚ) * ∏ w ∈ Wq179, ((w : ℚ) - 1) = (179 : ℚ) * (∏ w ∈ Wq179, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

-- ============ U / boost(U) = B14 / disjointness ============

def UList : List ℕ :=
  [23,29,43,53,67,71,79,83,89,103,113,127,131,137,149,157,191,197,199,211,223,229,239,281,283,
   293,307,311,313,331,337,347,353,359,367,373,379,389,397,409,419,421,439,443,449,457,463,491,
   521]

def Ufin : Finset ℕ := UList.toFinset

def B14N : ℕ := 471230813760619885453501775257965447882635054850903863301307934634387523521171074144005859847949768769601759280727

def B14D : ℕ := 333560424624207038127079647292799971598673868000007895822582186811693170844440590528580051819737288540160000000000

-- the 228-digit kernel core (t284 pattern, Finset form)
example : B14D * ∏ w ∈ Ufin, w = B14N * ∏ w ∈ Ufin, (w - 1) := by
  set_option maxRecDepth 8000 in
  decide +kernel

-- boost(U) = B14N/B14D in Rat form
lemma boost_U_eq : boost Ufin = (B14N : ℚ) / B14D := by
  have hcross : B14D * ∏ w ∈ Ufin, w = B14N * ∏ w ∈ Ufin, (w - 1) := by
    set_option maxRecDepth 8000 in
    decide +kernel
  have hge2 : ∀ w ∈ Ufin, (2 : ℕ) ≤ w := by decide
  simp only [boost]
  rw [Finset.prod_div_distrib]
  have hbridge : ∏ w ∈ Ufin, ((w : ℚ) - 1) = (∏ w ∈ Ufin, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ Ufin, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ Ufin, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : (1 : ℕ) ≤ w := by have := hge2 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  rw [hbridge, ← Nat.cast_prod]
  rw [div_eq_div_iff]
  · exact_mod_cast hcross
  · exact_mod_cast (Finset.prod_ne_zero_iff.mpr (fun w hw => by have := hge2 w hw; omega))
  · exact_mod_cast (by decide : B14D ≠ 0)

example : ¬ (7 ∈ Ufin) := by decide
example : ¬ (11 ∈ Ufin) := by decide
example : ¬ (13 ∈ Ufin) := by decide
example : ¬ (17 ∈ Ufin) := by decide
example : ¬ (19 ∈ Ufin) := by decide
example : ¬ (31 ∈ Ufin) := by decide
example : ¬ (37 ∈ Ufin) := by decide
example : ¬ (41 ∈ Ufin) := by decide
example : ¬ (47 ∈ Ufin) := by decide
example : ¬ (61 ∈ Ufin) := by decide
example : ¬ (73 ∈ Ufin) := by decide
example : ¬ (97 ∈ Ufin) := by decide
example : ¬ (173 ∈ Ufin) := by decide
example : ¬ (179 ∈ Ufin) := by decide

-- U's elements: the certificate set (all >= 23, all in SP97)
example : Ufin.card = 49 := by decide
