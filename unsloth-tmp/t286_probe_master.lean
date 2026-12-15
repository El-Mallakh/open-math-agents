import Mathlib

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

-- t286 probe 3: the BOOST >= B14 MASTER DECOMPOSITION LEMMA (H1's core piece).
-- Design: H := C14fin.filter (· ∈ O') (head clauses), N := the complement (witness
-- clauses), V := H ∪ N.biUnion WqFin ⊆ O' (per clause: head ↦ {q} ⊆ O'; witness ↦
-- WqFin q ⊆ O'). Chain:
--   B14 = boost Ufin = boost (UH ∪ UN) ≤ boost(UH)·boost(UN) [submult]
--        ≤ (∏_H boost(Wq))·boost(UN) [family submult, f-generalized]
--        ≤ (∏_H q/(q-1))·boost(UN) [clause_rat pointwise] = boost(H)·boost(UN)
--        = boost(V) [H ∩ UN = ∅ via the 14 disjointness decides] ≤ boost(O') [antitone]
-- The family submultiplicativity is generalized to arbitrary f : ι -> Finset ℕ.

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

lemma boost_finite_submultiplicative_f {ι : Type*} (I : Finset ι) (f : ι → Finset ℕ)
    (hf : ∀ i ∈ I, ∀ x ∈ f i, 2 ≤ x) :
    boost (I.biUnion f) ≤ ∏ i ∈ I, boost (f i) := by
  classical
  revert hf
  refine Finset.induction_on I ?base ?step
  · intro _
    simp [boost]
  · intro a s ha ih hf
    have hsub : ∀ x ∈ f a ∪ s.biUnion f, 2 ≤ x := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_biUnion] at hx ⊢
      rcases hx with h | h
      · exact hf a (Finset.mem_insert_self a s) x h
      · obtain ⟨i, hi, hx'⟩ := h
        exact hf i (Finset.mem_insert_of_mem hi) x hx'
    have hnonneg : 0 ≤ boost (f a) := boost_nonneg (f a) (hf a (Finset.mem_insert_self a s))
    rw [Finset.biUnion_insert]
    calc boost (f a ∪ s.biUnion f) ≤ boost (f a) * boost (s.biUnion f) :=
        boost_submultiplicative (f a) (s.biUnion f) hsub
      _ ≤ boost (f a) * ∏ i ∈ s, boost (f i) :=
        mul_le_mul_of_nonneg_left (ih (fun i hi x hx => hf i (Finset.mem_insert_of_mem hi) x hx)) hnonneg
      _ = ∏ i ∈ insert a s, boost (f i) :=
        (Finset.prod_insert (f := fun i => boost (f i)) ha).symm

-- ============ kit (generated; constants parsed + python-asserted) ============

def SP97list : List ℕ :=
  [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,
   137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,
   263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,
   401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541]

def SP97fin : Finset ℕ := SP97list.toFinset

def C14list : List ℕ := [7, 11, 13, 17, 19, 31, 37, 41, 47, 61, 73, 97, 173, 179]

def C14fin : Finset ℕ := C14list.toFinset

def WqFin (q : ℕ) : Finset ℕ := SP97fin.filter (fun w => q < w ∧ w % q = 1)

def UList : List ℕ :=
  [23,29,43,53,67,71,79,83,89,103,113,127,131,137,149,157,191,197,199,211,223,229,239,281,283,
   293,307,311,313,331,337,347,353,359,367,373,379,389,397,409,419,421,439,443,449,457,463,491,
   521]

def Ufin : Finset ℕ := UList.toFinset

def B14N : ℕ := 471230813760619885453501775257965447882635054850903863301307934634387523521171074144005859847949768769601759280727

def B14D : ℕ := 333560424624207038127079647292799971598673868000007895822582186811693170844440590528580051819737288540160000000000

-- cheap kernel facts (membership/bounds only - NO primality evaluation)
example : C14fin.biUnion WqFin = Ufin := by decide

example : ∀ q ∈ C14fin, ¬ (q ∈ Ufin) := by decide

example : ∀ w ∈ Ufin, 2 ≤ w := by decide

example : Ufin.card = 49 := by decide

lemma wqfin_subset_U (q : ℕ) (hq : q ∈ C14fin) : WqFin q ⊆ Ufin := by
  have h1 : WqFin q ⊆ C14fin.biUnion WqFin := by
    intro x hx
    simp only [Finset.mem_biUnion]
    exact ⟨q, hq, hx⟩
  have h2 : C14fin.biUnion WqFin = Ufin := by decide
  rwa [h2] at h1

lemma nat_cert_7 : 7 * ∏ w ∈ WqFin 7, (w - 1) ≥ 6 * ∏ w ∈ WqFin 7, w := by decide

lemma clause_rat_7 : (7 : ℚ) / ((7 : ℚ) - 1) ≥ boost (WqFin 7) := by
  have hc : 7 * ∏ w ∈ WqFin 7, (w - 1) ≥ 6 * ∏ w ∈ WqFin 7, w := nat_cert_7
  have h8 : ∀ w ∈ WqFin 7, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [WqFin, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ WqFin 7, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ WqFin 7, ((w : ℚ) - 1) = (∏ w ∈ WqFin 7, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ WqFin 7, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ WqFin 7, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ WqFin 7, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (7 : ℚ) - 1)]
  have hcast : ((6 : ℚ)) * (∏ w ∈ WqFin 7, w : ℕ) ≤ (7 : ℚ) * (∏ w ∈ WqFin 7, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ WqFin 7, (w : ℚ)) * ((7 : ℚ) - 1) = ((6 : ℚ)) * (∏ w ∈ WqFin 7, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (7 : ℚ) * ∏ w ∈ WqFin 7, ((w : ℚ) - 1) = (7 : ℚ) * (∏ w ∈ WqFin 7, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

lemma nat_cert_11 : 11 * ∏ w ∈ WqFin 11, (w - 1) ≥ 10 * ∏ w ∈ WqFin 11, w := by decide

lemma clause_rat_11 : (11 : ℚ) / ((11 : ℚ) - 1) ≥ boost (WqFin 11) := by
  have hc : 11 * ∏ w ∈ WqFin 11, (w - 1) ≥ 10 * ∏ w ∈ WqFin 11, w := nat_cert_11
  have h8 : ∀ w ∈ WqFin 11, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [WqFin, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ WqFin 11, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ WqFin 11, ((w : ℚ) - 1) = (∏ w ∈ WqFin 11, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ WqFin 11, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ WqFin 11, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ WqFin 11, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (11 : ℚ) - 1)]
  have hcast : ((10 : ℚ)) * (∏ w ∈ WqFin 11, w : ℕ) ≤ (11 : ℚ) * (∏ w ∈ WqFin 11, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ WqFin 11, (w : ℚ)) * ((11 : ℚ) - 1) = ((10 : ℚ)) * (∏ w ∈ WqFin 11, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (11 : ℚ) * ∏ w ∈ WqFin 11, ((w : ℚ) - 1) = (11 : ℚ) * (∏ w ∈ WqFin 11, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

lemma nat_cert_13 : 13 * ∏ w ∈ WqFin 13, (w - 1) ≥ 12 * ∏ w ∈ WqFin 13, w := by decide

lemma clause_rat_13 : (13 : ℚ) / ((13 : ℚ) - 1) ≥ boost (WqFin 13) := by
  have hc : 13 * ∏ w ∈ WqFin 13, (w - 1) ≥ 12 * ∏ w ∈ WqFin 13, w := nat_cert_13
  have h8 : ∀ w ∈ WqFin 13, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [WqFin, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ WqFin 13, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ WqFin 13, ((w : ℚ) - 1) = (∏ w ∈ WqFin 13, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ WqFin 13, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ WqFin 13, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ WqFin 13, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (13 : ℚ) - 1)]
  have hcast : ((12 : ℚ)) * (∏ w ∈ WqFin 13, w : ℕ) ≤ (13 : ℚ) * (∏ w ∈ WqFin 13, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ WqFin 13, (w : ℚ)) * ((13 : ℚ) - 1) = ((12 : ℚ)) * (∏ w ∈ WqFin 13, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (13 : ℚ) * ∏ w ∈ WqFin 13, ((w : ℚ) - 1) = (13 : ℚ) * (∏ w ∈ WqFin 13, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

lemma nat_cert_17 : 17 * ∏ w ∈ WqFin 17, (w - 1) ≥ 16 * ∏ w ∈ WqFin 17, w := by decide

lemma clause_rat_17 : (17 : ℚ) / ((17 : ℚ) - 1) ≥ boost (WqFin 17) := by
  have hc : 17 * ∏ w ∈ WqFin 17, (w - 1) ≥ 16 * ∏ w ∈ WqFin 17, w := nat_cert_17
  have h8 : ∀ w ∈ WqFin 17, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [WqFin, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ WqFin 17, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ WqFin 17, ((w : ℚ) - 1) = (∏ w ∈ WqFin 17, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ WqFin 17, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ WqFin 17, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ WqFin 17, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (17 : ℚ) - 1)]
  have hcast : ((16 : ℚ)) * (∏ w ∈ WqFin 17, w : ℕ) ≤ (17 : ℚ) * (∏ w ∈ WqFin 17, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ WqFin 17, (w : ℚ)) * ((17 : ℚ) - 1) = ((16 : ℚ)) * (∏ w ∈ WqFin 17, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (17 : ℚ) * ∏ w ∈ WqFin 17, ((w : ℚ) - 1) = (17 : ℚ) * (∏ w ∈ WqFin 17, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

lemma nat_cert_19 : 19 * ∏ w ∈ WqFin 19, (w - 1) ≥ 18 * ∏ w ∈ WqFin 19, w := by decide

lemma clause_rat_19 : (19 : ℚ) / ((19 : ℚ) - 1) ≥ boost (WqFin 19) := by
  have hc : 19 * ∏ w ∈ WqFin 19, (w - 1) ≥ 18 * ∏ w ∈ WqFin 19, w := nat_cert_19
  have h8 : ∀ w ∈ WqFin 19, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [WqFin, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ WqFin 19, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ WqFin 19, ((w : ℚ) - 1) = (∏ w ∈ WqFin 19, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ WqFin 19, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ WqFin 19, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ WqFin 19, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (19 : ℚ) - 1)]
  have hcast : ((18 : ℚ)) * (∏ w ∈ WqFin 19, w : ℕ) ≤ (19 : ℚ) * (∏ w ∈ WqFin 19, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ WqFin 19, (w : ℚ)) * ((19 : ℚ) - 1) = ((18 : ℚ)) * (∏ w ∈ WqFin 19, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (19 : ℚ) * ∏ w ∈ WqFin 19, ((w : ℚ) - 1) = (19 : ℚ) * (∏ w ∈ WqFin 19, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

lemma nat_cert_31 : 31 * ∏ w ∈ WqFin 31, (w - 1) ≥ 30 * ∏ w ∈ WqFin 31, w := by decide

lemma clause_rat_31 : (31 : ℚ) / ((31 : ℚ) - 1) ≥ boost (WqFin 31) := by
  have hc : 31 * ∏ w ∈ WqFin 31, (w - 1) ≥ 30 * ∏ w ∈ WqFin 31, w := nat_cert_31
  have h8 : ∀ w ∈ WqFin 31, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [WqFin, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ WqFin 31, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ WqFin 31, ((w : ℚ) - 1) = (∏ w ∈ WqFin 31, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ WqFin 31, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ WqFin 31, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ WqFin 31, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (31 : ℚ) - 1)]
  have hcast : ((30 : ℚ)) * (∏ w ∈ WqFin 31, w : ℕ) ≤ (31 : ℚ) * (∏ w ∈ WqFin 31, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ WqFin 31, (w : ℚ)) * ((31 : ℚ) - 1) = ((30 : ℚ)) * (∏ w ∈ WqFin 31, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (31 : ℚ) * ∏ w ∈ WqFin 31, ((w : ℚ) - 1) = (31 : ℚ) * (∏ w ∈ WqFin 31, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

lemma nat_cert_37 : 37 * ∏ w ∈ WqFin 37, (w - 1) ≥ 36 * ∏ w ∈ WqFin 37, w := by decide

lemma clause_rat_37 : (37 : ℚ) / ((37 : ℚ) - 1) ≥ boost (WqFin 37) := by
  have hc : 37 * ∏ w ∈ WqFin 37, (w - 1) ≥ 36 * ∏ w ∈ WqFin 37, w := nat_cert_37
  have h8 : ∀ w ∈ WqFin 37, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [WqFin, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ WqFin 37, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ WqFin 37, ((w : ℚ) - 1) = (∏ w ∈ WqFin 37, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ WqFin 37, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ WqFin 37, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ WqFin 37, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (37 : ℚ) - 1)]
  have hcast : ((36 : ℚ)) * (∏ w ∈ WqFin 37, w : ℕ) ≤ (37 : ℚ) * (∏ w ∈ WqFin 37, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ WqFin 37, (w : ℚ)) * ((37 : ℚ) - 1) = ((36 : ℚ)) * (∏ w ∈ WqFin 37, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (37 : ℚ) * ∏ w ∈ WqFin 37, ((w : ℚ) - 1) = (37 : ℚ) * (∏ w ∈ WqFin 37, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

lemma nat_cert_41 : 41 * ∏ w ∈ WqFin 41, (w - 1) ≥ 40 * ∏ w ∈ WqFin 41, w := by decide

lemma clause_rat_41 : (41 : ℚ) / ((41 : ℚ) - 1) ≥ boost (WqFin 41) := by
  have hc : 41 * ∏ w ∈ WqFin 41, (w - 1) ≥ 40 * ∏ w ∈ WqFin 41, w := nat_cert_41
  have h8 : ∀ w ∈ WqFin 41, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [WqFin, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ WqFin 41, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ WqFin 41, ((w : ℚ) - 1) = (∏ w ∈ WqFin 41, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ WqFin 41, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ WqFin 41, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ WqFin 41, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (41 : ℚ) - 1)]
  have hcast : ((40 : ℚ)) * (∏ w ∈ WqFin 41, w : ℕ) ≤ (41 : ℚ) * (∏ w ∈ WqFin 41, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ WqFin 41, (w : ℚ)) * ((41 : ℚ) - 1) = ((40 : ℚ)) * (∏ w ∈ WqFin 41, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (41 : ℚ) * ∏ w ∈ WqFin 41, ((w : ℚ) - 1) = (41 : ℚ) * (∏ w ∈ WqFin 41, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

lemma nat_cert_47 : 47 * ∏ w ∈ WqFin 47, (w - 1) ≥ 46 * ∏ w ∈ WqFin 47, w := by decide

lemma clause_rat_47 : (47 : ℚ) / ((47 : ℚ) - 1) ≥ boost (WqFin 47) := by
  have hc : 47 * ∏ w ∈ WqFin 47, (w - 1) ≥ 46 * ∏ w ∈ WqFin 47, w := nat_cert_47
  have h8 : ∀ w ∈ WqFin 47, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [WqFin, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ WqFin 47, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ WqFin 47, ((w : ℚ) - 1) = (∏ w ∈ WqFin 47, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ WqFin 47, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ WqFin 47, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ WqFin 47, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (47 : ℚ) - 1)]
  have hcast : ((46 : ℚ)) * (∏ w ∈ WqFin 47, w : ℕ) ≤ (47 : ℚ) * (∏ w ∈ WqFin 47, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ WqFin 47, (w : ℚ)) * ((47 : ℚ) - 1) = ((46 : ℚ)) * (∏ w ∈ WqFin 47, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (47 : ℚ) * ∏ w ∈ WqFin 47, ((w : ℚ) - 1) = (47 : ℚ) * (∏ w ∈ WqFin 47, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

lemma nat_cert_61 : 61 * ∏ w ∈ WqFin 61, (w - 1) ≥ 60 * ∏ w ∈ WqFin 61, w := by decide

lemma clause_rat_61 : (61 : ℚ) / ((61 : ℚ) - 1) ≥ boost (WqFin 61) := by
  have hc : 61 * ∏ w ∈ WqFin 61, (w - 1) ≥ 60 * ∏ w ∈ WqFin 61, w := nat_cert_61
  have h8 : ∀ w ∈ WqFin 61, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [WqFin, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ WqFin 61, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ WqFin 61, ((w : ℚ) - 1) = (∏ w ∈ WqFin 61, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ WqFin 61, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ WqFin 61, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ WqFin 61, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (61 : ℚ) - 1)]
  have hcast : ((60 : ℚ)) * (∏ w ∈ WqFin 61, w : ℕ) ≤ (61 : ℚ) * (∏ w ∈ WqFin 61, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ WqFin 61, (w : ℚ)) * ((61 : ℚ) - 1) = ((60 : ℚ)) * (∏ w ∈ WqFin 61, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (61 : ℚ) * ∏ w ∈ WqFin 61, ((w : ℚ) - 1) = (61 : ℚ) * (∏ w ∈ WqFin 61, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

lemma nat_cert_73 : 73 * ∏ w ∈ WqFin 73, (w - 1) ≥ 72 * ∏ w ∈ WqFin 73, w := by decide

lemma clause_rat_73 : (73 : ℚ) / ((73 : ℚ) - 1) ≥ boost (WqFin 73) := by
  have hc : 73 * ∏ w ∈ WqFin 73, (w - 1) ≥ 72 * ∏ w ∈ WqFin 73, w := nat_cert_73
  have h8 : ∀ w ∈ WqFin 73, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [WqFin, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ WqFin 73, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ WqFin 73, ((w : ℚ) - 1) = (∏ w ∈ WqFin 73, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ WqFin 73, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ WqFin 73, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ WqFin 73, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (73 : ℚ) - 1)]
  have hcast : ((72 : ℚ)) * (∏ w ∈ WqFin 73, w : ℕ) ≤ (73 : ℚ) * (∏ w ∈ WqFin 73, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ WqFin 73, (w : ℚ)) * ((73 : ℚ) - 1) = ((72 : ℚ)) * (∏ w ∈ WqFin 73, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (73 : ℚ) * ∏ w ∈ WqFin 73, ((w : ℚ) - 1) = (73 : ℚ) * (∏ w ∈ WqFin 73, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

lemma nat_cert_97 : 97 * ∏ w ∈ WqFin 97, (w - 1) ≥ 96 * ∏ w ∈ WqFin 97, w := by decide

lemma clause_rat_97 : (97 : ℚ) / ((97 : ℚ) - 1) ≥ boost (WqFin 97) := by
  have hc : 97 * ∏ w ∈ WqFin 97, (w - 1) ≥ 96 * ∏ w ∈ WqFin 97, w := nat_cert_97
  have h8 : ∀ w ∈ WqFin 97, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [WqFin, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ WqFin 97, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ WqFin 97, ((w : ℚ) - 1) = (∏ w ∈ WqFin 97, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ WqFin 97, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ WqFin 97, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ WqFin 97, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (97 : ℚ) - 1)]
  have hcast : ((96 : ℚ)) * (∏ w ∈ WqFin 97, w : ℕ) ≤ (97 : ℚ) * (∏ w ∈ WqFin 97, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ WqFin 97, (w : ℚ)) * ((97 : ℚ) - 1) = ((96 : ℚ)) * (∏ w ∈ WqFin 97, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (97 : ℚ) * ∏ w ∈ WqFin 97, ((w : ℚ) - 1) = (97 : ℚ) * (∏ w ∈ WqFin 97, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

lemma nat_cert_173 : 173 * ∏ w ∈ WqFin 173, (w - 1) ≥ 172 * ∏ w ∈ WqFin 173, w := by decide

lemma clause_rat_173 : (173 : ℚ) / ((173 : ℚ) - 1) ≥ boost (WqFin 173) := by
  have hc : 173 * ∏ w ∈ WqFin 173, (w - 1) ≥ 172 * ∏ w ∈ WqFin 173, w := nat_cert_173
  have h8 : ∀ w ∈ WqFin 173, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [WqFin, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ WqFin 173, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ WqFin 173, ((w : ℚ) - 1) = (∏ w ∈ WqFin 173, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ WqFin 173, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ WqFin 173, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ WqFin 173, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (173 : ℚ) - 1)]
  have hcast : ((172 : ℚ)) * (∏ w ∈ WqFin 173, w : ℕ) ≤ (173 : ℚ) * (∏ w ∈ WqFin 173, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ WqFin 173, (w : ℚ)) * ((173 : ℚ) - 1) = ((172 : ℚ)) * (∏ w ∈ WqFin 173, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (173 : ℚ) * ∏ w ∈ WqFin 173, ((w : ℚ) - 1) = (173 : ℚ) * (∏ w ∈ WqFin 173, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

lemma nat_cert_179 : 179 * ∏ w ∈ WqFin 179, (w - 1) ≥ 178 * ∏ w ∈ WqFin 179, w := by decide

lemma clause_rat_179 : (179 : ℚ) / ((179 : ℚ) - 1) ≥ boost (WqFin 179) := by
  have hc : 179 * ∏ w ∈ WqFin 179, (w - 1) ≥ 178 * ∏ w ∈ WqFin 179, w := nat_cert_179
  have h8 : ∀ w ∈ WqFin 179, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [WqFin, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ WqFin 179, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ WqFin 179, ((w : ℚ) - 1) = (∏ w ∈ WqFin 179, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ WqFin 179, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ WqFin 179, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ WqFin 179, ((w : ℚ) - 1) := by
    refine Finset.prod_pos (fun w hw => ?_)
    have h1w : (1 : ℚ) < (w : ℚ) := by exact_mod_cast (show 1 < w by have := h8 w hw; omega)
    linarith
  rw [ge_iff_le]
  simp only [boost]
  rw [Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < (179 : ℚ) - 1)]
  have hcast : ((178 : ℚ)) * (∏ w ∈ WqFin 179, w : ℕ) ≤ (179 : ℚ) * (∏ w ∈ WqFin 179, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ WqFin 179, (w : ℚ)) * ((179 : ℚ) - 1) = ((178 : ℚ)) * (∏ w ∈ WqFin 179, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (179 : ℚ) * ∏ w ∈ WqFin 179, ((w : ℚ) - 1) = (179 : ℚ) * (∏ w ∈ WqFin 179, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast

-- clause_rat for arbitrary clause primes (14-case split)
lemma clause_rat_general (q : ℕ) (hq : q ∈ C14fin) :
    (q : ℚ) / ((q : ℚ) - 1) ≥ boost (WqFin q) := by
  simp only [C14fin, C14list, List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact clause_rat_7
  · exact clause_rat_11
  · exact clause_rat_13
  · exact clause_rat_17
  · exact clause_rat_19
  · exact clause_rat_31
  · exact clause_rat_37
  · exact clause_rat_41
  · exact clause_rat_47
  · exact clause_rat_61
  · exact clause_rat_73
  · exact clause_rat_97
  · exact clause_rat_173
  · exact clause_rat_179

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

-- extra cheap kit decides for the sanity examples
example : ∀ q ∈ SP97fin, 2 ≤ q := by decide

example : C14fin ⊆ SP97fin := by decide

-- ============ THE MASTER DECOMPOSITION LEMMA ============

lemma boost_ge_B14_master (O' : Finset ℕ) (hO2 : ∀ q ∈ O', 2 ≤ q)
    (hcl : ∀ q ∈ C14fin, q ∈ O' ∨ WqFin q ⊆ O') :
    (B14N : ℚ) / B14D ≤ boost O' := by
  classical
  set H := C14fin.filter (fun q => q ∈ O')
  set N := C14fin.filter (fun q => ¬ q ∈ O')
  have hHN : H ∪ N = C14fin := by
    ext z
    simp only [H, N, Finset.mem_union, Finset.mem_filter]
    tauto
  have hUfin : C14fin.biUnion WqFin = Ufin := by decide
  have hge2U : ∀ w ∈ Ufin, 2 ≤ w := by decide
  have hnotU : ∀ q ∈ C14fin, ¬ q ∈ Ufin := by decide
  have hsubU : H.biUnion WqFin ∪ N.biUnion WqFin ⊆ Ufin := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with ⟨q, hq, hx'⟩ | ⟨q, hq, hx'⟩
    · exact wqfin_subset_U q ((Finset.mem_filter.mp hq).1) hx'
    · exact wqfin_subset_U q ((Finset.mem_filter.mp hq).1) hx'
  have hVsub : H ∪ N.biUnion WqFin ⊆ O' := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with h | ⟨q, hq, hx'⟩
    · exact (Finset.mem_filter.mp h).2
    · have hqC : q ∈ C14fin := (Finset.mem_filter.mp hq).1
      have hqnot : ¬ q ∈ O' := (Finset.mem_filter.mp hq).2
      rcases hcl q hqC with hqO' | hW
      · exact absurd hqO' hqnot
      · exact hW hx'
  have hdisjHU : Disjoint H (N.biUnion WqFin) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hx1C : x ∈ C14fin := (Finset.mem_filter.mp hx1).1
    obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hx2
    have hqC : q ∈ C14fin := (Finset.mem_filter.mp hq).1
    have hxU : x ∈ Ufin := wqfin_subset_U q hqC hxq
    exact hnotU x hx1C hxU
  have hnnUN : 0 ≤ boost (N.biUnion WqFin) :=
    boost_nonneg (N.biUnion WqFin) (fun x hx => hge2U x (hsubU (Finset.mem_union.mpr (Or.inr hx))))
  calc (B14N : ℚ) / B14D
      = boost Ufin := boost_U_eq.symm
    _ = boost (H.biUnion WqFin ∪ N.biUnion WqFin) := by
        have h1 : H.biUnion WqFin ∪ N.biUnion WqFin = (H ∪ N).biUnion WqFin := by
          ext x
          simp only [Finset.mem_union, Finset.mem_biUnion]
          constructor
          · rintro (⟨a, ha, hx⟩ | ⟨a, ha, hx⟩)
            · exact ⟨a, Or.inl ha, hx⟩
            · exact ⟨a, Or.inr ha, hx⟩
          · rintro ⟨a, ha, hx⟩
            rcases ha with ha | ha
            · exact Or.inl ⟨a, ha, hx⟩
            · exact Or.inr ⟨a, ha, hx⟩
        rw [h1, hHN, hUfin]
    _ ≤ boost (H.biUnion WqFin) * boost (N.biUnion WqFin) :=
        boost_submultiplicative (H.biUnion WqFin) (N.biUnion WqFin)
          (fun x hx => hge2U x (hsubU hx))
    _ ≤ (∏ q ∈ H, boost (WqFin q)) * boost (N.biUnion WqFin) := by
        refine mul_le_mul_of_nonneg_right (boost_finite_submultiplicative_f H WqFin ?hf) hnnUN
        intro q hq x hx
        exact hge2U x (wqfin_subset_U q ((Finset.mem_filter.mp hq).1) hx)
    _ ≤ (∏ q ∈ H, (q : ℚ) / ((q : ℚ) - 1)) * boost (N.biUnion WqFin) := by
        refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod ?nn ?le) hnnUN
        · intro q hq
          exact boost_nonneg (WqFin q)
            (fun x hx => hge2U x (wqfin_subset_U q ((Finset.mem_filter.mp hq).1) hx))
        · intro q hq
          exact (clause_rat_general q ((Finset.mem_filter.mp hq).1)).le
    _ = boost H * boost (N.biUnion WqFin) := by
        congr 1
    _ = boost (H ∪ N.biUnion WqFin) := (boost_union_disjoint H (N.biUnion WqFin) hdisjHU).symm
    _ ≤ boost O' := boost_le_of_subset (H ∪ N.biUnion WqFin) O' hVsub hO2

-- sanity 1: Ufin itself satisfies the clauses (witness branch) -> B14 <= boost Ufin
example : (B14N : ℚ) / B14D ≤ boost Ufin :=
  boost_ge_B14_master Ufin (by decide) (fun q hq => Or.inr (wqfin_subset_U q hq))

-- sanity 2: SP97fin satisfies the clauses (head branch) -> B14 <= boost SP97fin = 1/m97
example : (B14N : ℚ) / B14D ≤ boost SP97fin :=
  boost_ge_B14_master SP97fin (by decide)
    (fun q hq => Or.inl ((by decide : C14fin ⊆ SP97fin) hq))
