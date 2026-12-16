-- t321 PORT of step F.H1 (node ...R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1):
-- the density kill, |L| <= 844. Proof body = t289_probe_assembly2.lean VERBATIM
-- (kernel-checked RC=0 empty log; theorem h1_kill : H1), per the reduction header
-- "On merge of #296670 this step closes by port". The local def H1 below is
-- statement-identical to R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 (asserted at generation), so the wrapper
-- typechecks by defeq (delta on both transparent defs).

import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

-- t289 probe ASSEMBLY-2: the COMPLETE H1 density-kill proof (step P9.R2.H1 of the R2
-- reduction, PR #296670). Sections: (1) the t288 kit verbatim (master boost>=B14
-- decomposition + clause family + coversSP97 + clause_deriv + the banked copies),
-- (2) named kit facts, (3) the t287 sieve file (B844list + 14 chunks + covers844),
-- (4) the P844 literals + list-form cross certificate, (5) prod_one_sub_inv,
-- (6) R97/M97/nmin98 + the SP97fin product facts, (7) omega98_large_cap_cert_B14,
-- (8) the abstract swap lemma, (9) the B844 finset facts + P844_prod_eq + the prime
-- gap + P844_le (all t289-newpieces verified), (10) the H1 statement + h1_kill:
-- the density chain P(S) = P(A)*P(L) >= (M97/R97)*B14*P844 > (nmin98+1)/(3*nmin98)
-- >= (n+1)/(3n) = P(S), contradiction. On R2 merge this file becomes the step file
-- (import the reduction module + OMA.solution := h1_kill).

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

-- ============ banked copies ============

/-- Bridge: for squarefree q != 0, phi(q) = prod over prime factors of (p - 1). -/
lemma phi_eq_prod_pred (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

/-- Every prime factor of n is >= 7 (n = 95 mod 96, coprime to 15). -/
lemma factor_ge_7 (n : ℕ) (h95 : n % 96 = 95) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (q : ℕ) (hq : q ∈ n.primeFactors) : 7 ≤ q := by
  have hpp := Nat.prime_of_mem_primeFactors hq
  have hpd := Nat.dvd_of_mem_primeFactors hq
  have hodd : n % 2 = 1 := by omega
  have hq2 : q % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2' | h2'
    · exfalso
      have hdvd : 2 ∣ n := by rw [← h2']; exact hpd
      rw [Nat.dvd_iff_mod_eq_zero] at hdvd
      omega
    · exact h2'
  have hq3 : q ≠ 3 := by
    intro h
    rw [h] at hpd
    exact h3 hpd
  have hq5 : q ≠ 5 := by
    intro h
    rw [h] at hpd
    exact h5 hpd
  have := hpp.two_le
  omega

-- giuga_dvd + pairwise_no_dvd_pred (merged omega=97, verbatim):

lemma giuga_dvd (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) (heq : q + 1 = 3 * q.totient)
    (r : ℕ) (hr : r ∈ q.primeFactors) :
    r ∣ 3 * ∏ p ∈ q.primeFactors.erase r, (p - 1) + 1 := by
  have hprod : ∏ p ∈ q.primeFactors, (p - 1) = (r - 1) * ∏ p ∈ q.primeFactors.erase r, (p - 1) :=
    (Finset.mul_prod_erase q.primeFactors (fun p => p - 1) hr).symm
  have hphi : q.totient = (r - 1) * ∏ p ∈ q.primeFactors.erase r, (p - 1) := by
    rw [phi_eq_prod_pred q hq0 hsq, hprod]
  have hr2 : 2 ≤ r := (Nat.prime_of_mem_primeFactors hr).two_le
  set P := ∏ p ∈ q.primeFactors.erase r, (p - 1) with hPdef
  have heq' : q + 1 = 3 * ((r - 1) * P) := by rw [heq, hphi]
  have hdist : 3 * ((r - 1) * P) = 3 * r * P - 3 * P := by
    calc 3 * ((r - 1) * P) = (3 * (r - 1)) * P := by ring
      _ = (3 * r - 3) * P := by rw [show 3 * (r - 1) = 3 * r - 3 by omega]
      _ = 3 * r * P - 3 * P := Nat.sub_mul (3 * r) 3 P
  have hsum : q + 1 + 3 * P = 3 * r * P := by omega
  have hd1 : r ∣ q := Nat.dvd_of_mem_primeFactors hr
  obtain ⟨k, hk⟩ := hd1
  have hC : r * (3 * P) = r * k + 1 + 3 * P := by
    calc r * (3 * P) = 3 * r * P := by ring
      _ = q + 1 + 3 * P := hsum.symm
      _ = r * k + 1 + 3 * P := by rw [hk]
  have hle : k ≤ 3 * P := by
    by_contra hlt
    have hlt' : 3 * P < k := by omega
    have hrpos : 0 < r := by omega
    have h1 : r * (3 * P) < r * k := Nat.mul_lt_mul_of_pos_left hlt' hrpos
    omega
  have h2 : r * (3 * P - k) + r * k = r * (3 * P) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have h3 : r * (3 * P - k) = 1 + 3 * P := by omega
  exact ⟨3 * P - k, by rw [h3]; omega⟩

/-- PAIRWISE GIUGA: for distinct prime factors p, q of n, p does not divide q - 1.
    (Otherwise the Giuga product for p would vanish mod p, forcing p ∣ 1.) -/
lemma pairwise_no_dvd_pred (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n)
    (heq : n + 1 = 3 * n.totient) (p q : ℕ)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    ¬ p ∣ q - 1 := by
  intro h
  have hq' : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne, hq⟩
  have h1 : (q - 1) ∣ ∏ p' ∈ n.primeFactors.erase p, (p' - 1) :=
    Finset.dvd_prod_of_mem (fun p' => p' - 1) hq'
  have h2 : p ∣ ∏ p' ∈ n.primeFactors.erase p, (p' - 1) := Nat.dvd_trans h h1
  have h3 : p ∣ 3 * ∏ p' ∈ n.primeFactors.erase p, (p' - 1) :=
    Nat.dvd_trans h2 (Nat.dvd_mul_left _ _)
  have h4 := giuga_dvd n hn0 hsq heq p hp
  have h5 : p ∣ 1 := by
    obtain ⟨k, hk⟩ := h4
    obtain ⟨j, hj⟩ := h3
    have hkle : j < k := by
      by_contra hge
      push_neg at hge
      have : p * k ≤ p * j := Nat.mul_le_mul_left _ hge
      omega
    use k - j
    have : p * (k - j) = p * k - p * j := by rw [Nat.mul_sub]
    omega
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have : p ≤ 1 := Nat.le_of_dvd (by norm_num) h5
  omega

-- cover_clause (L113 template, verbatim, Bset97 renamed SP97fin):

/-- If q is a small factor (q in A) then every witness w of q lies in O = SP97fin \ A:
    w in A would give q | w - 1 with q, w distinct factors of n, contradicting
    `pairwise_no_dvd_pred`. If q is not a small factor then q itself lies in O. -/
lemma cover_clause (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (heq : n + 1 = 3 * n.totient)
    (q : ℕ) (Wq : Finset ℕ) (hWqB : ∀ w ∈ Wq, w ∈ SP97fin) (hWqM : ∀ w ∈ Wq, w % q = 1)
    (hWqgt : ∀ w ∈ Wq, q < w) (hqB : q ∈ SP97fin) :
    q ∈ SP97fin \ (n.primeFactors ∩ SP97fin) ∨ Wq ⊆ SP97fin \ (n.primeFactors ∩ SP97fin) := by
  by_cases hqA : q ∈ n.primeFactors ∩ SP97fin
  · right
    intro w hw
    have hwB : w ∈ SP97fin := hWqB w hw
    by_cases hwA : w ∈ n.primeFactors ∩ SP97fin
    · exfalso
      have hqp : q ∈ n.primeFactors := (Finset.mem_inter.mp hqA).1
      have hwp : w ∈ n.primeFactors := (Finset.mem_inter.mp hwA).1
      have hne : q ≠ w := by
        intro h
        have := hWqgt w hw
        rw [h] at this
        omega
      have hdvd : q ∣ w - 1 := by
        have hmod : w % q = 1 := hWqM w hw
        have hd : w = q * (w / q) + 1 := by
          have := Nat.mod_add_div w q
          omega
        use w / q
        omega
      exact pairwise_no_dvd_pred n hn0 hsq heq q w hqp hwp hne hdvd
    · exact Finset.mem_sdiff.mpr ⟨hwB, hwA⟩
  · left
    exact Finset.mem_sdiff.mpr ⟨hqB, hqA⟩

-- ============ new range facts (covers96 pattern) ============

lemma coversSP97 : ∀ q < 542, 7 ≤ q → q ∉ SP97fin → ¬ q.Prime := by
  set_option maxRecDepth 8000 in
  decide +kernel

example : ∀ q ∈ SP97fin, 7 ≤ q ∧ q ≤ 541 := by decide
example : SP97fin.card = 97 := by decide
example : C14fin ⊆ SP97fin := by decide

-- ============ the clause derivation for the master lemma ============

lemma clause_deriv (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (heq : n + 1 = 3 * n.totient)
    (q : ℕ) (hqC : q ∈ C14fin) :
    q ∈ SP97fin \ (n.primeFactors ∩ SP97fin) ∨ WqFin q ⊆ SP97fin \ (n.primeFactors ∩ SP97fin) :=
  cover_clause n hn0 hsq heq q (WqFin q)
    (fun w hw => (Finset.mem_filter.mp hw).1)
    (fun w hw => (Finset.mem_filter.mp hw).2.2)
    (fun w hw => (Finset.mem_filter.mp hw).2.1)
    (by
      have hsub : C14fin ⊆ SP97fin := by decide
      exact hsub hqC)

-- ============ named facts used by the assembly (the kit's anonymous examples stay) ============

lemma nodupSP97 : SP97list.Nodup := by decide

lemma boundsSP97 : ∀ q ∈ SP97fin, 7 ≤ q ∧ q ≤ 541 := by decide

lemma cardSP97 : SP97fin.card = 97 := by decide

lemma C14subSP97 : C14fin ⊆ SP97fin := by decide

lemma SP97fin_ge2 : ∀ q ∈ SP97fin, 2 ≤ q := by decide

def B844list : List ℕ :=
  [547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,
   683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,
   853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,
   1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,
   1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,
   1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,
   1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,
   1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,
   1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,
   1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,
   1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,
   2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,
   2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,
   2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,
   2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,
   2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,
   2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,
   2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,
   3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,
   3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,
   3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,
   3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,
   3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,
   3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,
   3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,
   4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,
   4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,
   4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,
   4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,
   4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,
   4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,
   5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,
   5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,
   5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,
   5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,
   5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,
   5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,
   5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,
   6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,
   6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,
   6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,
   6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,
   6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,
   6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,
   7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,
   7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,
   7457]

def B844fin : Finset ℕ := B844list.toFinset

lemma sieve_chunk1 : ∀ q ∈ Finset.Icc 547 1046, q.Prime → q ∈ B844list := by
  intro q hq hp
  simp only [Finset.mem_Icc] at hq
  obtain ⟨hq1, hq2⟩ := hq
  interval_cases q <;> first | decide | (norm_num at hp; try exact hp)

lemma sieve_chunk2 : ∀ q ∈ Finset.Icc 1047 1546, q.Prime → q ∈ B844list := by
  intro q hq hp
  simp only [Finset.mem_Icc] at hq
  obtain ⟨hq1, hq2⟩ := hq
  interval_cases q <;> first | decide | (norm_num at hp; try exact hp)

lemma sieve_chunk3 : ∀ q ∈ Finset.Icc 1547 2046, q.Prime → q ∈ B844list := by
  intro q hq hp
  simp only [Finset.mem_Icc] at hq
  obtain ⟨hq1, hq2⟩ := hq
  interval_cases q <;> first | decide | (norm_num at hp; try exact hp)

lemma sieve_chunk4 : ∀ q ∈ Finset.Icc 2047 2546, q.Prime → q ∈ B844list := by
  intro q hq hp
  simp only [Finset.mem_Icc] at hq
  obtain ⟨hq1, hq2⟩ := hq
  interval_cases q <;> first | decide | (norm_num at hp; try exact hp)

lemma sieve_chunk5 : ∀ q ∈ Finset.Icc 2547 3046, q.Prime → q ∈ B844list := by
  intro q hq hp
  simp only [Finset.mem_Icc] at hq
  obtain ⟨hq1, hq2⟩ := hq
  interval_cases q <;> first | decide | (norm_num at hp; try exact hp)

lemma sieve_chunk6 : ∀ q ∈ Finset.Icc 3047 3546, q.Prime → q ∈ B844list := by
  intro q hq hp
  simp only [Finset.mem_Icc] at hq
  obtain ⟨hq1, hq2⟩ := hq
  interval_cases q <;> first | decide | (norm_num at hp; try exact hp)

lemma sieve_chunk7 : ∀ q ∈ Finset.Icc 3547 4046, q.Prime → q ∈ B844list := by
  intro q hq hp
  simp only [Finset.mem_Icc] at hq
  obtain ⟨hq1, hq2⟩ := hq
  interval_cases q <;> first | decide | (norm_num at hp; try exact hp)

lemma sieve_chunk8 : ∀ q ∈ Finset.Icc 4047 4546, q.Prime → q ∈ B844list := by
  intro q hq hp
  simp only [Finset.mem_Icc] at hq
  obtain ⟨hq1, hq2⟩ := hq
  interval_cases q <;> first | decide | (norm_num at hp; try exact hp)

lemma sieve_chunk9 : ∀ q ∈ Finset.Icc 4547 5046, q.Prime → q ∈ B844list := by
  intro q hq hp
  simp only [Finset.mem_Icc] at hq
  obtain ⟨hq1, hq2⟩ := hq
  interval_cases q <;> first | decide | (norm_num at hp; try exact hp)

lemma sieve_chunk10 : ∀ q ∈ Finset.Icc 5047 5546, q.Prime → q ∈ B844list := by
  intro q hq hp
  simp only [Finset.mem_Icc] at hq
  obtain ⟨hq1, hq2⟩ := hq
  interval_cases q <;> first | decide | (norm_num at hp; try exact hp)

lemma sieve_chunk11 : ∀ q ∈ Finset.Icc 5547 6046, q.Prime → q ∈ B844list := by
  intro q hq hp
  simp only [Finset.mem_Icc] at hq
  obtain ⟨hq1, hq2⟩ := hq
  interval_cases q <;> first | decide | (norm_num at hp; try exact hp)

lemma sieve_chunk12 : ∀ q ∈ Finset.Icc 6047 6546, q.Prime → q ∈ B844list := by
  intro q hq hp
  simp only [Finset.mem_Icc] at hq
  obtain ⟨hq1, hq2⟩ := hq
  interval_cases q <;> first | decide | (norm_num at hp; try exact hp)

lemma sieve_chunk13 : ∀ q ∈ Finset.Icc 6547 7046, q.Prime → q ∈ B844list := by
  intro q hq hp
  simp only [Finset.mem_Icc] at hq
  obtain ⟨hq1, hq2⟩ := hq
  interval_cases q <;> first | decide | (norm_num at hp; try exact hp)

lemma sieve_chunk14 : ∀ q ∈ Finset.Icc 7047 7458, q.Prime → q ∈ B844list := by
  intro q hq hp
  simp only [Finset.mem_Icc] at hq
  obtain ⟨hq1, hq2⟩ := hq
  interval_cases q <;> first | decide | (norm_num at hp; try exact hp)

-- assembly: the full range [547, 7458]
lemma sieve_all : ∀ q ∈ Finset.Icc 547 7458, q.Prime → q ∈ B844list := by
  intro q hq hp
  simp only [Finset.mem_Icc] at hq
  obtain ⟨hq1, hq2⟩ := hq
  by_cases h1 : q ≤ 1046
  · exact sieve_chunk1 q (Finset.mem_Icc.mpr ⟨by omega, h1⟩) hp
  · by_cases h2 : q ≤ 1546
    · exact sieve_chunk2 q (Finset.mem_Icc.mpr ⟨by omega, h2⟩) hp
    · by_cases h3 : q ≤ 2046
      · exact sieve_chunk3 q (Finset.mem_Icc.mpr ⟨by omega, h3⟩) hp
      · by_cases h4 : q ≤ 2546
        · exact sieve_chunk4 q (Finset.mem_Icc.mpr ⟨by omega, h4⟩) hp
        · by_cases h5 : q ≤ 3046
          · exact sieve_chunk5 q (Finset.mem_Icc.mpr ⟨by omega, h5⟩) hp
          · by_cases h6 : q ≤ 3546
            · exact sieve_chunk6 q (Finset.mem_Icc.mpr ⟨by omega, h6⟩) hp
            · by_cases h7 : q ≤ 4046
              · exact sieve_chunk7 q (Finset.mem_Icc.mpr ⟨by omega, h7⟩) hp
              · by_cases h8 : q ≤ 4546
                · exact sieve_chunk8 q (Finset.mem_Icc.mpr ⟨by omega, h8⟩) hp
                · by_cases h9 : q ≤ 5046
                  · exact sieve_chunk9 q (Finset.mem_Icc.mpr ⟨by omega, h9⟩) hp
                  · by_cases h10 : q ≤ 5546
                    · exact sieve_chunk10 q (Finset.mem_Icc.mpr ⟨by omega, h10⟩) hp
                    · by_cases h11 : q ≤ 6046
                      · exact sieve_chunk11 q (Finset.mem_Icc.mpr ⟨by omega, h11⟩) hp
                      · by_cases h12 : q ≤ 6546
                        · exact sieve_chunk12 q (Finset.mem_Icc.mpr ⟨by omega, h12⟩) hp
                        · by_cases h13 : q ≤ 7046
                          · exact sieve_chunk13 q (Finset.mem_Icc.mpr ⟨by omega, h13⟩) hp
                          · exact sieve_chunk14 q (Finset.mem_Icc.mpr ⟨by omega, hq2⟩) hp

-- Finset form + the swap lemma's key fact
lemma sieve_all_fin : ∀ q ∈ Finset.Icc 547 7458, q.Prime → q ∈ B844fin := by
  intro q hq hp
  exact List.mem_toFinset.mpr (sieve_all q hq hp)

lemma covers844 : ∀ q < 7459, 547 ≤ q → q ∉ B844fin → ¬ q.Prime := by
  intro q hq1 hq2 hnb hprime
  exact hnb (List.mem_toFinset.mpr (sieve_all q (Finset.mem_Icc.mpr ⟨hq2, by omega⟩) hprime))

-- cheap list facts for the swap lemma (NO primality evaluation)
example : B844list.length = 844 := by decide

example : B844list.Nodup := by decide

example : B844fin.card = 844 := by decide

example : ∀ q ∈ B844fin, 547 ≤ q ∧ q ≤ 7457 := by decide

-- ============ P844 literals + the list-form cross certificate (t285, RC=0 143s) ============

def P844N : ℕ :=
  2773381370849734120981853002755690196206411411376783345637553457976622139070302747833579285117472769228783731905270533724642939085415486739138160115655728469338550668862762964240263473280501176855469357844478913809764944963708083625074799220607020759851772946477562025120771893526322020254964633101561289177154033724707893365658809963554315132221063036884440279854965129234805990180185077710311134675288409439191723948252913543414425429392337937595232938375857321144723180052136130187586840793084277626196003414155941818529884872738742850962455949377892455832931255232630201282661194826760943977300000492880884494052309335164240681188821083474323380886394411703202850339530190694727551679941611666775652856450938322557989328029686098339209731729484345214392833943078123322466807054289093812562656682711997629837068965989442676823876682447649490428327788212648004828249044002887450583577742817139413822535202520710883454027441346438077878166148587453162771961365504868866540109501461588436370976552445608286510628267450259893058137674217236083354826292127274085195642590644397367528759135793292868623814364893815388649987658139423463279668298058899802131690497328333757793817990223754979829118129079522974317946791696464638099729633065449351844902798180835907711932388112454472000941291889379343794793215337389287126451518094799308668431851273788668551828871738693788718229620851663486969529828178886514091594291783278111393018713440290896583262972614042835048042899656844734814035247268975302639825275843781350585204415261215101895291907879287805703821425621551513383175739244513246807060143829976525768552857860387423620464278242487078066339430127859636932982675203877747513842594442668034880937529592906083440784774122229936836949975953509914567533240655431402576337060252775456473472429166343577142513597652097836457323423456364078579292317781917108019414950848142982149907470491274056033155354055626557706554012852419558938219369860514371162871020224014229171986862377839139346365241554246688976437170546446108855916956513793714489825477249311251138517158969289492792857495021555127001087255011854746868911471737000990043938080746032264480437474895421059564630074997585961789087801688476768647196023928589721494727155674718446152461833722687058375613029087894473346646016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def P844D : ℕ :=
  3911644225031904026821998876021434424122977407325493736186988261240220847446483675075475111165686202061271614428983966715000873227101610040068948680814310659532886945498613798486194340933814562156026500994575412056495088453780134230075113125232695331699502973976846882597216738692581250248217036167046418795914422605012867828702658806297674284573680382689497827291413767286471409715927885996137226261421166797755982217453260036171411150627160872783369559347267176661942279505757490603227356233801129427357795651967156603124724824270403128785072557248235295999601316149156041987137181642706188364042614193252587604330738994948804628596941376213893948601054530183964181551632281898518709394891516986668243247043003558118733071318916802718517014896783674263410793557013143710935512809527029782569776122243306850734011889601268514433577020836736151213399573335904583592750491716306630816542567765260024883112412164911886388728575705101005744965333382957167039886340064658238370872008526761702341837212685659883096999411025169835681114907444998120421348933288437985757290589452861227047225502989477328222659935234379062438863783974868560276648134499882782226595333852045514248618770294663059787650481549974378680975922977074908114860948540370669077798314204201156385690190499212769570398247195438400817122248036646739791888299110620874548595917336908838964875143301451566458838170914695778802304441625769682357077098805839119152771735175022470470750861628157674467468182684957420988847880157956101673044400280433336421246209930958278491219875327680637262936810446783504477230341348222604094213399842451628223582463270393483024924132079316861420276317244274110093272634867626267558107414768519318029966373212066430927647850109692429761796514959760366026807028582028571877156499433561026602905693791088117460770556529455833488824554626182191954764569734307236112661762683911449545949743445365556288045004730496055044490026391183952113214088225849114683792586633502723720037522421405696203585079743943515024712749901662061392040167709244099287658406429846880384298377830207396891968956017552793532752503379263678863759051972562660970025301943242936725149929018547367865728032889945018470127510432654297942393309128360110322049872208128610758168626310286737418068397827131823881057282610809711026526871522747071795498001719198344632298240173738714566546305001432899769811125730251179651903219051107596085059100632363980104734107627201733926393981277427920706654278798028529698286857463075277791090232251872428874098455576030432576747957146892631977999

lemma p844_cross : P844N * B844list.prod = P844D * (B844list.map (· - 1)).prod := by
  set_option maxRecDepth 8000 in
  decide +kernel

lemma prod_one_sub_inv (S : Finset ℕ) (h7 : ∀ q ∈ S, 7 ≤ q) :
    ∏ q ∈ S, (1 - (q : ℚ)⁻¹) = ((∏ q ∈ S, (q - 1) : ℕ) : ℚ) / ((∏ q ∈ S, q : ℕ) : ℚ) := by
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun q hq => ?_
  have h7 := h7 q hq
  have : (q : ℚ) ≠ 0 := by positivity
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  field_simp

def R97 : ℕ := SP97list.prod

def M97 : ℕ := (SP97list.map (· - 1)).prod

lemma prod_SP97fin_id : ∏ q ∈ SP97fin, q = R97 := by
  rw [SP97fin, List.prod_toFinset _ nodupSP97, List.map_id']
  rfl

lemma prod_SP97fin_pred : ∏ q ∈ SP97fin, (q - 1) = M97 := by
  rw [SP97fin, List.prod_toFinset _ nodupSP97]
  rfl

lemma R97_pos : 0 < R97 := by
  have h : 0 < ∏ q ∈ SP97fin, q :=
    Finset.prod_pos fun q hq => by have := boundsSP97 q hq; omega
  rwa [prod_SP97fin_id] at h

def nmin98 : ℕ := R97 * 547

-- ============ the banked large-cap certificate (verbatim) ============

theorem omega98_large_cap_cert_B14 :
    P844N * 3 * nmin98 * M97 * B14N > (nmin98 + 1) * P844D * R97 * B14D := by
      set_option maxRecDepth 8000 in
      decide +kernel

lemma min_at_844_smallest (B : Finset ℕ)
    (hBbounds : ∀ q ∈ B, 547 ≤ q ∧ q ≤ 7457)
    (hBcard : B.card = 844)
    (hcov : ∀ q < 7459, 547 ≤ q → q ∉ B → ¬ q.Prime)
    (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ 547 ≤ q) (hc : T.card ≤ 844) :
    ∏ q ∈ B, (1 - (q : ℚ)⁻¹) ≤ ∏ q ∈ T, (1 - (q : ℚ)⁻¹) := by
  have g0 : ∀ q : ℕ, 547 ≤ q → (0 : ℚ) ≤ 1 - (q : ℚ)⁻¹ := fun q hq => by
    have : (q : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
    linarith
  have hB : ∏ q ∈ B \ T, (1 - (q : ℚ)⁻¹) ≤ (1 - (7459 : ℚ)⁻¹) ^ (B \ T).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun q hq => g0 q ((hBbounds q ((Finset.mem_sdiff.mp hq)).1)).1) fun q hq => ?_
    have h := hBbounds q ((Finset.mem_sdiff.mp hq).1)
    have : (7459 : ℚ)⁻¹ ≤ (q : ℚ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast (by omega : q ≤ 7459))
    linarith
  have hTB : (1 - (7459 : ℚ)⁻¹) ^ (T \ B).card ≤ ∏ q ∈ T \ B, (1 - (q : ℚ)⁻¹) := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => by norm_num) fun q hq => ?_
    obtain ⟨hqT, hqB⟩ := Finset.mem_sdiff.mp hq
    have h7459 : 7459 ≤ q := by
      by_contra hlt
      exact hcov q (by omega) (hT q hqT).2 hqB (hT q hqT).1
    have : (q : ℚ)⁻¹ ≤ (7459 : ℚ)⁻¹ :=
      inv_anti₀ (by norm_num) (by exact_mod_cast h7459)
    linarith
  have hcard : (T \ B).card ≤ (B \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T B
    have h2 := Finset.card_sdiff_add_card_inter B T
    rw [Finset.inter_comm] at h2
    rw [hBcard] at h2
    omega
  have hpow : (1 - (7459 : ℚ)⁻¹) ^ (B \ T).card ≤ (1 - (7459 : ℚ)⁻¹) ^ (T \ B).card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
  have hI : (0 : ℚ) ≤ ∏ q ∈ B ∩ T, (1 - (q : ℚ)⁻¹) :=
    Finset.prod_nonneg fun q hq => g0 q ((hBbounds q ((Finset.mem_inter.mp hq)).1)).1
  rw [← Finset.prod_inter_mul_prod_sdiff B T, ← Finset.prod_inter_mul_prod_sdiff T B,
    Finset.inter_comm T B]
  exact mul_le_mul_of_nonneg_left (hB.trans (hpow.trans hTB)) hI

-- ============ new t289: B844 finset facts + P844 bridge + prime gap + swap instantiation ============

lemma nodupB844 : B844list.Nodup := by decide

lemma boundsB844 : ∀ q ∈ B844fin, 547 ≤ q ∧ q ≤ 7457 := by decide

lemma cardB844 : B844fin.card = 844 := by decide

lemma prod_B844_id : ∏ q ∈ B844fin, q = B844list.prod := by
  rw [B844fin, List.prod_toFinset _ nodupB844, List.map_id']

lemma prod_B844_pred : ∏ q ∈ B844fin, (q - 1) = (B844list.map (· - 1)).prod := by
  rw [B844fin, List.prod_toFinset _ nodupB844]

/-- finset-form cross equation (bridge from the list-form cert p844_cross) -/
lemma p844_cross_finset : (∏ q ∈ B844fin, (q - 1)) * P844D = P844N * ∏ q ∈ B844fin, q := by
  rw [prod_B844_pred, prod_B844_id]
  exact (mul_comm _ _).trans p844_cross.symm

/-- the P844 product identity: ∏ (1 - 1/q) over B844fin = P844N/P844D -/
lemma P844_prod_eq : ∏ q ∈ B844fin, (1 - (q : ℚ)⁻¹) = (P844N : ℚ) / P844D := by
  rw [prod_one_sub_inv B844fin (fun q hq => by have := boundsB844 q hq; omega)]
  rw [div_eq_div_iff]
  · exact_mod_cast p844_cross_finset
  · exact_mod_cast (Finset.prod_ne_zero_iff.mpr (fun q hq => by have := boundsB844 q hq; omega))
  · exact Nat.cast_ne_zero.mpr (by decide +kernel : P844D ≠ 0)

/-- prime > 541 is >= 547 (the 542..546 gap) -/
lemma prime_gt_541_ge_547 (q : ℕ) (hq : 541 < q) (hp : q.Prime) : 547 ≤ q := by
  by_contra hlt
  have hq2 : 542 ≤ q := by omega
  have hq6 : q ≤ 546 := by omega
  have hcases : q = 542 ∨ q = 543 ∨ q = 544 ∨ q = 545 ∨ q = 546 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)

/-- P(L) >= P844N/P844D for any finset T of primes >= 547 with card <= 844
    (swap lemma instantiated at B844fin; hcov = covers844 from the sieve file) -/
lemma P844_le (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ 547 ≤ q) (hc : T.card ≤ 844)
    (hcov : ∀ q < 7459, 547 ≤ q → q ∉ B844fin → ¬ q.Prime) :
    (P844N : ℚ) / P844D ≤ ∏ q ∈ T, (1 - (q : ℚ)⁻¹) := by
  have hswap := min_at_844_smallest B844fin boundsB844 cardB844 hcov T hT hc
  rwa [P844_prod_eq] at hswap

-- ============ the H1 step (density kill) - blueprint items 1-8 of the R2 header ============

/-- H1 of the R2 reduction (step P9.R2.H1): the bounded branch |L| <= 844 dies by the
density argument. Local copy of the reduction's H1 statement (the R2 module is not
merged yet; on merge the step file is this + the import + OMA.solution := h1_kill). -/
def H1 : Prop := ∀ n : ℕ, n ≠ 0 → Squarefree n → n % 96 = 95 → ¬ 3 ∣ n → ¬ 5 ∣ n →
  98 ≤ n.primeFactors.card →
  (n.primeFactors.filter (fun q => 541 < q)).card ≤ 844 →
  n + 1 ≠ 3 * n.totient

theorem h1_kill : H1 := by
  intro n hn0 hsq h95 h3 h5 hge98 hLcard heq
  have hf7 : ∀ q ∈ n.primeFactors, 7 ≤ q := fun q hq => factor_ge_7 n h95 h3 h5 q hq
  set A := n.primeFactors.filter (fun q => q ≤ 541) with hAdef
  set L := n.primeFactors.filter (fun q => 541 < q) with hLdef
  set O' := SP97fin \ A with hOdef
  have hLcardL : L.card ≤ 844 := by
    rw [hLdef]
    exact hLcard
  -- A = S ∩ SP97fin (the small factors are exactly the SP97fin ones)
  have hAsub : A ⊆ SP97fin := by
    intro q hq
    have hqS : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
    have hq541 : q ≤ 541 := (Finset.mem_filter.mp hq).2
    have hq7 : 7 ≤ q := hf7 q hqS
    by_contra hnb
    exact (coversSP97 q (by omega) hq7 hnb) (Nat.prime_of_mem_primeFactors hqS)
  have hAeq : A = n.primeFactors ∩ SP97fin := by
    ext q
    constructor
    · intro hq
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hq).1, hAsub hq⟩
    · intro hq
      have hqS : q ∈ n.primeFactors := (Finset.mem_inter.mp hq).1
      have hqB : q ∈ SP97fin := (Finset.mem_inter.mp hq).2
      exact Finset.mem_filter.mpr ⟨hqS, (boundsSP97 q hqB).2⟩
  -- the 14 clauses hold for O' (cover derivation from pairwise rigidity)
  have hcl : ∀ q ∈ C14fin, q ∈ O' ∨ WqFin q ⊆ O' := by
    intro q hq
    have h := clause_deriv n hn0 hsq heq q hq
    rw [← hAeq] at h
    exact h
  have hO2 : ∀ q ∈ O', 2 ≤ q := by
    intro q hq
    have hq' : q ∈ SP97fin \ A := hq
    exact SP97fin_ge2 q (Finset.mem_sdiff.mp hq').1
  have hboost : (B14N : ℚ) / B14D ≤ boost O' := boost_ge_B14_master O' hO2 hcl
  -- P(S) = phi(n)/n = (n+1)/(3n)
  have hPSval : ∏ q ∈ n.primeFactors, (1 - (q : ℚ)⁻¹) = ((n + 1 : ℕ) : ℚ) / (3 * (n : ℚ)) := by
    rw [prod_one_sub_inv n.primeFactors hf7]
    have hphi : ((∏ q ∈ n.primeFactors, (q - 1) : ℕ) : ℚ) = (n.totient : ℚ) := by
      exact_mod_cast (phi_eq_prod_pred n hn0 hsq).symm
    have hprod : ((∏ q ∈ n.primeFactors, q : ℕ) : ℚ) = (n : ℚ) := by
      exact_mod_cast Nat.prod_primeFactors_of_squarefree hsq
    rw [hphi, hprod]
    have hphi3 : (n.totient : ℚ) = ((n + 1 : ℕ) : ℚ) / 3 := by
      have hc : ((n + 1 : ℕ) : ℚ) = 3 * (n.totient : ℚ) := by exact_mod_cast heq
      linarith
    rw [hphi3]
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    field_simp
  -- S = A ∪ L (disjoint)
  have hAL : A ∪ L = n.primeFactors := by
    ext x
    simp only [hAdef, hLdef, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
    · intro hS
      by_cases hx : x ≤ 541
      · exact Or.inl ⟨hS, hx⟩
      · exact Or.inr ⟨hS, by omega⟩
  have hdisjAL : Disjoint A L := by
    rw [Finset.disjoint_left]
    intro x hxA hxL
    have h1 : x ≤ 541 := (Finset.mem_filter.mp hxA).2
    have h2 : 541 < x := (Finset.mem_filter.mp hxL).2
    omega
  have hPSsplit : ∏ q ∈ n.primeFactors, (1 - (q : ℚ)⁻¹) =
      (∏ q ∈ A, (1 - (q : ℚ)⁻¹)) * (∏ q ∈ L, (1 - (q : ℚ)⁻¹)) := by
    rw [← hAL, Finset.prod_union hdisjAL]
  -- A ∪ (SP97fin \ A) = SP97fin, disjoint (hoisted: card count + hprodB)
  have hAO2 : A ∪ (SP97fin \ A) = SP97fin := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hA | ⟨hB, _⟩)
      · exact hAsub hA
      · exact hB
    · intro hB
      by_cases hA : x ∈ A
      · exact Or.inl hA
      · exact Or.inr ⟨hB, hA⟩
  have hdAO2 : Disjoint A (SP97fin \ A) := by
    rw [Finset.disjoint_left]
    intro x hxA hx
    exact (Finset.mem_sdiff.mp hx).2 hxA
  -- card count: |SP97fin \ A| + 1 <= |L|  (omega >= 98)
  have hc1 : A.card + L.card = n.primeFactors.card := by
    rw [← hAL]
    exact (Finset.card_union_of_disjoint hdisjAL).symm
  have hc2 : A.card + (SP97fin \ A).card = 97 := by
    calc A.card + (SP97fin \ A).card = (A ∪ (SP97fin \ A)).card :=
          (Finset.card_union_of_disjoint hdAO2).symm
      _ = SP97fin.card := by rw [hAO2]
      _ = 97 := cardSP97
  have hcardL' : (SP97fin \ A).card + 1 ≤ L.card := by omega
  -- L's elements are >= 547; SP97fin \ A's are <= 541
  have hL547 : ∀ q ∈ L, 547 ≤ q := by
    intro q hq
    have hqS : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
    have hq541 : 541 < q := (Finset.mem_filter.mp hq).2
    exact prime_gt_541_ge_547 q hq541 (Nat.prime_of_mem_primeFactors hqS)
  have hB541 : ∀ q ∈ SP97fin \ A, q ≤ 541 := by
    intro q hq
    exact (boundsSP97 q (Finset.mem_sdiff.mp hq).1).2
  -- n >= nmin98 = R97 * 547 (the 98-smallest-prime product bound)
  have hnmin : nmin98 ≤ n := by
    have hprodS : (∏ q ∈ n.primeFactors, q) = (∏ q ∈ A, q) * (∏ q ∈ L, q) := by
      rw [← hAL, Finset.prod_union hdisjAL]
    have hprodB : R97 = (∏ q ∈ A, q) * (∏ q ∈ SP97fin \ A, q) := by
      rw [← prod_SP97fin_id]
      conv_lhs => rw [← hAO2, Finset.prod_union hdAO2]
    have h1L : (∏ q ∈ L, q) ≥ 547 ^ L.card := by
      calc (∏ q ∈ L, q) ≥ ∏ q ∈ L, 547 :=
            Finset.prod_le_prod (fun q hq => by norm_num) (fun q hq => hL547 q hq)
        _ = 547 ^ L.card := by rw [Finset.prod_const]
    have h2L : (∏ q ∈ SP97fin \ A, q) ≤ 547 ^ (SP97fin \ A).card := by
      calc (∏ q ∈ SP97fin \ A, q) ≤ ∏ q ∈ SP97fin \ A, 541 :=
            Finset.prod_le_prod (fun q hq => Nat.zero_le q) (fun q hq => hB541 q hq)
        _ = 541 ^ (SP97fin \ A).card := by rw [Finset.prod_const]
        _ ≤ 547 ^ (SP97fin \ A).card :=
            pow_le_pow_left' (by norm_num) (SP97fin \ A).card
    have h3L : 547 ^ ((SP97fin \ A).card + 1) ≤ 547 ^ L.card :=
      pow_le_pow_right' (by norm_num) hcardL'
    calc nmin98 = R97 * 547 := rfl
      _ = ((∏ q ∈ A, q) * (∏ q ∈ SP97fin \ A, q)) * 547 := by rw [hprodB]
      _ ≤ ((∏ q ∈ A, q) * (547 ^ (SP97fin \ A).card)) * 547 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h2L) (Nat.le_refl 547)
      _ = (∏ q ∈ A, q) * (547 ^ (SP97fin \ A).card * 547) := by ring
      _ = (∏ q ∈ A, q) * 547 ^ ((SP97fin \ A).card + 1) := by rw [← pow_succ]
      _ ≤ (∏ q ∈ A, q) * 547 ^ L.card := Nat.mul_le_mul_left _ h3L
      _ ≤ (∏ q ∈ A, q) * (∏ q ∈ L, q) := Nat.mul_le_mul_left _ h1L
      _ = n := by rw [← hprodS, Nat.prod_primeFactors_of_squarefree hsq]
  -- P(A) = (M97/R97) * boost(O') >= (M97/R97) * B14
  have hm97 : ∏ q ∈ SP97fin, (1 - (q : ℚ)⁻¹) = (M97 : ℚ) / (R97 : ℚ) := by
    rw [prod_one_sub_inv SP97fin (fun q h => (boundsSP97 q h).1), prod_SP97fin_pred, prod_SP97fin_id]
  have hPO : ∏ q ∈ O', (1 - (q : ℚ)⁻¹) = (boost O')⁻¹ := by
    have hterm : ∀ q ∈ O', (1 - (q : ℚ)⁻¹) = ((q : ℚ) / ((q : ℚ) - 1))⁻¹ := by
      intro q hq
      have hq7 : 7 ≤ q := (boundsSP97 q (Finset.mem_sdiff.mp hq).1).1
      have hq0 : (q : ℚ) ≠ 0 := by positivity
      have hq1 : (q : ℚ) - 1 ≠ 0 := by
        have : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq7
        linarith
      field_simp
    rw [Finset.prod_congr rfl hterm, Finset.prod_inv_distrib]
    rfl
  have hneboost : boost O' ≠ 0 := by
    have h1 : 1 ≤ boost O' := one_le_boost O' hO2
    linarith
  have hnePO : (∏ q ∈ O', (1 - (q : ℚ)⁻¹)) ≠ 0 := by
    rw [hPO]
    exact inv_ne_zero hneboost
  have hdisjAO : Disjoint A O' := by
    rw [hOdef]
    exact hdAO2
  have hAO : A ∪ O' = SP97fin := by
    rw [hOdef]
    exact hAO2
  have hAOU : (∏ q ∈ A, (1 - (q : ℚ)⁻¹)) * (∏ q ∈ O', (1 - (q : ℚ)⁻¹)) = (M97 : ℚ) / (R97 : ℚ) := by
    rw [← Finset.prod_union hdisjAO, hAO, hm97]
  have hPA : ∏ q ∈ A, (1 - (q : ℚ)⁻¹) = (M97 : ℚ) / (R97 : ℚ) * boost O' := by
    calc ∏ q ∈ A, (1 - (q : ℚ)⁻¹)
        = (∏ q ∈ A, (1 - (q : ℚ)⁻¹)) * (∏ q ∈ O', (1 - (q : ℚ)⁻¹)) *
            (∏ q ∈ O', (1 - (q : ℚ)⁻¹))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hnePO, mul_one]
      _ = ((M97 : ℚ) / (R97 : ℚ)) * boost O' := by
          rw [hAOU, hPO, inv_inv]
  have hPAge : (M97 : ℚ) / (R97 : ℚ) * ((B14N : ℚ) / B14D) ≤ ∏ q ∈ A, (1 - (q : ℚ)⁻¹) := by
    rw [hPA]
    have hm : 0 ≤ (M97 : ℚ) / (R97 : ℚ) := div_nonneg (Nat.cast_nonneg M97) (Nat.cast_nonneg R97)
    exact mul_le_mul_of_nonneg_left hboost hm
  -- P(L) >= P844N/P844D (swap lemma instantiated at B844fin + the sieve cover)
  have hPL : (P844N : ℚ) / P844D ≤ ∏ q ∈ L, (1 - (q : ℚ)⁻¹) := by
    have hT : ∀ q ∈ L, q.Prime ∧ 547 ≤ q := by
      intro q hq
      have hqS : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
      have hq541 : 541 < q := (Finset.mem_filter.mp hq).2
      exact ⟨Nat.prime_of_mem_primeFactors hqS,
        prime_gt_541_ge_547 q hq541 (Nat.prime_of_mem_primeFactors hqS)⟩
    exact P844_le L hT hLcardL covers844
  -- the certificate: (nmin98+1)/(3*nmin98) < (M97/R97) * B14 * P844
  have hcert : ((nmin98 + 1 : ℕ) : ℚ) / (3 * (nmin98 : ℕ)) <
      ((M97 : ℚ) / (R97 : ℚ)) * ((B14N : ℚ) / B14D) * ((P844N : ℚ) / P844D) := by
    have heq1 : ((M97 : ℚ) / (R97 : ℚ)) * ((B14N : ℚ) / B14D) * ((P844N : ℚ) / P844D) =
        ((M97 * B14N * P844N : ℕ) : ℚ) / ((R97 * B14D * P844D : ℕ) : ℚ) := by
      have hR97n : (R97 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel : R97 ≠ 0)
      have hB14n : (B14D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel : B14D ≠ 0)
      have hP844n : (P844D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel : P844D ≠ 0)
      push_cast
      field_simp
    have h3n : (0 : ℚ) < 3 * (nmin98 : ℕ) :=
      mul_pos (by norm_num) (Nat.cast_pos.mpr (by decide +kernel : 0 < nmin98))
    have hRB : (0 : ℚ) < (R97 * B14D * P844D : ℕ) :=
      Nat.cast_pos.mpr (by decide +kernel : 0 < R97 * B14D * P844D)
    rw [heq1, div_lt_div_iff₀ h3n hRB]
    exact_mod_cast (by nlinarith [omega98_large_cap_cert_B14])
  -- step 1: (nmin98+1)/(3*nmin98) < (n+1)/(3n)
  have hposA : 0 ≤ ∏ q ∈ A, (1 - (q : ℚ)⁻¹) := by
    apply Finset.prod_nonneg
    intro q hq
    have hq7 : 7 ≤ q := hf7 q ((Finset.mem_filter.mp hq).1)
    have : (0 : ℚ) ≤ 1 - (q : ℚ)⁻¹ := by
      have : (q : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
      linarith
    exact this
  have hchain : ((M97 : ℚ) / (R97 : ℚ)) * ((B14N : ℚ) / B14D) * ((P844N : ℚ) / P844D)
      ≤ (∏ q ∈ A, (1 - (q : ℚ)⁻¹)) * (∏ q ∈ L, (1 - (q : ℚ)⁻¹)) :=
    mul_le_mul hPAge hPL (div_nonneg (Nat.cast_nonneg P844N) (Nat.cast_nonneg P844D)) hposA
  have hstep1 : ((nmin98 + 1 : ℕ) : ℚ) / (3 * (nmin98 : ℕ)) < ((n + 1 : ℕ) : ℚ) / (3 * (n : ℕ)) := by
    linarith [hPSsplit, hPSval, hchain, hcert]
  -- step 2: (n+1)/(3n) <= (nmin98+1)/(3*nmin98)  (n >= nmin98)
  have hstep2 : ((n + 1 : ℕ) : ℚ) / (3 * (n : ℕ)) ≤ ((nmin98 + 1 : ℕ) : ℚ) / (3 * (nmin98 : ℕ)) := by
    have hnmin' : (nmin98 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hnmin
    have hn0' : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    have hnmin0 : (0 : ℚ) < (nmin98 : ℚ) := by exact_mod_cast (by decide +kernel : 0 < nmin98)
    have hb : (0 : ℚ) < 3 * (n : ℕ) := mul_pos (by norm_num) hn0'
    have hd : (0 : ℚ) < 3 * (nmin98 : ℕ) := mul_pos (by norm_num) hnmin0
    rw [div_le_div_iff₀ hb hd]
    push_cast
    nlinarith
  linarith [hstep1, hstep2]


-- ============ t321 wrapper: the step file's OMA.solution ============
theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := h1_kill


-- t321 verification copy (LOCAL EVIDENCE ONLY - not the submission; # commands may not stay in submitted files)
#print axioms OMA.solution
