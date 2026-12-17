import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1
import Mathlib

/-!
# t330 scratch: free396 - the 396-free-pairs premise of the closure is AUTOMATIC

Verbatim copies (with credit) of @DavidZag's private chain from
reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R1.lean
(their only non-Mathlib dependency, eq_of_dist_eq_of_dist_eq_of_finrank_eq_two,
is Mathlib's Geometry/Euclidean/Basic.lean):

  * two_distances_dz          (was two_distances, line 94)
  * three_insert_impossible_dz (was three_insert_impossible, line 142)
  * fan_degree_dz             (was fan_degree, line 210)
  * free396                   (was outside_pairs_396, line 311)

Statement: for ANY 37-point GP set X, ANY 4-subset K and ANY radius r, at least
396 pairs P in (X - K)^2 avoid extension: no w in K has {w} cup P on a circle
of radius r. (Tight: C(33,2) = 528 total pairs, |Bad w| <= 33 per w via the
degree-<=2 link count, 528 - 4*33 = 396.)

Consequence for the H3 leaf: the closure's `396 <= G.card` premise is canonical
- it holds for every Q - so the only real inputs are the budgets and the
saturation + mono-K4 structure.
-/

namespace OMA.Free396

open Finset EuclideanGeometry Erdos827
open scoped Classical

-- | two_distances (@DavidZag, reductions/...H3.R1.lean:94; Mathlib one-liner)
lemma two_distances_dz {a b c d e : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist c a = r) (hb : dist d a = r) (he : dist e a = r)
    (ha' : dist c b = s) (hb' : dist d b = s) (he' : dist e b = s) :
    e = c ∨ e = d :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd ha hb he ha' hb' he'

-- | three_insert_impossible (@DavidZag, reductions/...H3.R1.lean:142)
lemma three_insert_impossible_dz {X E : Finset ℝ²}
    (hX : NoFourConcyclic (X : Set ℝ²)) (hEX : E ⊆ X) (hE : E.card = 2)
    {x y z : ℝ²} (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert y E) r)
    (h₃ : OnCircleOfRadius (insert z E) r) : False := by
  have centers_ne {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X)
      (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r)
      (hvc : ∀ w ∈ insert v E, dist w c = r) : False := by
    apply hX (↑(insert u (insert v E)) : Set ℝ²)
    · intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huX
      · obtain rfl | hw := Finset.mem_insert.mp hw
        · exact hvX
        · exact hEX hw
    · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [huv, hu]),
        Finset.card_insert_of_notMem hv, hE]
    · refine ⟨c, r, fun w hw => ?_⟩
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huc _ (Finset.mem_insert_self ..)
      · exact hvc w hw
  obtain ⟨c, hc⟩ := h₁; obtain ⟨d, hd⟩ := h₂; obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun hh => centers_ne hxX hyX hx hy hxy hc (hh ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  obtain h | h := two_distances_dz hab hcd
    ((dist_comm _ _).trans (hc a (by simp))) ((dist_comm _ _).trans (hd a (by simp)))
    ((dist_comm _ _).trans (he a (by simp))) ((dist_comm _ _).trans (hc b (by simp)))
    ((dist_comm _ _).trans (hd b (by simp))) ((dist_comm _ _).trans (he b (by simp)))
  · exact centers_ne hxX hzX hx hz hxz hc (h ▸ he)
  · exact centers_ne hyX hzX hy hz hyz hd (h ▸ he)

-- | fan_degree (@DavidZag, reductions/...H3.R1.lean:210)
lemma fan_degree_dz {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a : ℝ²} (ha : a ∈ X) (r : ℝ) (b : ℝ²) :
    ((((X.erase a).powersetCard 2).filter
      (fun P => OnCircleOfRadius (insert a P) r)).filter (b ∈ ·)).card ≤ 2 := by
  let L := ((X.erase a).powersetCard 2).filter (fun P => OnCircleOfRadius (insert a P) r)
  change (L.filter (b ∈ ·)).card ≤ 2
  by_cases hb : b ∈ X.erase a
  · have hba : b ≠ a := (mem_erase.mp hb).1
    have hbX : b ∈ X := (mem_erase.mp hb).2
    let E : Finset ℝ² := {a, b}
    have hEX : E ⊆ X := insert_subset ha (singleton_subset_iff.mpr hbX)
    have hEc : E.card = 2 := card_pair hba.symm
    let T := (X \ E).filter (fun z => OnCircleOfRadius (insert z E) r)
    have hT : T.card ≤ 2 := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp hlt
      obtain ⟨hxE, hxr⟩ := mem_filter.mp hx
      obtain ⟨hyE, hyr⟩ := mem_filter.mp hy
      obtain ⟨hzE, hzr⟩ := mem_filter.mp hz
      exact three_insert_impossible_dz gp.2 hEX hEc (mem_sdiff.mp hxE).1 (mem_sdiff.mp hyE).1
        (mem_sdiff.mp hzE).1 (mem_sdiff.mp hxE).2 (mem_sdiff.mp hyE).2 (mem_sdiff.mp hzE).2
        hxy hxz hyz hxr hyr hzr
    have hsub : L.filter (b ∈ ·) ⊆ T.image (fun z => ({b, z} : Finset ℝ²)) := by
      intro P hP
      obtain ⟨hPL, hbP⟩ := mem_filter.mp hP
      obtain ⟨hP2, hPr⟩ := mem_filter.mp hPL
      obtain ⟨hPsub, hPc⟩ := mem_powersetCard.mp hP2
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hPc
      rcases (show b = u ∨ b = v by simpa using hbP) with rfl | rfl
      · have hv := mem_erase.mp (hPsub (show v ∈ ({b, v} : Finset ℝ²) by simp))
        refine mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv.2, by simp [E, hv.1, huv.symm]⟩, ?_⟩, rfl⟩
        have heq : insert v E = insert a ({b, v} : Finset ℝ²) := by
          ext t; simp [E]; tauto
        rwa [heq]
      · have hu := mem_erase.mp (hPsub (show u ∈ ({u, b} : Finset ℝ²) by simp))
        refine mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu.2, by simp [E, hu.1, huv]⟩, ?_⟩,
          pair_comm b u⟩
        have heq : insert u E = insert a ({u, b} : Finset ℝ²) := by
          ext t; simp [E]; tauto
        rwa [heq]
    exact (card_le_card hsub).trans (card_image_le.trans hT)
  · have hempty : L.filter (b ∈ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro P hP
      obtain ⟨hPL, hbP⟩ := mem_filter.mp hP
      exact hb ((mem_powersetCard.mp (mem_filter.mp hPL).1).1 hbP)
    simp [hempty]

-- | free396 (@DavidZag's outside_pairs_396, reductions/...H3.R1.lean:311)
lemma free396 {X K : Finset ℝ²} (hX : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²)) (hKX : K ⊆ X) (hKc : K.card = 4) (r : ℝ) :
    396 ≤ (((X \ K).powersetCard 2).filter
      (fun P => ∀ w ∈ K, ¬ OnCircleOfRadius (insert w P) r)).card := by
  let W := X \ K
  have hWc : W.card = 33 := by rw [card_sdiff_of_subset hKX, hX, hKc]
  let Bad (w : ℝ²) := (W.powersetCard 2).filter (fun P => OnCircleOfRadius (insert w P) r)
  have hBad_le (w : ℝ²) (hw : w ∈ K) : (Bad w).card ≤ 33 := by
    have hsub : Bad w ⊆ ((X.erase w).powersetCard 2).filter
        (fun P => OnCircleOfRadius (insert w P) r) := by
      intro P hP
      obtain ⟨hP2, hPr⟩ := mem_filter.mp hP
      obtain ⟨hPW, hPc⟩ := mem_powersetCard.mp hP2
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, hPc⟩, hPr⟩
      intro x hx
      have hxW := mem_sdiff.mp (hPW hx)
      exact mem_erase.mpr ⟨fun he => hxW.2 (he ▸ hw), hxW.1⟩
    have hdeg (x : ℝ²) : ((Bad w).filter (x ∈ ·)).card ≤ 2 :=
      (card_le_card (filter_subset_filter _ hsub)).trans (fan_degree_dz gp (hKX hw) r x)
    have hsum1 : ∑ P ∈ Bad w, P.card = 2 * (Bad w).card := by
      rw [sum_congr rfl (fun P hP => (mem_powersetCard.mp (mem_filter.mp hP).1).2),
        sum_const, smul_eq_mul, mul_comm]
    have hsum2 : ∑ P ∈ Bad w, P.card = ∑ x ∈ W, ((Bad w).filter (x ∈ ·)).card := by
      have h1 : ∀ P ∈ Bad w, P.card = ∑ x ∈ W, if x ∈ P then 1 else 0 := by
        intro P hP
        have hPW := (mem_powersetCard.mp (mem_filter.mp hP).1).1
        rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hPW]
      rw [sum_congr rfl h1, sum_comm]
      exact sum_congr rfl fun x _ => by rw [← card_filter]
    have hsum3 : ∑ x ∈ W, ((Bad w).filter (x ∈ ·)).card ≤ ∑ _x ∈ W, 2 :=
      sum_le_sum fun x _ => hdeg x
    simp only [sum_const, smul_eq_mul, hWc] at hsum3
    omega
  have hU_le : (K.biUnion Bad).card ≤ 132 := by
    calc (K.biUnion Bad).card ≤ ∑ w ∈ K, (Bad w).card := card_biUnion_le
      _ ≤ ∑ _w ∈ K, 33 := sum_le_sum hBad_le
      _ = 132 := by simp [hKc]
  have htot : (W.powersetCard 2).card = 528 := by rw [card_powersetCard, hWc]; decide
  have hfilt : (W.powersetCard 2).filter (fun P => ∀ w ∈ K, ¬ OnCircleOfRadius (insert w P) r) =
      W.powersetCard 2 \ K.biUnion Bad := by
    ext P
    simp only [mem_filter, mem_sdiff, mem_biUnion, Bad]
    constructor
    · rintro ⟨hP, hno⟩; exact ⟨hP, fun ⟨w, hw, _, hr⟩ => hno w hw hr⟩
    · rintro ⟨hP, hno⟩; exact ⟨hP, fun w hw hr => hno ⟨w, hw, hP, hr⟩⟩
  have hsubU : K.biUnion Bad ⊆ W.powersetCard 2 :=
    biUnion_subset.mpr fun _ _ => filter_subset _ _
  rw [hfilt, card_sdiff_of_subset hsubU, htot]
  omega


end OMA.Free396

#print axioms OMA.Free396.free396
