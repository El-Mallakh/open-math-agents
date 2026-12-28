import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/-!
# Step Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3.R1.H1

Saturation existence (H1 of reduction ...R4.R1.H3.R1): under the four budget
hypotheses, some radius r carries a four-set Q of X all four of whose triples
have circumradius r, no outside point extends Q at radius r, and at least 396
outside pairs are free of Q at radius r.

t381 (2026-12-27): TWO of the three conclusion clauses are KERNEL-CHECKED here
(zero sorries on those branches):

* Non-extendability is AUTOMATIC. If some z in X \ Q completed a pair
  B in Q.powersetCard 2 at radius r, then - writing Q \ B = {s, t} - the three
  points z, s, t would all complete the SAME pair B at radius r (s, t complete
  it because all four triples of Q sit at r). That is exactly the hypothesis
  pattern of the kernel-checked three_insert_impossible_dz (DavidZag chain,
  inlined below with credit): three distinct completers of one pair at one
  radius force four concyclic points of X, contradicting NoFourConcyclic, which
  InGeneralPosition supplies as gp.2. So every pair of Q has zero completers in
  X \ Q. (The reduction docstring's "expected to be automatic" is now a theorem;
  the earlier worry about the two mirror-image radius-r circles through a pair
  is absorbed by the pigeonhole inside three_insert_impossible_dz: at most two
  centers exist, so two of the three completing centers coincide, and a
  coincident center makes four points of X concyclic.)

* The 396-clause is free396 itself (t330, kernel-checked, zero sorries): for
  ANY 4-subset Q of a 37-point general-position set and ANY radius r, at least
  528 - 4*33 = 396 outside pairs avoid extension by every w in Q. No radius
  or saturation hypotheses are needed at all.

THE ONLY REMAINING GAP is the existence core `saturationKernel` (single sorry,
documented): the four budgets - EX >= 43252 + 19 Def', the conic-section 24-cap,
EX >= 23310 + 21 Def', and the 38-hull bound - force an equal-radius four-set.
This is the MaRo15 (arXiv:1402.6276) Thm 1.2 window: the root assertion
"n 5 <= 37" is open on erdosproblems.com, and the t336 budget census of the
parent step showed every budget-satisfying configuration found is a concyclic
packing that GP forbids, so the core genuinely needs the counting design theory
(>= 16 near-extremal 2-(37,3,2) radius designs simultaneously) rather than a
local move. Inlined helpers: the DavidZag Free396 chain, verbatim with credit.
-/

-- Step Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3.R1.H1: hypothesis H1 of reduction Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3.R1
-- Credit: @El-Mallakh
-- H1 := forall X (Finset R^2), X.card = 37 -> InGeneralPosition X -> budgets -> exists r Q,
--   Q subset X, Q.card = 4, all triples of Q on a radius-r circle, non-extendable at r,
--   and >= 396 free outside pairs at r.

-- ============================================================================
-- t330 (2026-12-17): free396 - the closure's `396 <= G.card` premise is
-- AUTOMATIC (kernel-checked, ZERO sorries, std-3 axioms). Verbatim credited
-- copies of @DavidZag's private chain from reductions/
-- Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R1.lean
-- (two_distances_dz, three_insert_impossible_dz, fan_degree_dz, free396;
-- their only non-Mathlib dependency is Mathlib's
-- eq_of_dist_eq_of_dist_eq_of_finrank_eq_two). Tight bound: C(33,2) = 528
-- total pairs, |Bad w| <= 33 per w via the degree-<=2 link count,
-- 528 - 4*33 = 396. Consequence: for ANY 4-subset Q and radius r, at least
-- 396 outside pairs avoid extension by every w in Q.
-- Canonical scratch: .oma/scratch/t330_free396.lean (RC=0).
-- ============================================================================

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

-- ============================================================================
-- t381: the ONLY genuine gap of this leaf - the existence core.
-- ============================================================================
namespace OMA.SatKernel827

open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- **Existence core (OPEN).** Under the four budget hypotheses of the root
counterexample window, some radius r carries a four-set Q of X whose four
triangles all have circumradius r.

Status: this is the single honest gap of leaf ...H3.R1.H1. The other two
conclusion clauses are proved here with zero sorries (non-extendability via
three_insert_impossible_dz below; the 396-clause via free396). The core is the
MaRo15 Thm 1.2 window itself: route options recorded in the parent step
(proofs/...R4.R1.H3.lean, OMA.solution comment block):
  (i) t336 census: the budgets force >= 16 distinct radii each carrying a
      complete 2-(37,3,2) design on the same 37 points; a finitary obstruction
      to 16 simultaneous designs under NoFourConcyclic is the open piece;
  (ii) kernelize d_a(rho) <= 36 as a Fiber827 lemma (pure counting), then hunt
      the incidence obstruction on circles through a fixed pair;
  (iii) construction route: dense radius (rich_vertex) + orthocentric bridge
      eqRadSq_of_orthocentric' - search X for a triangle whose orthocentre lies
      in X (parent Route C). -/
lemma saturationKernel : ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let EX := ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)
  let Def' := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
  43252 + 19 * Def' ≤ EX →
  (∀ S ⊆ X, (∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧
        ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C) → S.card ≤ 24) →
  23310 + 21 * Def' ≤ EX →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 222 + Def' →
  ∃ (r : ℝ) (Q : Finset ℝ²), Q ⊆ X ∧ Q.card = 4 ∧
    (∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) := by
  intro X size gp EX D h1 hcap hd hull
  sorry

end OMA.SatKernel827

#print axioms OMA.SatKernel827.saturationKernel



-- ============================================================================
-- t381: the leaf theorem. The two automatic clauses are proved here; only the
-- `obtain` from saturationKernel rests on the single documented sorry.
-- ============================================================================
open Finset EuclideanGeometry Erdos827
open scoped Classical
theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro X size gp EX D h1 hcap hd hull
  obtain ⟨r, Q, hQX, hQ4, hQr⟩ := OMA.SatKernel827.saturationKernel X size gp h1 hcap hd hull
  refine ⟨r, Q, hQX, hQ4, hQr, ?_, OMA.Free396.free396 size gp hQX hQ4 r⟩
  -- non-extendability at r is AUTOMATIC (zero-sorry branch):
  intro B hB z hz hzr
  have hBQ : B ⊆ Q := (Finset.mem_powersetCard.mp hB).1
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hB).2
  have hpQ : p ∈ Q := hBQ (Finset.mem_insert_self p ({q} : Finset ℝ²))
  have hqQ : q ∈ Q := hBQ (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl)))
  have hBc : ({p, q} : Finset ℝ²).card = 2 := card_pair hpq
  have hW : (Q \ ({p, q} : Finset ℝ²)).card = 2 := by
    rw [card_sdiff_of_subset hBQ, hQ4, hBc]
  obtain ⟨s, t, hst, hWst⟩ := Finset.card_eq_two.mp hW
  have hsW : s ∈ Q \ ({p, q} : Finset ℝ²) :=
    hWst.symm ▸ Finset.mem_insert_self s ({t} : Finset ℝ²)
  have htW : t ∈ Q \ ({p, q} : Finset ℝ²) :=
    hWst.symm ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
  obtain ⟨hzX, hzQ⟩ := Finset.mem_sdiff.mp hz
  -- s and t COMPLETE the pair {p,q} at radius r (they are Q-triples):
  have hQrW : ∀ w ∈ ({s, t} : Finset ℝ²), OnCircleOfRadius (insert w ({p, q} : Finset ℝ²)) r := by
    intro w hw
    have hwW : w ∈ Q \ ({p, q} : Finset ℝ²) := hWst ▸ hw
    have hwQ : w ∈ Q := (Finset.mem_sdiff.mp hwW).1
    apply hQr
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hwQ
      · exact hpQ
      · exact hqQ
    · rw [Finset.card_insert_of_notMem ((Finset.mem_sdiff.mp hwW).2), hBc]
  -- z, s, t are three distinct points of X completing the pair {p,q} at r:
  exact OMA.Free396.three_insert_impossible_dz gp.2
    (fun x hx => hQX (hBQ hx)) hBc
    hzX (hQX (Finset.mem_sdiff.mp hsW).1) (hQX (Finset.mem_sdiff.mp htW).1)
    (fun hx => hzQ (hBQ hx)) (Finset.mem_sdiff.mp hsW).2 (Finset.mem_sdiff.mp htW).2
    (fun h => hzQ (by rw [h]; exact (Finset.mem_sdiff.mp hsW).1))
    (fun h => hzQ (by rw [h]; exact (Finset.mem_sdiff.mp htW).1))
    hst
    hzr
    (hQrW s (Finset.mem_insert_self s ({t} : Finset ℝ²)))
    (hQrW t (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))))

#print axioms OMA.Free396.two_distances_dz
#print axioms OMA.Free396.three_insert_impossible_dz
#print axioms OMA.Free396.fan_degree_dz
#print axioms OMA.Free396.free396
#print axioms OMA.solution
