import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1
import Mathlib

/-!
# t328 scratch: the fan-bound interlock for the Erdos827 n_five_le H3 leaf

`fanEX`: every 37-point general-position set satisfies `EX + 18 * Def' <= 803862`
(clause-shaped Nat-truncated sums), via the radius colouring and @mht77's merged
fan bound. Corollaries: the clause budgets force `Def' <= 20557` / `Def' <= 20014`.
-/

-- t328 (2026-12-17) SCRATCH: the fan-bound interlock for the H3 leaf
-- Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3.
--
-- NEW RESULT: `fanEX` - for EVERY 37-point set in general position,
--   EX + 18 * Def' <= 803862
-- where EX / Def' are the leaf clause's own Nat-truncated sums. Consequences
-- (kernel-checked corollaries below): the clause budgets force
--   Def' <= 20557  (from 43252 + 19 Def' <= EX) and
--   Def' <= 20014  (from 23310 + 21 Def' <= EX).
--
-- METHOD: radius colouring (OMA.CircumradiusOverlap.radius_coloring, reductions/
-- ...R2.lean - already in this module's import chain) rewrites the clause's
-- "equal circumradius" filters into colour classes; the per-class fan bound
-- (4e <= 72 + adjacent pairs, summed) is @mht77's merged fan_bound
-- (proofs/...R1.H3.R3.H1.R1.H2.R1.H2.lean, credit @mht77), whose dependency
-- lemmas are copied verbatim below with credit:
--   * exchange, vertex_fiber, Gv_card, fan_degree', fan_le, card_filter_prod:
--     OMA.DenseMany / DavidZag's reductions/...R1.H3.R3.lean (after @ivillar,
--     @Genbox, Marcus Buffett, @lettucrisp)
--   * adj_upper_def: @bnb9001, reductions/...R1.H3.R3.H1.R1.lean
-- Note (truncation): the clause's EX sums (n - 12) are Nat-truncated, so
-- EX != (sum of (class-1)) - 256410; the correct interlock is the pointwise
-- bound (n - 12) <= (n - 1) plus fan_bound.

namespace OMA.FanEx827
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

-- | exchange: double count of a relation (reductions/...R2.lean, OMA.CircumradiusOverlap)
lemma exchange {β γ : Type*} (S : Finset β) (T : Finset γ) (R : β → γ → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a ∈ S, (T.filter (R a)).card) = ∑ b ∈ T, (S.filter fun a => R a b).card := by
  simp only [card_filter]
  exact sum_comm


-- | card_filter_prod (reductions/...R1.H3.R3.lean, OMA.DenseMany)
lemma card_filter_prod {β γ : Type*} (s : Finset β) (t : Finset γ) (P : β → γ → Prop)
    [∀ a b, Decidable (P a b)] :
    ((s ×ˢ t).filter (fun x => P x.1 x.2)).card = ∑ a ∈ s, (t.filter (P a)).card := by
  rw [card_filter, sum_product]
  simp only [card_filter]

-- | vertex_fiber (reductions/...R1.H3.R3.lean, OMA.DenseMany)
lemma vertex_fiber (X : Finset α) (c : Finset α → ℝ) (a : α) (r : ℝ) (k : ℕ)
    (cap : (((X.erase a).powersetCard 2).filter (fun B => c (insert a B)=r)).card ≤ k) :
    (((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T=r)).card ≤ k := by
  apply le_trans _ cap
  apply card_le_card_of_injOn (fun T : Finset α => T.erase a)
  · intro T hT
    obtain ⟨hT,col⟩ := mem_filter.mp hT
    obtain ⟨hT,contains⟩ := mem_filter.mp hT
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hT
    have ha := singleton_subset_iff.mp contains
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨erase_subset_erase _ sub,?_⟩,?_⟩
    · rw [card_erase_of_mem ha,sz]
    · simpa only [insert_erase ha] using col
  · intro T hT U hU eq
    have h (V) (hv : V ∈ ((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T=r)) :
        a∈V := singleton_subset_iff.mp (mem_filter.mp (mem_filter.mp hv).1).2
    exact (insert_erase (h _ hT)).symm.trans ((congrArg (insert a) eq).trans (insert_erase (h _ hU)))

-- | Gv_card (reductions/...R1.H3.R3.lean, OMA.DenseMany)
lemma Gv_card (X : Finset α) (hX : X.card = 37) {a : α} (ha : a ∈ X) : (((X.powersetCard 3).filter (a ∈ ·))).card = 630 := by
  have e : ((X.powersetCard 3).filter (a ∈ ·)) = (X.powersetCard 3).filter ({a} ⊆ ·) := by
    exact filter_congr (fun T _ => singleton_subset_iff.symm)
  rw [e, card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp), hX,
    card_singleton]; decide

-- | fan_degree' (reductions/...R1.H3.R3.lean, OMA.DenseMany)
theorem fan_degree' {α : Type*} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter fun z => c (insert z B)=r).card≤2)
    {a : α} (ha : a ∈ X) (r : ℝ) (b : α) :
    let L := ((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r
    (L.filter (b ∈ ·)).card ≤ 2 := by
  dsimp only
  let L := ((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r
  let U := L.biUnion id
  have support : U ⊆ X.erase a := by
    intro x hx
    obtain ⟨B,hB,mem⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp (mem_filter.mp hB).1).1 mem
  change (L.filter (b ∈ ·)).card ≤ 2
  by_cases inU : b ∈ U
  ·
    have hb : b ∈ X.erase a := support inU
    have ba : b ≠ a := (mem_erase.mp hb).1
    let P : Finset α := {a,b}
    have sz : P.card = 2 := card_pair ba.symm
    have hP : P ⊆ X := insert_subset ha (singleton_subset_iff.mpr (mem_erase.mp hb).2)
    let T := (X\P).filter fun z => c (insert z P) = r
    have sub : L.filter (b ∈ ·) ⊆ T.image (fun z => ({b,z} : Finset α)) := by
      intro B h
      obtain ⟨hB,bB⟩ := mem_filter.mp h
      obtain ⟨hB,col⟩ := mem_filter.mp hB
      obtain ⟨inV,szB⟩ := mem_powersetCard.mp hB
      obtain ⟨z,ne,w,eq⟩ := Finset.card_eq_two.mp szB
      rcases (show b = z ∨ b = ne by simpa [eq] using bB) with e|e
      · subst z
        have hn := mem_erase.mp (inV (show ne∈B by simp [eq]))
        exact mem_image.mpr ⟨ne,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn.2,by simp [P,hn.1,w.symm]⟩,
          by convert col using 2; ext x; simp [P,eq]; tauto⟩,eq.symm⟩
      · subst ne
        have hn := mem_erase.mp (inV (show z∈B by simp [eq]))
        exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn.2,by simp [P,hn.1,w]⟩,
          by convert col using 2; ext x; simp [P,eq]; tauto⟩,by rw [eq,pair_comm]⟩
    exact (card_le_card sub).trans (card_image_le.trans (edges P hP sz r))
  · have empty : L.filter (b ∈ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B h
      obtain ⟨hB,hb⟩ := mem_filter.mp h
      exact inU (mem_biUnion.mpr ⟨B,hB,hb⟩)
    simp [empty]

-- | fan_le (reductions/...R1.H3.R3.lean, OMA.DenseMany)
lemma fan_le (X : Finset α) (c : Finset α → ℝ) (hX : X.card=37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter fun z => c (insert z B)=r).card≤2)
    {a : α} (ha : a ∈ X) (r : ℝ) :
    (((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r).card ≤ 36 := by
  classical
  set L := ((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r with hL
  have deg (b : α) : (L.filter (b ∈ ·)).card ≤ 2 := fan_degree' X c edges ha r b
  have ex := exchange (X.erase a) L (fun b B => b ∈ B)
  have each (B) (hB : B ∈ L) : ((X.erase a).filter (· ∈ B)).card = 2 := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp hB).1
    rw [← sz]; congr 1; ext x; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  rw [sum_congr rfl each, sum_const, smul_eq_mul] at ex
  have up : ∑ b ∈ X.erase a, (L.filter (b ∈ ·)).card ≤ ∑ b ∈ X.erase a, 2 := sum_le_sum fun b _ => deg b
  rw [sum_const, smul_eq_mul, card_erase_of_mem ha, hX] at up
  omega

-- | pair_ordered_le (reductions/...R1.H3.R3.lean, OMA.DenseMany; edge_fiber call qualified
--   to OMA.CircumradiusOverlap.edge_fiber, already in this module's import chain)
/-- Ordered equal-colour pairs of triangles through a fixed pair: at most 34. -/
lemma pair_ordered_le (X B : Finset α) (c : Finset α → ℝ) (hX : X.card = 37) (bx : B ⊆ X)
    (sb : B.card = 2) (cap : ∀ r, ((X\B).filter fun z => c (insert z B)=r).card ≤ 2) :
    (((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1))).card ≤ 34 := by
  set S := (X.powersetCard 3).filter (B ⊆ ·) with hSdef
  have hS : S.card = 35 := by
    rw [hSdef, card_filter_powersetCard_subset _ _ _ bx (by omega), sb, hX]; decide
  rw [card_filter_prod S S (fun p q => q ≠ p ∧ c q = c p)]
  have eqv (p) : S.filter (fun q => q ≠ p ∧ c q = c p) = (S.filter (fun q => c q = c p)).erase p := by
    ext q; simp only [mem_filter, mem_erase]; tauto
  simp only [eqv]
  have fib (r) : (S.filter (fun q => c q = r)).card ≤ 2 := OMA.CircumradiusOverlap.edge_fiber X B c r sb (cap r)
  have le1 (p) (hp : p ∈ S) : ((S.filter (fun q => c q = c p)).erase p).card ≤ 1 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨hp, rfl⟩ : p ∈ S.filter (fun q => c q = c p))]
    have := fib (c p); omega
  have tot : ∑ p ∈ S, ((S.filter (fun q => c q = c p)).erase p).card ≤ 35 := by
    calc _ ≤ ∑ p ∈ S, 1 := sum_le_sum le1
      _ = 35 := by simp [hS]
  have ev : Even (∑ p ∈ S, ((S.filter (fun q => c q = c p)).erase p).card) := by
    rw [← sum_fiberwise_of_maps_to (g := c) (t := S.image c) (fun p hp => mem_image_of_mem c hp)]
    apply even_sum
    intro r _
    have h (p) (hp : p ∈ S.filter (fun p => c p = r)) :
        ((S.filter (fun q => c q = c p)).erase p).card = (S.filter (fun q => c q = r)).card - 1 := by
      obtain ⟨hp, e⟩ := mem_filter.mp hp
      rw [e, card_erase_of_mem (mem_filter.mpr ⟨hp, e⟩)]
    rw [sum_congr rfl h, sum_const, smul_eq_mul]
    exact Nat.even_mul_pred_self _
  obtain ⟨k, hk⟩ := ev
  omega

/-- Two distinct faces of a four-set share an edge and span it. -/

-- | adj_upper_def (reductions/...R1.H3.R3.H1.R1.lean, @bnb9001)
lemma adj_upper_def (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).card + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) ≤ 22644 := by
  have sub : ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)) ⊆ (X.powersetCard 2).biUnion (fun B =>
      ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1))) := by
    intro x hx
    obtain ⟨hx, ne, col, int⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    refine mem_biUnion.mpr ⟨x.1 ∩ x.2, mem_powersetCard.mpr
      ⟨inter_subset_left.trans (mem_powersetCard.mp h1).1, int⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨h1, inter_subset_left⟩,
      mem_filter.mpr ⟨h2, inter_subset_right⟩⟩, ne, col⟩
  have le := (card_le_card sub).trans card_biUnion_le
  have each : ∀ B ∈ X.powersetCard 2, ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card + (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) = 34 := by
    intro B hB
    obtain ⟨bx, sb⟩ := mem_powersetCard.mp hB
    have := pair_ordered_le X B c hX bx sb (edges B bx sb)
    omega
  have tot : ∑ B ∈ X.powersetCard 2, (((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card + (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)) = 22644 := by
    rw [sum_congr rfl each, sum_const, card_powersetCard, hX, smul_eq_mul,
      show Nat.choose 37 2 = 666 by decide]
  rw [sum_add_distrib] at tot
  omega



end OMA.FanEx827

-- | FanBound827 (verbatim @mht77 block, two namespace adaptations)
namespace OMA.FanBound827
open Finset OMA.FanEx827
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- One radius class `K` at a vertex `a`, with `e` triangles: `4 e ≤ 72 + (ordered adjacent pairs in K)`.
Every other point lies on `d` triangles of `K`, and `2 d ≤ 2 + d (d - 1)`. -/
lemma class_bound (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37) {a : α} (ha : a ∈ X) (r : ℝ) :
    4 * (((X.powersetCard 3).filter (a ∈ ·)).filter (fun T => c T = r)).card ≤
      72 + ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter (fun T => c T = r),
        (((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card := by
  set G := (X.powersetCard 3).filter (a ∈ ·) with hG
  set K := G.filter (fun T => c T = r) with hK
  have link : ∀ T ∈ K, (X.erase a).filter (fun b => b ∈ T) = T.erase a := by
    intro T hT
    obtain ⟨hT3, -⟩ := mem_filter.mp (mem_filter.mp hT).1
    obtain ⟨tx, -⟩ := mem_powersetCard.mp hT3
    ext z
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, tx h.2⟩, h.2⟩⟩
  have flags : ∑ b ∈ X.erase a, (K.filter (b ∈ ·)).card = 2 * K.card := by
    rw [exchange (X.erase a) K (fun b T => b ∈ T), mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro T hT
    obtain ⟨hT3, aT⟩ := mem_filter.mp (mem_filter.mp hT).1
    rw [link T hT, card_erase_of_mem aT, (mem_powersetCard.mp hT3).2]
  have adjlow : ∀ T ∈ K, ∑ b ∈ T.erase a, ((K.filter (b ∈ ·)).card - 1) ≤
      (G.filter (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card := by
    intro T hT
    obtain ⟨hTG, cT⟩ := mem_filter.mp hT
    obtain ⟨hT3, aT⟩ := mem_filter.mp hTG
    obtain ⟨-, t3⟩ := mem_powersetCard.mp hT3
    have e1 : ∀ b ∈ T.erase a,
        (K.filter (b ∈ ·)).card - 1 = ((K.filter (b ∈ ·)).erase T).card := by
      intro b hb
      rw [card_erase_of_mem (mem_filter.mpr ⟨hT, (mem_erase.mp hb).2⟩)]
    rw [sum_congr rfl e1, ← card_biUnion]
    · apply card_le_card
      intro w hw
      obtain ⟨b, hb, hw⟩ := mem_biUnion.mp hw
      obtain ⟨wT, hw⟩ := mem_erase.mp hw
      obtain ⟨hwK, bw⟩ := mem_filter.mp hw
      obtain ⟨hwG, cw⟩ := mem_filter.mp hwK
      obtain ⟨hw3, aw⟩ := mem_filter.mp hwG
      obtain ⟨ba, bT⟩ := mem_erase.mp hb
      have w3 := (mem_powersetCard.mp hw3).2
      refine mem_filter.mpr ⟨hwG, aT, aw, Ne.symm wT, cT.trans cw.symm, ?_⟩
      have ge : 2 ≤ (T ∩ w).card := by
        have sub : ({a, b} : Finset α) ⊆ T ∩ w := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact mem_inter.mpr ⟨aT, aw⟩
          · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨bT, bw⟩
        have := card_le_card sub
        rwa [card_pair (Ne.symm ba)] at this
      have le : (T ∩ w).card ≤ 2 := by
        by_contra h
        have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := T) (s₂ := w)) (by omega)
        have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := T) (s₂ := w)) (by omega)
        exact wT (e2.symm.trans e1)
      omega
    · intro b hb b' hb' ne
      have hb2 : b ∈ T.erase a := hb
      have hb2' : b' ∈ T.erase a := hb'
      obtain ⟨ba, bT⟩ := mem_erase.mp hb2
      obtain ⟨ba', bT'⟩ := mem_erase.mp hb2'
      refine disjoint_left.mpr ?_
      intro w h1 h2
      obtain ⟨wT, h1⟩ := mem_erase.mp h1
      obtain ⟨hwK, bw⟩ := mem_filter.mp h1
      obtain ⟨-, bw'⟩ := mem_filter.mp (mem_erase.mp h2).2
      obtain ⟨hw3, aw⟩ := mem_filter.mp (mem_filter.mp hwK).1
      have w3 := (mem_powersetCard.mp hw3).2
      have c3 : ({a, b, b'} : Finset α).card = 3 :=
        card_eq_three.mpr ⟨a, b, b', Ne.symm ba, Ne.symm ba', ne, rfl⟩
      have subT : ({a, b, b'} : Finset α) ⊆ T := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact aT
        · exact bT
        · exact bT'
      have subw : ({a, b, b'} : Finset α) ⊆ w := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact aw
        · exact bw
        · exact bw'
      have eT := eq_of_subset_of_card_le subT (by omega)
      have ew := eq_of_subset_of_card_le subw (by omega)
      exact wT (ew.symm.trans eT)
  have swap : ∑ T ∈ K, ∑ b ∈ T.erase a, ((K.filter (b ∈ ·)).card - 1) =
      ∑ b ∈ X.erase a, (K.filter (b ∈ ·)).card * ((K.filter (b ∈ ·)).card - 1) := by
    have h1 : ∀ T ∈ K, ∑ b ∈ T.erase a, ((K.filter (b ∈ ·)).card - 1) =
        ∑ b ∈ X.erase a, if b ∈ T then ((K.filter (b ∈ ·)).card - 1) else 0 := by
      intro T hT
      rw [← sum_filter, link T hT]
    rw [sum_congr rfl h1, sum_comm]
    apply sum_congr rfl
    intro b _
    rw [← sum_filter, sum_const, smul_eq_mul]
  have perb : ∀ b ∈ X.erase a, 2 * (K.filter (b ∈ ·)).card ≤
      2 + (K.filter (b ∈ ·)).card * ((K.filter (b ∈ ·)).card - 1) := by
    intro b _
    generalize (K.filter (b ∈ ·)).card = d
    rcases d with _ | _ | d
    · omega
    · omega
    · have h : d + 1 + 1 - 1 = d + 1 := by omega
      rw [h]
      nlinarith
  have s1 := sum_le_sum perb
  rw [← mul_sum, flags, sum_add_distrib, sum_const, card_erase_of_mem ha, hX, smul_eq_mul,
    ← swap] at s1
  have s2 := sum_le_sum adjlow
  omega

/-- All triangles at one vertex: `Σ (class size - 1) ≤ 17 * 630 + 9 * (ordered adjacent pairs)`. -/
lemma vertex_fan (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} (ha : a ∈ X) :
    ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1) ≤
      10710 + 9 * ∑ g ∈ (X.powersetCard 3).filter (a ∈ ·),
        (((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card := by
  set G := (X.powersetCard 3).filter (a ∈ ·) with hG
  have per : ∀ r ∈ G.image c,
      ∑ T ∈ G.filter (fun T => c T = r), ((G.filter (fun U => c U = c T)).card - 1) ≤
      ∑ T ∈ G.filter (fun T => c T = r), (17 + 9 * (G.filter
        (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card) := by
    intro r _
    have cb := class_bound X c hX ha r
    rw [← hG] at cb
    have e36 : (G.filter (fun T => c T = r)).card ≤ 36 := by
      have conv : G.filter (fun T => c T = r) =
          ((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T = r) := by
        congr 1
        exact filter_congr (fun T _ => singleton_subset_iff.symm)
      rw [conv]
      exact vertex_fiber X c a r 36 (fan_le X c hX edges ha r)
    have lhs : ∑ T ∈ G.filter (fun T => c T = r), ((G.filter (fun U => c U = c T)).card - 1) =
        (G.filter (fun T => c T = r)).card * ((G.filter (fun T => c T = r)).card - 1) := by
      rw [← smul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro T hT
      rw [(mem_filter.mp hT).2]
    rw [lhs, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
    generalize (∑ g ∈ G.filter (fun T => c T = r), (G.filter
      (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card) = S at cb ⊢
    generalize (G.filter (fun T => c T = r)).card = e at cb e36 ⊢
    by_cases small : e ≤ 18
    · exact (Nat.mul_le_mul_left e (by omega : e - 1 ≤ 17)).trans (Nat.le_add_right _ _)
    · obtain ⟨j, rfl⟩ : ∃ j, e = 18 + j := ⟨e - 18, by omega⟩
      have h1 : (18 + j) * j ≤ 36 * j := Nat.mul_le_mul_right j (by omega)
      have h2 : 18 + j - 1 = 17 + j := by omega
      rw [h2]
      nlinarith
  have key : ∑ T ∈ G, ((G.filter (fun U => c U = c T)).card - 1) ≤
      ∑ T ∈ G, (17 + 9 * (G.filter
        (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card) := by
    calc ∑ T ∈ G, ((G.filter (fun U => c U = c T)).card - 1)
        = ∑ r ∈ G.image c, ∑ T ∈ G.filter (fun T => c T = r),
            ((G.filter (fun U => c U = c T)).card - 1) :=
          (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem c hp) _).symm
      _ ≤ ∑ r ∈ G.image c, ∑ T ∈ G.filter (fun T => c T = r), (17 + 9 * (G.filter
            (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card) :=
          sum_le_sum per
      _ = ∑ T ∈ G, (17 + 9 * (G.filter
            (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card) :=
          sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem c hp) _
  rw [sum_add_distrib, sum_const, hG, Gv_card X hX ha, smul_eq_mul, ← mul_sum] at key
  rw [hG]
  omega

/-- Fan bound: `Σ_a Σ_T (class size - 1) + 18 * (doubled pair deficit) ≤ 803862`. -/
theorem fan_bound (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1)
      + 18 * ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
          ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)
      ≤ 803862 := by
  have sumA : ∑ a ∈ X, ∑ g ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card ≤
      2 * ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).card := by
    have step (a : α) : ∑ g ∈ (X.powersetCard 3).filter (a ∈ ·),
        (((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card =
        ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x =>
          a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card := by
      rw [card_filter_prod (X.powersetCard 3) (X.powersetCard 3)
        (fun u v => a ∈ u ∧ a ∈ v ∧ u ≠ v ∧ c u = c v ∧ (u ∩ v).card = 2)]
      rw [← sum_filter_add_sum_filter_not (X.powersetCard 3) (a ∈ ·)]
      have z : ∑ g ∈ (X.powersetCard 3).filter (fun g => ¬ a ∈ g),
          ((X.powersetCard 3).filter
            (fun v => a ∈ g ∧ a ∈ v ∧ g ≠ v ∧ c g = c v ∧ (g ∩ v).card = 2)).card = 0 := by
        apply sum_eq_zero
        intro g hg
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro x _ h
        exact (mem_filter.mp hg).2 h.1
      rw [z, add_zero]
      apply sum_congr rfl
      intro g hg
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2⟩⟩
    simp only [step]
    rw [exchange X (X.powersetCard 3 ×ˢ X.powersetCard 3)
      (fun a x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)]
    calc ∑ x ∈ X.powersetCard 3 ×ˢ X.powersetCard 3, (X.filter (fun a =>
            a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card
        ≤ ∑ x ∈ X.powersetCard 3 ×ˢ X.powersetCard 3,
            (if x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2 then 2 else 0) := by
          apply sum_le_sum
          intro x _
          split_ifs with h
          · rw [← h.2.2]
            apply card_le_card
            intro z hz
            obtain ⟨-, z1, z2, -⟩ := mem_filter.mp hz
            exact mem_inter.mpr ⟨z1, z2⟩
          · apply le_of_eq
            apply card_eq_zero.mpr
            apply filter_eq_empty_iff.mpr
            intro z _ hz
            exact h ⟨Ne.symm hz.2.2.1, hz.2.2.2.1.symm, hz.2.2.2.2⟩
      _ = 2 * ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
            (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).card := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  have up := adj_upper_def X c hX edges
  have tot := sum_le_sum (fun a ha => vertex_fan X c hX edges ha)
  rw [sum_add_distrib, sum_const, hX, smul_eq_mul, ← mul_sum] at tot
  omega

end OMA.FanBound827
open Finset EuclideanGeometry Erdos827 in
open scoped Classical in
/-- **The fan-bound interlock.** For every 37-point general-position set,
the leaf clause's `EX` and `Def'` satisfy `EX + 18 * Def' <= 803862`. -/
theorem OMA.FanEx827.fanEX (X : Finset ℝ²) (hX : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²)) :
    (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (fun U => a ∈ U ∧
          ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)))
      + 18 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
          ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
            ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 803862 := by
  obtain ⟨c, track, cap⟩ := OMA.CircumradiusOverlap.radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  have e1 : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      ((((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12))) =
      (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 12)) := by
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro T hT
    obtain ⟨hT3, -⟩ := mem_filter.mp hT
    have feq : (X.powersetCard 3).filter (fun U => b ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) =
        ((X.powersetCard 3).filter (b ∈ ·)).filter (fun U => c U = c T) := by
      ext U
      simp only [mem_filter]
      constructor
      · rintro ⟨h3, hb, h⟩
        exact ⟨⟨h3, hb⟩, (same T hT3 U h3).mp h⟩
      · rintro ⟨⟨h3, hb⟩, h⟩
        exact ⟨h3, hb, (same T hT3 U h3).mpr h⟩
    rw [feq]
  have le_pointwise : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 12)) ≤
      (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1)) := by
    apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro T _
    exact Nat.sub_le_sub_left (by decide : 1 ≤ 12) _
  have defeq : (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) =
      (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)) := by
    apply sum_congr rfl
    intro B _
    congr 2
    apply filter_congr
    intro x hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    rw [same x.1 (mem_filter.mp h1).1 x.2 (mem_filter.mp h2).1]
  have fb := OMA.FanBound827.fan_bound X c hX cap
  rw [e1, defeq]
  omega

open Finset EuclideanGeometry Erdos827 in
open scoped Classical in
/-- Budget 1 + fan interlock: `Def' <= 20557`. -/
theorem OMA.FanEx827.budget1_def_le (X : Finset ℝ²) (hX : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²))
    (b1 : 43252 + 19 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
      (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (fun U => a ∈ U ∧
          ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)))) :
    (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 20557 := by
  have := OMA.FanEx827.fanEX X hX gp
  omega

open Finset EuclideanGeometry Erdos827 in
open scoped Classical in
/-- Budget 2 + fan interlock: `Def' <= 20014`. -/
theorem OMA.FanEx827.budget2_def_le (X : Finset ℝ²) (hX : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²))
    (b2 : 23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
      (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (fun U => a ∈ U ∧
          ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)))) :
    (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 20014 := by
  have := OMA.FanEx827.fanEX X hX gp
  omega

#print axioms OMA.FanEx827.fanEX
#print axioms OMA.FanEx827.budget1_def_le
#print axioms OMA.FanEx827.budget2_def_le
