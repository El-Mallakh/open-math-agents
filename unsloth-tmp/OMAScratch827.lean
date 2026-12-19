import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1
import Mathlib.Tactic

-- SCRATCH (never submitted as-is): pre-stage for the future step
-- Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3.R1.H2
-- (geometric closure of the saturation data), reduction PR #307452.
-- Sources: parent-main templates from reductions/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.lean
-- (no_three_equal_outer + hdbl/hsubB/hparts/h249 block, adapted with explicit binders) and
-- reductions/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.lean (H3 clause / H2 text).

namespace OMA.ClosurePreStage
open Finset EuclideanGeometry Erdos827 OMA.CircumradiusHyperbola
open scoped Classical

/-- Mechanical part 1: the clause's "no three equal outer circumradii" condition is automatic
from general position (template: parent main). -/
lemma no3_outer {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {Q : Finset ℝ²}
    (hQX : Q ⊆ X) {q₀ q₁ q₂ x y : ℝ²} {c : ℝ}
    (hq0 : q₀ ∈ Q) (hq1 : q₁ ∈ Q) (hq2 : q₂ ∈ Q) (n01 : q₀ ≠ q₁) (n02 : q₀ ≠ q₂) (n12 : q₁ ≠ q₂)
    (hx : x ∈ X \ Q) (hy : y ∈ X \ Q) (hxy : x ≠ y)
    (c0 : OnCircleOfRadius {q₀, x, y} c) (c1 : OnCircleOfRadius {q₁, x, y} c)
    (c2 : OnCircleOfRadius {q₂, x, y} c) : False := by
  obtain ⟨hxX, hxQ⟩ := mem_sdiff.mp hx
  obtain ⟨hyX, hyQ⟩ := mem_sdiff.mp hy
  exact no_three_equal_outer gp.2 (hQX hq0) (hQX hq1) (hQX hq2) hxX hyX n01 n02 n12
    (fun e => hxQ (e ▸ hq0)) (fun e => hxQ (e ▸ hq1)) (fun e => hxQ (e ▸ hq2))
    (fun e => hyQ (e ▸ hq0)) (fun e => hyQ (e ▸ hq1)) (fun e => hyQ (e ▸ hq2))
    hxy c0 c1 c2

/-- Mechanical part 2: from 396 free outside pairs, at least 249 carry no Type-2 configuration
(template: parent main's hsubB/hparts/h249 block + double_type2_le_147). -/
lemma f249 {X : Finset ℝ²} (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    {Q : Finset ℝ²} (hQX : Q ⊆ X) (hQ4 : Q.card = 4) {r : ℝ}
    (hQr : ∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r)
    (hG : 396 ≤ (((X \ Q).powersetCard 2).filter (fun P => ∀ b ∈ Q, ¬OnCircleOfRadius (insert b P) r)).card) :
    let G := ((X \ Q).powersetCard 2).filter (fun P => ∀ b ∈ Q, ¬OnCircleOfRadius (insert b P) r)
    249 ≤ (G.filter (fun P => ¬∃ B₁ ∈ Q.powersetCard 2, ∃ B₂ ∈ Q.powersetCard 2, Disjoint B₁ B₂ ∧
      ∃ x y, P = {x, y} ∧ x ≠ y ∧
      (∃ c₁, ∀ u ∈ B₁, OnCircleOfRadius {u, x, y} c₁) ∧
      (∃ c₂, ∀ v ∈ B₂, OnCircleOfRadius {v, x, y} c₂))).card := by
      have hdbl := double_type2_le_147 hX gp hQX hQ4 hQr
      let G := ((X \ Q).powersetCard 2).filter (fun P => ∀ b ∈ Q, ¬ OnCircleOfRadius (insert b P) r)
      let B₂ := ((X \ Q).powersetCard 2).filter (fun P =>
        ∃ p ∈ Q, ∃ q ∈ Q, ∃ p' ∈ Q, ∃ q' ∈ Q,
          ({p, q, p', q'} : Finset ℝ²) = Q ∧ p ≠ q ∧ p' ≠ q' ∧ p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q' ∧
          ∃ x y, P = {x, y} ∧ x ≠ y ∧
          (∃ c₁, OnCircleOfRadius {p, x, y} c₁ ∧ OnCircleOfRadius {q, x, y} c₁) ∧
          (∃ c₂, OnCircleOfRadius {p', x, y} c₂ ∧ OnCircleOfRadius {q', x, y} c₂))
      have hsubB : G.filter (fun P => ∃ B₁ ∈ Q.powersetCard 2, ∃ B₂' ∈ Q.powersetCard 2, Disjoint B₁ B₂' ∧
          ∃ x y, P = {x, y} ∧ x ≠ y ∧
            (∃ c₁, ∀ u ∈ B₁, OnCircleOfRadius {u, x, y} c₁) ∧
            (∃ c₂, ∀ v ∈ B₂', OnCircleOfRadius {v, x, y} c₂)) ⊆ B₂ := by
        intro P hP
        obtain ⟨hPG, B₁, hB₁, B₂', hB₂, hdisj, x, y, rfl, xne, ⟨c₁, hc1⟩, ⟨c₂, hc2⟩⟩ := mem_filter.mp hP
        obtain ⟨hB₁Q, hB₁c⟩ := mem_powersetCard.mp hB₁
        obtain ⟨hB₂Q, hB₂c⟩ := mem_powersetCard.mp hB₂
        obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp hB₁c
        obtain ⟨p', q', hp'q', rfl⟩ := card_eq_two.mp hB₂c
        have hpp' : p ≠ p' := fun e => by
          subst e; exact (disjoint_left.mp hdisj) (mem_insert_self ..) (mem_insert_self ..)
        have hpq' : p ≠ q' := fun e => by
          subst e; exact (disjoint_left.mp hdisj) (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self ..))
        have hqp' : q ≠ p' := fun e => by
          subst e; exact (disjoint_left.mp hdisj) (mem_insert_of_mem (mem_singleton_self ..)) (mem_insert_self ..)
        have hqq' : q ≠ q' := fun e => by
          subst e; exact (disjoint_left.mp hdisj) (mem_insert_of_mem (mem_singleton_self ..)) (mem_insert_of_mem (mem_singleton_self ..))
        have hunion : ({p, q, p', q'} : Finset ℝ²) = Q := by
          apply eq_of_subset_of_card_le
          · intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact hB₁Q (by simp)
            · exact hB₁Q (by simp)
            · exact hB₂Q (by simp)
            · exact hB₂Q (by simp)
          · rw [hQ4, card_insert_of_notMem (by simp [hpq, hpp', hpq']),
              card_insert_of_notMem (by simp [hqp', hqq']), card_pair hp'q']
        exact mem_filter.mpr ⟨(mem_filter.mp hPG).1,
          p, hB₁Q (by simp), q, hB₁Q (by simp), p', hB₂Q (by simp), q', hB₂Q (by simp),
          hunion, hpq, hp'q', hpp', hpq', hqp', hqq', x, y, rfl, xne,
          ⟨c₁, hc1 p (by simp), hc1 q (by simp)⟩, ⟨c₂, hc2 p' (by simp), hc2 q' (by simp)⟩⟩
      have hparts := card_filter_add_card_filter_not (s := G) (fun P =>
        ∃ B₁ ∈ Q.powersetCard 2, ∃ B₂' ∈ Q.powersetCard 2, Disjoint B₁ B₂' ∧
          ∃ x y, P = {x, y} ∧ x ≠ y ∧
            (∃ c₁, ∀ u ∈ B₁, OnCircleOfRadius {u, x, y} c₁) ∧
            (∃ c₂, ∀ v ∈ B₂', OnCircleOfRadius {v, x, y} c₂))
      have h249 : 249 ≤ (G.filter (fun P => ¬ ∃ B₁ ∈ Q.powersetCard 2, ∃ B₂' ∈ Q.powersetCard 2,
          Disjoint B₁ B₂' ∧ ∃ x y, P = {x, y} ∧ x ≠ y ∧
            (∃ c₁, ∀ u ∈ B₁, OnCircleOfRadius {u, x, y} c₁) ∧
            (∃ c₂, ∀ v ∈ B₂', OnCircleOfRadius {v, x, y} c₂))).card := by
        have hb2 : (G.filter (fun P => ∃ B₁ ∈ Q.powersetCard 2, ∃ B₂' ∈ Q.powersetCard 2,
            Disjoint B₁ B₂' ∧ ∃ x y, P = {x, y} ∧ x ≠ y ∧
              (∃ c₁, ∀ u ∈ B₁, OnCircleOfRadius {u, x, y} c₁) ∧
              (∃ c₂, ∀ v ∈ B₂', OnCircleOfRadius {v, x, y} c₂))).card ≤ 147 :=
          (card_le_card hsubB).trans hdbl
        change G.card ≥ 396 at hG
        omega
      exact h249

theorem closure_skel : ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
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
  ∀ (r : ℝ), ∀ Q ⊆ X, Q.card = 4 →
    (∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) →
    (∀ B ∈ Q.powersetCard 2, ∀ z ∈ X \ Q, ¬OnCircleOfRadius (insert z B) r) →
    396 ≤ (((X \ Q).powersetCard 2).filter (fun P => ∀ b ∈ Q, ¬OnCircleOfRadius (insert b P) r)).card →
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y
:= by
  intro X size gp EX D h1 hcap hd hull r Q hQX hQ4 hQr hsat hG396
  have hno3 : ∀ q₀ ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₀ ≠ q₁ → q₀ ≠ q₂ → q₁ ≠ q₂ →
      ∀ x ∈ X \ Q, ∀ y ∈ X \ Q, x ≠ y → ∀ c : ℝ,
        ¬(OnCircleOfRadius {q₀, x, y} c ∧ OnCircleOfRadius {q₁, x, y} c ∧ OnCircleOfRadius {q₂, x, y} c) := by
    intro q₀ hq0 q₁ hq1 q₂ hq2 n01 n02 n12 x hx y hy hxy c hc
    exact no3_outer gp hQX hq0 hq1 hq2 n01 n02 n12 hx hy hxy hc.1 hc.2.1 hc.2.2
  have hG : 396 ≤ (((X \ Q).powersetCard 2).filter (fun P => ∀ b ∈ Q, ¬OnCircleOfRadius (insert b P) r)).card := hG396
  have h249 := f249 size gp hQX hQ4 hQr hG
  -- THE GAP (research-level): the geometric closure itself - from the saturated non-extendable
  -- Q, the ≥396/249 free-pair counts and the hyperbola cap, produce the rainbow 5-set.
  -- Machinery: type2_hyperbola (Type-2 points lie on a rectangular hyperbola), cap -> sections
  -- ≤ 24, two_hyperbolas_le_four, chord_sum (centre reflections), eq_radius_four_no_parallelogram,
  -- HyperbolaEight.rectangular25 pipeline, LRC07 H1'/H2' (r/35548, r/35549). See failure report
  -- 5787958b on the wiki for the full analysis.
  sorry

end OMA.ClosurePreStage
