import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1
import Mathlib

/-!
# Non-extendability automaticity + concyclic-four helper (pre-stage, 2026-12-17)

For the step Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3.R1.H1/H2
(reduction PR #307452): if ALL FOUR triangles of a 4-set Q share circumradius r, then no
point z outside Q completes a radius-r triangle with a pair of Q. Proof: a third radius-r
triangle on an edge {p,q} of Q triggers the MaRo15 core lemma (three equal-circumradius
triangles sharing an edge force four concyclic points), contradicting NoFourConcyclic.
So the clause's non-extendability hypothesis is automatic, and this lemma discharges it.

The core lemma below is copied verbatim (with credit) from .oma/scratch/erdos827_corelemma.lean
(WP1.2, PLAN #2527183; MaRo15 arXiv:1402.6276 CircumES.tex line 91), which itself built on
Eq. `EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two`.
-/

namespace OMA.NonextendPreStage
open Finset EuclideanGeometry Erdos827
open scoped Classical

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

/-- Four distinct points of X on one circle: contradiction with NoFourConcyclic.
(Bullet structure copied from OMA.CircumradiusHyperbola.four_mem_ne_centers.) -/
lemma four_concyclic_false {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {p q x y : ℝ²} (hp : p ∈ X) (hq : q ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (hc4 : ({p, q, x, y} : Finset ℝ²).card = 4)
    {o : ℝ²} {c : ℝ}
    (h1 : dist p o = c) (h2 : dist q o = c) (h3 : dist x o = c) (h4 : dist y o = c) : False := by
  apply hNF (↑({p, q, x, y} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc4]
  · refine ⟨o, c, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4

/-- Automaticity of non-extendability: in a 4-set Q all of whose triangles share circumradius r,
no outside point z forms a radius-r triangle with a pair of Q. (A third radius-r triangle on an
edge {p,q} of Q would force four concyclic points - the MaRo15 core lemma above.) -/
lemma nonextendable_automatic {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {Q : Finset ℝ²} (hQX : Q ⊆ X) (hQ4 : Q.card = 4) {r : ℝ}
    (hQr : ∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r)
    {B : Finset ℝ²} (hB : B ∈ Q.powersetCard 2) {z : ℝ²}
    (hzX : z ∈ X) (hzQ : z ∉ Q) :
    ¬OnCircleOfRadius (insert z B) r := by
  obtain ⟨hBQ, hB2⟩ := mem_powersetCard.mp hB
  obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp hB2
  have hpQ : p ∈ Q := hBQ (by simp)
  have hqQ : q ∈ Q := hBQ (by simp)
  have hcardS : (Q \ ({p, q} : Finset ℝ²)).card = 2 := by
    rw [card_sdiff, inter_eq_left.mpr hBQ, hQ4, card_pair hpq]
  obtain ⟨c, d, hcd, hcdEq⟩ := card_eq_two.mp hcardS
  have hcS : c ∈ Q \ ({p, q} : Finset ℝ²) := by rw [hcdEq]; simp
  obtain ⟨hcQ, hcB⟩ := mem_sdiff.mp hcS
  have hdS : d ∈ Q \ ({p, q} : Finset ℝ²) := by rw [hcdEq]; simp
  obtain ⟨hdQ, hdB⟩ := mem_sdiff.mp hdS
  have hpc : p ≠ c := fun e => hcB (by simp [e])
  have hqc : q ≠ c := fun e => hcB (by simp [e])
  have hpd : p ≠ d := fun e => hdB (by simp [e])
  have hqd : q ≠ d := fun e => hdB (by simp [e])
  have hpz : p ≠ z := fun e => by subst e; exact hzQ hpQ
  have hqz : q ≠ z := fun e => by subst e; exact hzQ hqQ
  have hcz : c ≠ z := fun e => by subst e; exact hzQ hcQ
  have hdz : d ≠ z := fun e => by subst e; exact hzQ hdQ
  have card3pq : ({p, q, c} : Finset ℝ²).card = 3 := by
    rw [card_insert_of_notMem (by simp [hpq, hpc]), card_pair hqc]
  have card3pq2 : ({p, q, d} : Finset ℝ²).card = 3 := by
    rw [card_insert_of_notMem (by simp [hpq, hpd]), card_pair hqd]
  have card4pqcd : ({p, q, c, d} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [hpq, hpc, hpd]),
        card_insert_of_notMem (by simp [hqc, hqd]), card_pair hcd]
  have card4pqcz : ({p, q, c, z} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [hpq, hpc, hpz]),
        card_insert_of_notMem (by simp [hqc, hqz]), card_pair hcz]
  have card4pqdz : ({p, q, d, z} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [hpq, hpd, hpz]),
        card_insert_of_notMem (by simp [hqd, hqz]), card_pair hdz]
  have ht1 : ({p, q, c} : Finset ℝ²) ∈ Q.powersetCard 3 := by
    refine mem_powersetCard.mpr ⟨?_, card3pq⟩
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hpQ
    · exact hqQ
    · exact hcQ
  have ht2 : ({p, q, d} : Finset ℝ²) ∈ Q.powersetCard 3 := by
    refine mem_powersetCard.mpr ⟨?_, card3pq2⟩
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hpQ
    · exact hqQ
    · exact hdQ
  obtain ⟨o₁, ho₁⟩ := hQr _ ht1
  obtain ⟨o₂, ho₂⟩ := hQr _ ht2
  intro hcon
  obtain ⟨o₃, ho₃⟩ := hcon
  have hcore := concyclic_four_of_three_equal_circumradius_shared_edge
    (A := p) (B := q) (C := c) (D := d) (E := z) (O₁ := o₁) (O₂ := o₂) (O₃ := o₃) hpq
    ((dist_comm o₁ p).trans (ho₁ p (by simp)))
    ((dist_comm o₁ q).trans (ho₁ q (by simp)))
    ((dist_comm o₁ c).trans (ho₁ c (by simp)))
    ((dist_comm o₂ p).trans (ho₂ p (by simp)))
    ((dist_comm o₂ q).trans (ho₂ q (by simp)))
    ((dist_comm o₂ d).trans (ho₂ d (by simp)))
    ((dist_comm o₃ p).trans (ho₃ p (by simp)))
    ((dist_comm o₃ q).trans (ho₃ q (by simp)))
    ((dist_comm o₃ z).trans (ho₃ z (by simp)))
  rcases hcore with ⟨o, ha, hb, hc0, hd0⟩ | ⟨o, ha, hb, hc0, hz0⟩ | ⟨o, ha, hb, hd0, hz0⟩
  · exact four_concyclic_false hNF (hQX hpQ) (hQX hqQ) (hQX hcQ) (hQX hdQ) card4pqcd
      ((dist_comm p o).trans ha) ((dist_comm q o).trans hb)
      ((dist_comm c o).trans hc0) ((dist_comm d o).trans hd0)
  · exact four_concyclic_false hNF (hQX hpQ) (hQX hqQ) (hQX hcQ) hzX card4pqcz
      ((dist_comm p o).trans ha) ((dist_comm q o).trans hb)
      ((dist_comm c o).trans hc0) ((dist_comm z o).trans hz0)
  · exact four_concyclic_false hNF (hQX hpQ) (hQX hqQ) (hQX hdQ) hzX card4pqdz
      ((dist_comm p o).trans ha) ((dist_comm q o).trans hb)
      ((dist_comm d o).trans hd0) ((dist_comm z o).trans hz0)

/-- The clause-shaped form: the whole non-extendability hypothesis of the saturated-local-data
clause (and of H1's second conjunct in PR #307452) follows from monochromaticity + general
position alone. -/
lemma nonextendable_automatic_clause {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {Q : Finset ℝ²} (hQX : Q ⊆ X) (hQ4 : Q.card = 4) {r : ℝ}
    (hQr : ∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) :
    ∀ B ∈ Q.powersetCard 2, ∀ z ∈ X \ Q, ¬OnCircleOfRadius (insert z B) r := by
  intro B hB z hz
  obtain ⟨hzX, hzQ⟩ := mem_sdiff.mp hz
  exact nonextendable_automatic hNF hQX hQ4 hQr hB hzX hzQ

end OMA.NonextendPreStage
