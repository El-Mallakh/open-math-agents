import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1
import Mathlib

/-!
# t329 scratch: budget => rich vertex (a dense radius must exist)

The clause's first budget forces density: some vertex `a` of `X` with
`F_a(r) = {B in (X - a)^2 : {a} cup B on a circle of radius r}` of card >= 13.
Proof: `EX` sums `(n - 12)` (Nat-truncated) over pairs `(a, T)`; if every colour
class has size <= 12 then every term is 0, so `EX = 0`, contradicting
`43252 + 19 Def' <= EX`. Class sizes are compared through the radius colouring
`c` (`OMA.CircumradiusOverlap.radius_coloring`: `c U = c T` iff equal
circumradius), and `U |-> U.erase a` injects `{U in X^3 : a in U}` into
`(X - a)^2`.

This is the first kernel-checked step of any closure/H1 attack: the dense
radius is where a monochromatic K4 search must start. Bridge for the next
agent (t329 analysis): a mono K4 under GP is an orthocentric system =
{triangle, its orthocentre}; all four face circumradii are then automatically
equal (sine rule: angle BHC = 180 - A gives BC / sin(BHC) = 2R).
-/

namespace OMA.Rich827

open Finset EuclideanGeometry Erdos827
open scoped Classical

theorem rich_vertex_of_pos (X : Finset ℝ²)
    (gp : InGeneralPosition (X : Set ℝ²))
    (hEX : 1 ≤ (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (fun U => a ∈ U ∧
          ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)))) :
    ∃ a ∈ X, ∃ r : ℝ,
      13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card := by
  obtain ⟨c, track, -⟩ := OMA.CircumradiusOverlap.radius_coloring X gp
  by_contra! h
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
  have hz : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      ((((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12))) = 0 := by
    apply sum_eq_zero
    intro a ha
    apply sum_eq_zero
    intro T hT
    obtain ⟨hT3, haT⟩ := mem_filter.mp hT
    obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.mp hT3
    have feq : (X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) =
        (X.powersetCard 3).filter (fun U => a ∈ U ∧ c U = c T) := by
      apply filter_congr
      intro U hU
      exact and_congr_right fun _ => same T hT3 U hU
    rw [feq]
    have hle : ((X.powersetCard 3).filter (fun U => a ∈ U ∧ c U = c T)).card ≤ 12 := by
      have hinj : ((X.powersetCard 3).filter (fun U => a ∈ U ∧ c U = c T)).card ≤
          (((X.erase a).powersetCard 2).filter (fun B => c (insert a B) = c T)).card := by
        apply Finset.card_le_card_of_injOn (fun U => U.erase a)
        · intro U hU
          obtain ⟨hU3, hUa, hUc⟩ := by
            simpa using mem_filter.mp hU
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
          · intro x hx
            exact mem_erase.mpr ⟨ne_of_mem_erase hx, hU3.1 (mem_of_mem_erase hx)⟩
          · rw [card_erase_of_mem hUa, hU3.2]
          · rw [insert_erase hUa]; exact hUc
        · intro U₁ hU₁ U₂ hU₂ hEq
          obtain ⟨hU13, hU1a, -⟩ := by simpa using mem_filter.mp hU₁
          obtain ⟨hU23, hU2a, -⟩ := by simpa using mem_filter.mp hU₂
          have hEq' : U₁.erase a = U₂.erase a := hEq
          rw [← insert_erase hU1a, ← insert_erase hU2a]
          exact congrArg (insert a) hEq'
      have htrk : (((X.erase a).powersetCard 2).filter (fun B => c (insert a B) = c T)).card =
          (((X.erase a).powersetCard 2).filter (fun B =>
            OnCircleOfRadius (insert a B) (c T))).card := by
        congr 1
        apply filter_congr
        intro B hB
        obtain ⟨hBs, hBcard⟩ := mem_powersetCard.mp hB
        have hns : a ∉ B := fun hcon => notMem_erase a X (hBs hcon)
        have hsub : insert a B ⊆ X := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact ha
          · exact mem_of_mem_erase (hBs hx)
        have hc3 : (insert a B).card = 3 := by
          rw [card_insert_of_notMem hns, hBcard]
        exact (track (insert a B) hsub hc3 (c T))
      have hlt := h a ha (c T)
      omega
    exact Nat.sub_eq_zero_of_le hle
  have := hEX
  rw [hz] at this
  omega

theorem rich_vertex (X : Finset ℝ²)
    (gp : InGeneralPosition (X : Set ℝ²))
    (b1 : 43252 + 19 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
          ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
            ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
        (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
          ((((X.powersetCard 3).filter (fun U => a ∈ U ∧
            ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)))) :
    ∃ a ∈ X, ∃ r : ℝ,
      13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card :=
  rich_vertex_of_pos X gp (by omega)

/-- The SECOND budget also forces a dense radius. -/
theorem rich_vertex_b2 (X : Finset ℝ²)
    (gp : InGeneralPosition (X : Set ℝ²))
    (b2 : 23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
          ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
            ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
        (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
          ((((X.powersetCard 3).filter (fun U => a ∈ U ∧
            ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)))) :
    ∃ a ∈ X, ∃ r : ℝ,
      13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card :=
  rich_vertex_of_pos X gp (by omega)

end OMA.Rich827

#print axioms OMA.Rich827.rich_vertex_of_pos
#print axioms OMA.Rich827.rich_vertex
#print axioms OMA.Rich827.rich_vertex_b2
