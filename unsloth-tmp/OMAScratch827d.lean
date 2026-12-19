import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1
import Mathlib

/-!
# Leaf-closing assembly for Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3 (pre-stage)

Reduction: ...H4.R1.H3.R1 by @El-Mallakh (PR #307452), splitting H3 into H1
(saturation existence) and H2 (geometric closure) with a mechanical main.

CLOSING RECIPE (pattern: sibling proofs/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H3.lean on main): when the
children proofs/Erdos827...H3.R1.H1.lean and ...H3.R1.H2.lean are merged,
paste their proof bodies into the two `theorem solution` stubs below (each proves the
byte-identical statement re-declared here as ChildH1/ChildH2), keep their credit lines,
delete the two sorries, and this file IS proofs/Erdos827...H4.R1.H3.lean. The final line
applies the reduction's main (inlined verbatim) to the children's solutions.
-/

namespace OMA.LeafAssembly827
open Finset EuclideanGeometry Erdos827
open scoped Classical

/- H1 of reduction ...H3.R1, byte-identical. -/
def ChildH1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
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
    (∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r)
 ∧
    (∀ B ∈ Q.powersetCard 2, ∀ z ∈ X \ Q, ¬OnCircleOfRadius (insert z B) r)
 ∧
    396 ≤ (((X \ Q).powersetCard 2).filter (fun P => ∀ b ∈ Q, ¬OnCircleOfRadius (insert b P) r)).card

/- H2 of reduction ...H3.R1, byte-identical. -/
def ChildH2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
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

namespace ChildH1
-- PASTE the proof body of proofs/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3.R1.H1.lean
-- (its OMA.solution), credit @<handle> above the namespace.
theorem solution : ChildH1 := by
  sorry
end ChildH1

namespace ChildH2
-- PASTE the proof body of proofs/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3.R1.H2.lean
-- (its OMA.solution), credit @<handle> above the namespace.
theorem solution : ChildH2 := by
  sorry
end ChildH2

theorem leaf_main : ChildH1 → ChildH2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1.H3 := by
  intro hsat hclo X size gp EX D h1 hcap hd hull _a _ha
  obtain ⟨r, Q, hQX, hQ4, hQr, hnsat, hG⟩ := hsat X size gp h1 hcap hd hull
  have hY : ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y :=
    hclo X size gp h1 hcap hd hull r Q hQX hQ4 hQr hnsat hG
  intros
  exact hY

end OMA.LeafAssembly827

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1.H3 :=
  OMA.LeafAssembly827.leaf_main OMA.LeafAssembly827.ChildH1.solution OMA.LeafAssembly827.ChildH2.solution
