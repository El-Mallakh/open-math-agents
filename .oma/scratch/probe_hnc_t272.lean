import FormalConjectures.ErdosProblems.«827»

open Erdos827 EuclideanGeometry Finset
open scoped EuclideanGeometry

namespace Probe272

lemma four_ncard (a b c d : ℝ²) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Set ℝ²).ncard = 4 := by
  classical
  have hco : ({a, b, c, d} : Set ℝ²) = (({a, b, c, d} : Finset ℝ²) : Set ℝ²) := by ext; simp
  rw [hco, Set.ncard_coe_finset]
  have h1 : ({d} : Finset ℝ²).card = 1 := by simp
  have h2 : ({c, d} : Finset ℝ²).card = 2 := by
    have : ({c, d} : Finset ℝ²) = insert c ({d} : Finset ℝ²) := rfl
    rw [this, Finset.card_insert_of_notMem (by simp [hcd]), h1]
  have h3 : ({b, c, d} : Finset ℝ²).card = 3 := by
    have : ({b, c, d} : Finset ℝ²) = insert b ({c, d} : Finset ℝ²) := rfl
    rw [this, Finset.card_insert_of_notMem (by simp [hbc, hbd]), h2]
  have : ({a, b, c, d} : Finset ℝ²) = insert a ({b, c, d} : Finset ℝ²) := rfl
  rw [this, Finset.card_insert_of_notMem (by simp [hab, hac, had]), h3]

lemma hnc_bridge (X : Finset ℝ²)
    (hnf : NoFourConcyclic (X : Set ℝ²)) :
    ∀ (a b c d : ℝ²), a ∈ (X : Set ℝ²) → b ∈ (X : Set ℝ²) → c ∈ (X : Set ℝ²) → d ∈ (X : Set ℝ²) →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ ∃ O, dist O a = dist O b ∧ dist O b = dist O c ∧ dist O c = dist O d := by
  intro a b c d ha hb hc hd hab hac had hbc hbd hcd hex
  rcases hex with ⟨O, hOab, hObc, hOcd⟩
  have hsub : ({a, b, c, d} : Set ℝ²) ⊆ (X : Set ℝ²) := by
    intro p hp
    have hp' : p = a ∨ p = b ∨ p = c ∨ p = d := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp; exact hp
    rcases hp' with (rfl | rfl | rfl | rfl) <;> assumption
  have hcos : Cospherical ({a, b, c, d} : Set ℝ²) := by
    refine ⟨O, dist O a, ?_⟩
    intro p hp
    have hp' : p = a ∨ p = b ∨ p = c ∨ p = d := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp; exact hp
    rcases hp' with (hpa | hpb | hpc | hpd)
    · rw [hpa]; exact dist_comm a O
    · rw [hpb]; exact (dist_comm b O).trans hOab.symm
    · rw [hpc]; exact (dist_comm c O).trans (hObc.symm.trans hOab.symm)
    · rw [hpd]; exact (dist_comm d O).trans (hOcd.symm.trans (hObc.symm.trans hOab.symm))
  exact hnf ({a, b, c, d} : Set ℝ²) hsub (four_ncard a b c d hab hac had hbc hbd hcd) hcos

-- n_le route sanity (k=5,m=37) with a dummy forall
example (hforall : ∀ X : Finset ℝ², X.card = 37 → InGeneralPosition (X : Set ℝ²) →
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) : Erdos827.n 5 ≤ 37 :=
  Erdos827.n_le hforall

end Probe272
