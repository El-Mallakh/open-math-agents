import FormalConjectures.ErdosProblems.«827»
open Erdos827 EuclideanGeometry
open scoped EuclideanGeometry
-- coercion defeq: a ∈ (X : Set) vs a ∈ X  (beta-defeq?)
example (X : Finset ℝ²) (a : ℝ²) (ha : a ∈ X) : a ∈ (X : Set ℝ²) := ha
-- type_of% elaboration check
example : type_of% @Erdos827.erdos_827.variants.n_five_le := by
  refine Erdos827.n_le ?_
  intro X hX hgp
  sorry
