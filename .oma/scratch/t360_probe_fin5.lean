import Mathlib
open Finset
theorem p1 : ({0, 1, 2} : Finset (Fin 5)) ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3 := by decide
theorem p2 : (({0,1,2} : Finset (Fin 5)) ∩ {0,1,3}).card ≠ 0 := by decide
theorem p3 : ({ {0,1,2}, {0,1,3} } : Finset (Finset (Fin 5))).card = 2 := by decide
theorem p4 : ({0,1,2} : Finset (Fin 5)) ⊆ (Finset.univ : Finset (Fin 5)) := by decide
#print axioms p1
#print axioms p2
#print axioms p3
#print axioms p4
