import Mathlib
open BigOperators
#check fun n : Nat => ∑ k in Finset.range n, (k : ℚ)
