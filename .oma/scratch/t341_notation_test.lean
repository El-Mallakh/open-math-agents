import Mathlib
open Finset
open scoped BigOperators
#check fun (s : Finset Nat) => ∑ x in s, x
#check fun (s : Finset Nat) => ∑ x ∈ s, x
