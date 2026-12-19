import Mathlib
open Finset
open scoped BigOperators
example : (∑ T in ({1, 2} : Finset ╔), T) = 3 := by decide
example : (∑ T in ({1, 2} : Finset ╔), T) = (∑ T in ({1, 2} : Finset ╔), T) := rfl
