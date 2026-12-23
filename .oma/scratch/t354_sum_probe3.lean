import Mathlib
open Finset
example : (({1, 2} : Finset ╔).sum (fun T => T)) = 3 := by decide
