import Mathlib
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
#check fun (S2 : Finset (α × β)) (b : α) => #{p ∈ S2 | p.1 = b}
example (S2 : Finset (α × β)) (b : α) : #{p ∈ S2 | p.1 = b} = (S2.filter (fun p => p.1 = b)).card := by rfl
