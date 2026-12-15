import Mathlib
open Nat
#check @Finset.filter_singleton
#check @Finset.card_singleton
#check @Finset.card_empty
#check @Nat.mul_div_cancel'
#check @Nat.div_mul_cancel
#check @Finset.disjoint_left
#check @Nat.mod_mod
#check @Nat.mul_mod
#check @Nat.Prime.eq_two_or_odd
#check @Finset.mem_singleton
example (r : ℕ) (hr : r = 3) : (({r} : Finset ℕ).filter (fun q => q % 4 = 3)).card = 1 := by
  rw [hr]
  decide
