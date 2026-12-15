import Mathlib
open Nat
#check @Nat.primeFactors_mul
#check @Nat.primeFactors_prime
#check @Nat.minFac_prime
#check @Squarefree
#check @Nat.squarefree_iff_primeFactors
example (n : ℕ) (h : Squarefree n) : True := by trivial
#check @Finset.max'_mem
#check @Finset.card_union_of_disjoint
#check @Finset.filter_union
