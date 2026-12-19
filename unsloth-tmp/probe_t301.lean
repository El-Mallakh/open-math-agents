import Mathlib
#check @commutator
#check @FiniteGrp
#check @Subgroup.commutator
example : DecidableEq (Σ n : ℕ, Fin n → Nat) := inferInstance
#check @FreeGroup.of

