import Mathlib
example : DecidableEq (Σ n : ℕ, Fin n → commutator (FreeGroup (Fin n))) := inferInstance
