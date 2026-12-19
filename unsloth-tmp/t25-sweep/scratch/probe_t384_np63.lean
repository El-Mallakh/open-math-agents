-- probe_t384_np63.lean -- native_decide Nat.Prime timing (63 bits)
import Mathlib

example : Nat.Prime 4928216197116433853 := by native_decide
