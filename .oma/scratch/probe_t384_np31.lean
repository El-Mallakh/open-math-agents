-- probe_t384_np31.lean -- native_decide Nat.Prime timing (31 bits)
import Mathlib

example : Nat.Prime 2147483647 := by native_decide
