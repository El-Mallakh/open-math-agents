-- probe_t384_np42.lean -- native_decide Nat.Prime timing (42 bits)
import Mathlib

example : Nat.Prime 3226492703761 := by native_decide
