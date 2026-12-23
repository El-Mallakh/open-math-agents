-- probe_t384_np65.lean -- native_decide Nat.Prime timing (75 bits)
import Mathlib

example : Nat.Prime 28561981528004408409187 := by native_decide
