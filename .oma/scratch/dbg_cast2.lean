import Mathlib

set_option maxRecDepth 400000

namespace OMA.ProbeT51X

-- V1: exact probe pattern 4 (maxRecDepth + nested namespace replica)
example (l : List Nat) : (l.map (Nat.cast (R := ℚ))).sum = (l.sum : ℚ) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    push_cast
    ring

-- V2: explicit Nat.cast_add closer (no push_cast at all)
example (l : List Nat) : (l.map (Nat.cast (R := ℚ))).sum = (l.sum : ℚ) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, Nat.cast_add (R := ℚ)]

end OMA.ProbeT51X
