import Mathlib
namespace Dbg2
-- baseline: does the scalar version work?
example (a t : Nat) : (a : ℚ) + (t : ℚ) = ((a + t : ℕ) : ℚ) := by push_cast; ring
-- variant A: full induction, push_cast closer
example (l : List Nat) : (l.map (Nat.cast (R := ℚ))).sum = (l.sum : ℚ) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    push_cast
    ring
-- variant B: reversed statement, norm_cast
example (l : List Nat) : (l.sum : ℚ) = (l.map (Nat.cast (R := ℚ))).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    norm_cast
end Dbg2
