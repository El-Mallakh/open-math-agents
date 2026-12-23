import Mathlib

#check @List.filter
example (l : List ℕ) : l.filter Nat.Prime = l.filter (fun x => decide (Nat.Prime x)) := rfl
example (x : ℕ) (l : List ℕ) (hpx : Nat.Prime x) (h : x ∈ l) :
    x ∈ l.filter Nat.Prime := by
  simp only [List.mem_filter]
  exact ⟨h, hpx⟩
#check @List.mem_filter
example (c : Prop) [Decidable c] (a b : ℕ) (hc : c) : (if c then a else b) = a := if_pos hc
example (c : Prop) [Decidable c] (a b : ℕ) (hc : ¬c) : (if c then a else b) = b := if_neg hc
