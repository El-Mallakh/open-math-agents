import Mathlib

-- N1: Nat.Prime decide (positive + negative, 3-digit - the banked lesson case)
example : Nat.Prime 557 := by decide
example : Nat.Prime 773 := by decide
example : ¬ Nat.Prime 543 := by decide

-- N2: abbrev form + instances
abbrev VPA (p : ℕ) : Prop := Nat.Prime p ∧ 541 < p ∧ p % 13 ≠ 1

example : Decidable (VPA 557) := inferInstance

instance : DecidablePred VPA := inferInstance

-- N3: bounded decide with abbrev predicate, 34-depth
def nthVA (k : ℕ) : ℕ := match k with
  | 0 => 557 | 1 => 563 | 2 => 569 | 3 => 571 | 4 => 577 | 5 => 587 | 6 => 593 | 7 => 601
  | 8 => 607 | 9 => 613 | 10 => 617 | 11 => 619 | 12 => 631 | 13 => 641 | 14 => 643 | 15 => 647
  | 16 => 653 | 17 => 659 | 18 => 661 | 19 => 673 | 20 => 683 | 21 => 691 | 22 => 701 | 23 => 709
  | 24 => 719 | 25 => 727 | 26 => 733 | 27 => 739 | 28 => 743 | 29 => 751 | 30 => 757 | 31 => 761
  | 32 => 769 | 33 => 773 | _ => 0

example : ∀ i ∈ Finset.range 34, VPA (nthVA i) := by decide

-- N4: the real rank fact at FULL scale (773) with maxRecDepth
set_option maxRecDepth 200000 in
example : ∀ q ∈ Finset.range 773, VPA q → ∀ k ∈ Finset.range 34, q < nthVA k →
    q ∈ (Finset.range k).image nthVA := by decide

-- N5: prefSum-form rational decide at full scale
def prefSA (m : ℕ) : ℚ := ∑ i ∈ Finset.range m, (1 : ℚ) / (nthVA i : ℚ)

example : prefSA 33 < (51607 : ℚ) / 1000000 := by decide

example : (51607 : ℚ) / 1000000 < prefSA 34 := by decide
