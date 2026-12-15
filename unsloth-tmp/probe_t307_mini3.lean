import Mathlib

-- t307 mini3: v3 design validation (abbrev + chain + norm_num + list-membership rank facts)

abbrev ValidPrimeX (p : ℕ) : Prop := Nat.Prime p ∧ 541 < p ∧ p % 13 ≠ 1

instance : DecidablePred ValidPrimeX := inferInstance

def nthVB (k : ℕ) : ℕ := match k with
  | 0 => 557
  | 1 => 563
  | 2 => 569
  | 3 => 571
  | 4 => 577
  | 5 => 587
  | 6 => 593
  | 7 => 601
  | 8 => 607
  | 9 => 613
  | 10 => 617
  | 11 => 619
  | 12 => 631
  | 13 => 641
  | 14 => 643
  | 15 => 647
  | 16 => 653
  | 17 => 659
  | 18 => 661
  | 19 => 673
  | 20 => 683
  | 21 => 691
  | 22 => 701
  | 23 => 709
  | 24 => 719
  | 25 => 727
  | 26 => 733
  | 27 => 739
  | 28 => 743
  | 29 => 751
  | 30 => 757
  | 31 => 761
  | 32 => 769
  | 33 => 773
  | _ => 0

def chainB : ℕ → ℚ
  | 0 => 0
  | k + 1 => chainB k + (1 : ℚ) / (nthVB k : ℚ)

theorem chainB_succ (k : ℕ) : chainB (k + 1) = chainB k + (1 : ℚ) / (nthVB k : ℚ) := rfl

example : chainB 2 = (1:ℚ)/557 + 1/563 := by norm_num [chainB]

example : chainB 33 < (51607 : ℚ) / 1000000 := by norm_num [chainB]

example : (51607 : ℚ) / 1000000 < chainB 34 := by norm_num [chainB]

example : chainB 33 = (46695532492170885947776025892973326015981465871793935293549538514455870635376886409323561913 : ℚ) / (924289736007106418205510654188064743316812219768540867012992905885137760471625607592692872637 : ℚ) := by norm_num [chainB]

example : chainB 34 = (37019936352455201255836378669456445753670485338665252848926786177559525761617958801999806231386 : ℚ) / (714475965933493261272859735687374046583895845881082090201043516249211488844566594669151590548401 : ℚ) := by norm_num [chainB]

def validListB : List ℕ := [557, 563, 569, 571, 577, 587, 593, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769]

-- mod/primality refutation tactics
example : 547 % 13 = 1 := by decide
example : ¬ Nat.Prime 543 := by norm_num

-- interval_cases bridge shape (small scale): valid prime < 600 is in list or = 599
example (q : ℕ) (hq : ValidPrimeX q) (h : q ∈ Finset.range 600) :
    q ∈ validListB ∨ q = 599 := by
  have hq600 : q < 600 := Finset.mem_range.mp h
  interval_cases q
  all_goals first
    | decide
    | (exfalso; omega)
    | (exfalso; exact hq.2.2 (by decide))
    | (exfalso; exact absurd hq.1 (by norm_num))

-- nthV_valid shape (interval_cases + norm_num triple)
example : ∀ i ∈ Finset.range 34, ValidPrimeX (nthVB i) := by
  intro i hi
  have hil : i < 34 := Finset.mem_range.mp hi
  interval_cases i
  all_goals exact ⟨by norm_num, by norm_num, by norm_num⟩

-- rank fact v2 at FULL scale: list-membership hypothesis, no primality inside
theorem nthVB_le_773 : ∀ k ∈ Finset.range 34, nthVB k ≤ 773 := by decide

set_option maxRecDepth 200000 in
example : ∀ q ∈ Finset.range 773, q ∈ validListB → ∀ k ∈ Finset.range 34, q < nthVB k →
    q ∈ (Finset.range k).image nthVB := by decide

-- chain_mono (the shape used by the punchline)
theorem chainB_mono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 33) : chainB a ≤ chainB b := by
  have key : ∀ d : ℕ, chainB a ≤ chainB (a + d) := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have h1 : a + (d + 1) = (a + d) + 1 := by omega
      rw [h1, chainB_succ]
      have hpos : 0 ≤ (1 : ℚ) / (nthVB (a + d) : ℚ) := by
        have hlt : a + d < 34 := by omega
        have hnth : 0 < nthVB (a + d) := by
          have : ∀ i ∈ Finset.range 34, 0 < nthVB i := by decide
          exact this (a + d) (Finset.mem_range.mpr hlt)
        exact le_of_lt (one_div_pos.mpr (by exact_mod_cast hnth))
      exact le_trans ih (le_add_of_nonneg_right hpos)
  obtain ⟨d, hd⟩ := Nat.le.dest hab
  rw [← hd]
  exact key d

example : chainB 5 ≤ chainB 30 := chainB_mono 5 30 (by norm_num) (by norm_num)
