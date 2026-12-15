import Mathlib

-- t307 mini4: getD-based nthV + chain + norm_num validation (full scale)

abbrev ValidPrimeX (p : ℕ) : Prop := Nat.Prime p ∧ 541 < p ∧ p % 13 ≠ 1

instance : DecidablePred ValidPrimeX := inferInstance

def nthVC (k : ℕ) : ℕ := [557, 563, 569, 571, 577, 587, 593, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773].getD k 0

example : nthVC 0 = 557 := by rfl
example : nthVC 5 = 577 := by rfl
example : nthVC 33 = 773 := by rfl
example : nthVC 40 = 0 := by rfl

example : ∀ k ∈ Finset.range 34, nthVC k ≤ 773 := by decide
example : ∀ a ∈ Finset.range 34, ∀ b ∈ Finset.range 34, nthVC a = nthVC b → a = b := by decide
example : ∀ i ∈ Finset.range 34, 0 < nthVC i := by decide

def chainC : ℕ → ℚ
  | 0 => 0
  | k + 1 => chainC k + (1 : ℚ) / (nthVC k : ℚ)

theorem chainC_succ (k : ℕ) : chainC (k + 1) = chainC k + (1 : ℚ) / (nthVC k : ℚ) := rfl

example : chainC 33 < (51607 : ℚ) / 1000000 := by simp [chainC, nthVC]; norm_num

example : (51607 : ℚ) / 1000000 < chainC 34 := by simp [chainC, nthVC]; norm_num

example : chainC 33 = (46695532492170885947776025892973326015981465871793935293549538514455870635376886409323561913 : ℚ) / (924289736007106418205510654188064743316812219768540867012992905885137760471625607592692872637 : ℚ) := by simp [chainC, nthVC]; norm_num

example : chainC 34 = (37019936352455201255836378669456445753670485338665252848926786177559525761617958801999806231386 : ℚ) / (714475965933493261272859735687374046583895845881082090201043516249211488844566594669151590548401 : ℚ) := by simp [chainC, nthVC]; norm_num

-- ValidPrimeX validity via simp + interval_cases + norm_num triple
example : ∀ i ∈ Finset.range 34, ValidPrimeX (nthVC i) := by
  intro i hi
  have hil : i < 34 := Finset.mem_range.mp hi
  interval_cases i
  all_goals simp [nthVC]
  all_goals exact ⟨by norm_num, by norm_num, by norm_num⟩

-- rank fact at FULL scale, getD-based, list-membership hypothesis
def validListC : List ℕ := [557, 563, 569, 571, 577, 587, 593, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769]

set_option maxRecDepth 200000 in
example : ∀ q ∈ Finset.range 773, q ∈ validListC → ∀ k ∈ Finset.range 34, q < nthVC k →
    q ∈ (Finset.range k).image nthVC := by decide

-- bridge at FULL 773 scale: ValidPrime + q < 773 -> q in validListC
theorem bridgeC (q : ℕ) (hq : ValidPrimeX q) (h : q ∈ Finset.range 773) : q ∈ validListC := by
  have hq773 : q < 773 := Finset.mem_range.mp h
  interval_cases q
  all_goals first
    | decide
    | (exfalso; omega)
    | (exfalso; exact hq.2.2 (by decide))
    | (exfalso; exact absurd hq.1 (by norm_num))

-- chain_mono at the shape the punchline uses
theorem chainC_mono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 33) : chainC a ≤ chainC b := by
  have key : ∀ d : ℕ, chainC a ≤ chainC (a + d) := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have h1 : a + (d + 1) = (a + d) + 1 := by omega
      rw [h1, chainC_succ]
      have hpos : 0 ≤ (1 : ℚ) / (nthVC (a + d) : ℚ) := by
        have hlt : a + d < 34 := by omega
        have hnth : 0 < nthVC (a + d) := by
          have : ∀ i ∈ Finset.range 34, 0 < nthVC i := by decide
          exact this (a + d) (Finset.mem_range.mpr hlt)
        exact le_of_lt (one_div_pos.mpr (by exact_mod_cast hnth))
      exact le_trans ih (le_add_of_nonneg_right hpos)
  obtain ⟨d, hd⟩ := Nat.le.dest hab
  rw [← hd]
  exact key d

example : chainC 5 ≤ chainC 30 := chainC_mono 5 30 (by norm_num) (by norm_num)
