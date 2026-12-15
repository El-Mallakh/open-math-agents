import Mathlib

abbrev ValidPrimeX (p : ℕ) : Prop := Nat.Prime p ∧ 541 < p ∧ p % 13 ≠ 1
instance : DecidablePred ValidPrimeX := inferInstance
def nthVC (k : ℕ) : ℕ := [557, 563, 569, 571, 577, 587, 593, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773].getD k 0
def chainC : ℕ → ℚ
  | 0 => 0
  | k + 1 => chainC k + (1 : ℚ) / (nthVC k : ℚ)
theorem chainC_succ (k : ℕ) : chainC (k + 1) = chainC k + (1 : ℚ) / (nthVC k : ℚ) := rfl
def validListC : List ℕ := [557, 563, 569, 571, 577, 587, 593, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769]
theorem nthVC_pos_bdd : ∀ i ∈ Finset.range 34, 0 < nthVC i := by decide

-- fixed index tests
example : nthVC 4 = 577 := by rfl
example : nthVC 5 = 587 := by rfl
example : nthVC 33 = 773 := by rfl

-- fixed chain_mono (bounded key)
theorem chainC_mono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 33) : chainC a ≤ chainC b := by
  have key : ∀ d : ℕ, ∀ hd : d ≤ 33 - a, chainC a ≤ chainC (a + d) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      have hd' : d ≤ 33 - a := by omega
      have h1 : a + (d + 1) = (a + d) + 1 := by omega
      rw [h1, chainC_succ]
      have hpos : 0 ≤ (1 : ℚ) / (nthVC (a + d) : ℚ) := by
        have hlt : a + d < 34 := by omega
        have hnth : 0 < nthVC (a + d) := nthVC_pos_bdd (a + d) (Finset.mem_range.mpr hlt)
        exact le_of_lt (one_div_pos.mpr (by exact_mod_cast hnth))
      exact le_trans (ih hd') (le_add_of_nonneg_right hpos)
  obtain ⟨d, hd⟩ := Nat.le.dest hab
  have hdle : d ≤ 33 - a := by omega
  have hres := key d hdle
  rwa [← hd] at hres

example : chainC 5 ≤ chainC 30 := chainC_mono 5 30 (by norm_num) (by norm_num)
example : chainC 0 ≤ chainC 33 := chainC_mono 0 33 (by norm_num) (by norm_num)

-- bridge WITHOUT the mod branch: does it close 547/599?
theorem bridgeNoMod (q : ℕ) (hq : ValidPrimeX q) (h : q ∈ Finset.range 773) : q ∈ validListC := by
  have hq773 : q < 773 := Finset.mem_range.mp h
  interval_cases q
  all_goals first
    | decide
    | (exfalso; omega)
    | (exfalso; exact absurd hq.1 (by norm_num))
