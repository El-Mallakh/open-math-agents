import Mathlib

-- t307 probe: pattern validation for census_bridge_t307.lean (pin: Mathlib v4.33.1).
-- Same definitions + theorems as the leaf (minus audit literals), plus the
-- component-level examples below.

def ValidPrime (p : ℕ) : Prop := Nat.Prime p ∧ 541 < p ∧ p % 13 ≠ 1

instance : DecidablePred ValidPrime := fun _ => inferInstance

/-- The (k+1)-th valid L-prime, 0-indexed; 0 for k >= 34 (never used there). -/
def nthV (k : ℕ) : ℕ :=
  match k with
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

/-- The bottom-34 valid L-primes as a Finset (557 ... 773). -/
def validBottom34 : Finset ℕ := (Finset.range 34).image nthV

/-- Prefix mass of the first m valid L-primes over Q. -/
def prefSum (m : ℕ) : ℚ := ∑ i in Finset.range m, (1 : ℚ) / (nthV i : ℚ)

-- Primality via minFac: cheap shallow kernel evaluation + short-circuit decides.
theorem nthV_minfac : ∀ i ∈ Finset.range 34, 2 ≤ nthV i ∧ (nthV i).minFac = nthV i := by decide

theorem nthV_conds : ∀ i ∈ Finset.range 34, 541 < nthV i ∧ nthV i % 13 ≠ 1 := by decide

theorem nthV_valid : ∀ i ∈ Finset.range 34, ValidPrime (nthV i) := by
  intro i hi
  have hc := nthV_conds i hi
  have hm := nthV_minfac i hi
  exact ⟨Nat.prime_def_minFac.mpr hm, hc.1, hc.2⟩

theorem nthV_le_773 : ∀ k ∈ Finset.range 34, nthV k ≤ 773 := by decide

theorem rank_membership_bdd :
    ∀ q ∈ Finset.range 773, (2 ≤ q ∧ q.minFac = q) → 541 < q → q % 13 ≠ 1 →
      ∀ k ∈ Finset.range 34, q < nthV k → q ∈ (Finset.range k).image nthV := by decide

theorem rank_membership (q k : ℕ) (hq : ValidPrime q) (hk : k < 34) (hlt : q < nthV k) :
    q ∈ (Finset.range k).image nthV := by
  have hle : nthV k ≤ 773 := nthV_le_773 k (Finset.mem_range.mpr hk)
  have hq773 : q ∈ Finset.range 773 := Finset.mem_range.mpr (by omega)
  have hpm : 2 ≤ q ∧ q.minFac = q := Nat.prime_def_minFac.mp hq.1
  exact rank_membership_bdd q hq773 hpm hq.2.1 hq.2.2 k (Finset.mem_range.mpr hk) hlt

theorem nthV_injOn_bdd : ∀ a ∈ Finset.range 34, ∀ b ∈ Finset.range 34, nthV a = nthV b → a = b := by decide

theorem prefSum33_lt_bound : prefSum 33 < (51607 : ℚ) / 1000000 := by decide

theorem prefSum34_gt_bound : (51607 : ℚ) / 1000000 < prefSum 34 := by decide

theorem prefSum_mono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 34) : prefSum a ≤ prefSum b := by
  simp only [prefSum]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset.mpr hab)
  intro i hi _
  have hi34 : i < 34 := by
    have := Finset.mem_range.mp hi
    omega
  have hv := nthV_valid i (Finset.mem_range.mpr hi34)
  have hpos' : 0 < (nthV i : ℚ) := by
    exact_mod_cast (by have := hv.2.1; omega : 0 < nthV i)
  exact le_of_lt (one_div_pos.mpr hpos')

theorem sum_le_prefSum_33 (L : Finset ℕ) (hL : ∀ q ∈ L, ValidPrime q) (hcard : L.card ≤ 33) :
    ∑ q in L, (1 : ℚ) / (q : ℚ) ≤ prefSum 33 := by
  have key : ∀ k : ℕ, k ≤ 33 → ∀ s : Finset ℕ, s.card = k → (∀ q ∈ s, ValidPrime q) →
      ∑ q in s, (1 : ℚ) / (q : ℚ) ≤ prefSum k := by
    intro k
    induction k with
    | zero =>
      intro _ s hs _
      have : s = ∅ := Finset.card_eq_zero.mp hs
      subst this
      simp [prefSum]
    | succ k ih =>
      intro hk33 s hs hsL
      have hpos : 0 < s.card := by omega
      have hne : s.Nonempty := Finset.card_pos.mp hpos
      have hMmem : s.max' hne ∈ s := Finset.max'_mem _ hne
      have hsCard : (s.erase (s.max' hne)).card = k := by
        rw [Finset.card_erase_of_mem hMmem, hs]
        omega
      have hsum : ∑ q in s, (1 : ℚ) / (q : ℚ)
          = (1 : ℚ) / (s.max' hne : ℚ) + ∑ q in s.erase (s.max' hne), (1 : ℚ) / (q : ℚ) := by
        rw [← Finset.insert_erase hMmem, Finset.sum_insert (Finset.not_mem_erase _ s)]
      have hIH : ∑ q in s.erase (s.max' hne), (1 : ℚ) / (q : ℚ) ≤ prefSum k :=
        ih (by omega) _ hsCard (fun q hq => hsL q (Finset.mem_of_mem_erase hq))
      have hnthv : ValidPrime (nthV k) := nthV_valid k (Finset.mem_range.mpr (by omega))
      have hnthk : nthV k ≤ s.max' hne := by
        by_contra hcon
        push_neg at hcon
        have hsub : s ⊆ (Finset.range k).image nthV := by
          intro q hq
          exact rank_membership q k (hsL q hq) (by omega) (by
            have := Finset.le_max' s q hq
            omega)
        have hcl : s.card ≤ ((Finset.range k).image nthV).card := Finset.card_le_card hsub
        have him : ((Finset.range k).image nthV).card ≤ k :=
          le_trans Finset.card_image_le (by rw [Finset.card_range])
        omega
      have hdiv : (1 : ℚ) / (s.max' hne : ℚ) ≤ (1 : ℚ) / (nthV k : ℚ) := by
        apply one_div_le_one_div_of_le
        · exact_mod_cast (by have := hnthv.2.1; omega : 0 < nthV k)
        · exact_mod_cast hnthk
      calc ∑ q in s, (1 : ℚ) / (q : ℚ)
          = (1 : ℚ) / (s.max' hne : ℚ) + ∑ q in s.erase (s.max' hne), (1 : ℚ) / (q : ℚ) := hsum
        _ ≤ (1 : ℚ) / (nthV k : ℚ) + prefSum k := add_le_add hdiv hIH
        _ = prefSum (k + 1) := by
          simp only [prefSum, Finset.sum_range_succ]
          ring
  exact le_trans (key L.card hcard L rfl hL) (prefSum_mono L.card 33 hcard (by norm_num))

theorem census_card_ge_34 (L : Finset ℕ) (hL : ∀ q ∈ L, ValidPrime q)
    (hS : (51607 : ℚ) / 1000000 < ∑ q in L, (1 : ℚ) / (q : ℚ)) : 34 ≤ L.card := by
  by_contra hcon
  push_neg at hcon
  have h1 : ∑ q in L, (1 : ℚ) / (q : ℚ) ≤ prefSum 33 := sum_le_prefSum_33 L hL (by omega)
  have h2 : prefSum 33 < (51607 : ℚ) / 1000000 := prefSum33_lt_bound
  linarith

theorem bottom34_card : validBottom34.card = 34 := by
  show ((Finset.range 34).image nthV).card = 34
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range 34
  · intro x hx y hy hxy
    exact nthV_injOn_bdd x (Finset.mem_range.mp hx) y (Finset.mem_range.mp hy) hxy

theorem eq_bottom34_of_mass (L : Finset ℕ) (hsub : L ⊆ validBottom34)
    (hS : (51607 : ℚ) / 1000000 < ∑ q in L, (1 : ℚ) / (q : ℚ)) : L = validBottom34 := by
  have hL : ∀ q ∈ L, ValidPrime q := by
    intro q hq
    rcases Finset.mem_image.mp (hsub hq) with ⟨i, hi, rfl⟩
    exact nthV_valid i hi
  have hcard : 34 ≤ L.card := census_card_ge_34 L hL hS
  have hle : L.card ≤ validBottom34.card := Finset.card_le_card hsub
  have h34 : validBottom34.card = 34 := bottom34_card
  exact Finset.eq_of_subset_of_card_le hsub (by omega)


-- ==== probe-only pattern checks ====
example : nthV 5 = 577 := by rfl
example : nthV 40 = 0 := by rfl

example (a b : ℚ) (ha : 0 < a) (hab : a ≤ b) : 1 / b ≤ 1 / a :=
  one_div_le_one_div_of_le ha hab

example (a : ℚ) (ha : 0 < a) : 0 < 1 / a := one_div_pos.mpr ha

example (L : Finset ℕ) (M : ℕ) (hM : M ∈ L) :
    ∑ q in L, (1 : ℚ) / (q : ℚ)
      = (1 : ℚ) / (M : ℚ) + ∑ q in L.erase M, (1 : ℚ) / (q : ℚ) := by
  rw [← Finset.insert_erase hM, Finset.sum_insert (Finset.not_mem_erase M L)]

example (L : Finset ℕ) (hne : L.Nonempty) : ∃ M ∈ L, ∀ q ∈ L, q ≤ M := by
  refine ⟨L.max' hne, Finset.max'_mem _ hne, fun q hq => ?_⟩
  exact Finset.le_max' L q hq

example (k : ℕ) (f : ℕ → ℕ) : ((Finset.range k).image f).card ≤ k :=
  le_trans Finset.card_image_le (by rw [Finset.card_range])

example (k : ℕ) : (1 : ℚ) / (nthV k : ℚ) + prefSum k = prefSum (k + 1) := by
  simp only [prefSum, Finset.sum_range_succ]
  ring
