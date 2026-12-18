import Mathlib

-- probe_t309 (r2): wiring patterns for leaf oeis-a254576...R1.H1 (t309).
-- Kit signatures mirrored EXACTLY (census_step t308, sum_lower_gt_decimal
-- t306, ValidPrime t307) as AXIOMS so the probe validates pure pattern
-- elaboration. r1 lesson: `obtain <_, ->` DISCARDS the filter bound -
-- re-fetch it with an ascribed `have` (ascription beta-reduces the predicate).

abbrev ValidPrime (p : ℕ) : Prop := Nat.Prime p ∧ 541 < p ∧ p % 13 ≠ 1
instance : DecidablePred ValidPrime := inferInstance

noncomputable def factor (q : ℕ) : ℝ := ((q - 1 : ℝ)) / q
def Pun : ℕ := 2
def Pud : ℕ := 3

def largeP (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun q => 1024 ≤ q)

axiom sum_lower_gt_decimal (L : Finset ℕ) (hL : ∀ q ∈ L, 547 ≤ q)
    (P : ℝ) (hPdef : P = ∏ q ∈ L, factor q) (hPpos : 0 < P)
    (hPLE : P ≤ (Pun:ℝ)/(Pud:ℝ)) :
    ∑ q ∈ L, (1:ℝ)/q > 51607/10^6

axiom census_step (L : Finset ℕ) (hVP : ∀ q ∈ L, ValidPrime q)
    (hR : ∑ q ∈ L, (1:ℝ)/q > 51607/10^6) : 34 ≤ L.card

-- P1: THE wiring core - mem_filter destructure + ascribed bound re-fetch,
-- prime_of_mem_primeFactors, omega for 541 < q, hmut 13 for the mod clause.
theorem valid_of_mem_largeP (n : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (q : ℕ) (hq : q ∈ largeP n) : ValidPrime q := by
  obtain ⟨hqF, -⟩ := Finset.mem_filter.mp hq
  have hqB : 1024 ≤ q := (Finset.mem_filter.mp hq).2
  exact ⟨Nat.prime_of_mem_primeFactors hqF, by omega, hmut 13 h13 q hqF⟩

-- P2: mass-bound route closure
theorem census_of_leaf_mass (n : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (hMass : ∑ q ∈ largeP n, (1:ℝ)/q > 51607/10^6) :
    34 ≤ (largeP n).card :=
  census_step (largeP n) (fun q hq => valid_of_mem_largeP n h13 hmut q hq) hMass

-- P3: product-bound route closure (547 <= q from the filter bound, ascribed)
theorem census_of_leaf_prod (n : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (P : ℝ) (hPdef : P = ∏ q ∈ largeP n, factor q) (hPpos : 0 < P)
    (hPLE : P ≤ (Pun:ℝ)/(Pud:ℝ)) :
    34 ≤ (largeP n).card :=
  census_step (largeP n) (fun q hq => valid_of_mem_largeP n h13 hmut q hq)
    (sum_lower_gt_decimal (largeP n) (fun q hq => by
      have h : 1024 ≤ q := (Finset.mem_filter.mp hq).2
      omega) P hPdef hPpos hPLE)

-- P4: the subsumption note (244 >= 34)
theorem big_subsumes (k : ℕ) (h : 244 ≤ k) : 34 ≤ k := by omega
