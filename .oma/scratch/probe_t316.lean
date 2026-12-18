-- probe_t316.lean (t316) - validates the 4 new t316 decls' proof terms
-- against real defs + EXACT-signature axiom stubs of the kit they consume
-- (stubbed, not proved - banked probe lesson). census_of_leaf_Lp's axiom
-- profile here shows the 4 stubs; in wiring_t316.lean they are proved.

import Mathlib

open Set Real

noncomputable def factor (q : ℕ) : ℝ := ((q - 1 : ℝ)) / q
def Pun : ℕ := 63135871162842097884179581124881327952924984584024728848728095770393155902912238387361453954790415812307887794828142967219275046006114059741217487766133667609172037
def Pud : ℕ := 66482853354911894431616795194010113426248343067962575975534080720576401114931523456835168717835770121284587474040376241479529529344000000000000000000000000000000000
def wallLp (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun q => 541 < q)
abbrev ValidPrime (p : ℕ) : Prop := Nat.Prime p ∧ 541 < p ∧ p % 13 ≠ 1

axiom wall_r547_bridge (r : ℕ) (hr : r.Prime) (h541 : 541 < r) (hne : r ≠ 547) :
    557 ≤ r

axiom census_step (L : Finset ℕ) (hVP : ∀ q ∈ L, ValidPrime q)
    (hR : ∑ q ∈ L, (1:ℝ)/q > 51607/10^6) : 34 ≤ L.card

axiom sum_lower_gt_decimal (L : Finset ℕ) (hL : ∀ q ∈ L, 547 ≤ q)
    (P : ℝ) (hPdef : P = ∏ q ∈ L, factor q) (hPpos : 0 < P)
    (hPLE : P ≤ (Pun:ℝ)/(Pud:ℝ)) :
    ∑ q ∈ L, (1:ℝ)/q > 51607/10^6

axiom wall_mass_upper_Lp (n : ℕ) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (heq : (n : ℝ) + 1 = 3 * (n.totient : ℝ))
    (hbig : 244 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card) :
    ∏ q ∈ wallLp n, factor q ≤ (Pun : ℝ) / (Pud : ℝ)

-- ============================================================================
-- t316 WIRING SECTION (new): census_of_leaf_Lp - the L'-route census with the
-- product bound PROVED from leaf hypotheses (wall_mass_upper_Lp, t315
-- milestone) instead of hypothesized. Contrast census_of_leaf_prod (t309,
-- largeP route): that one takes (P, hPdef, hPpos, hPLE) as hypotheses - the
-- census's only literature-side hypothesis. Here hPLE is discharged by
-- wall_mass_upper_Lp and hPpos is kernel-proved from 547 <= q.
-- HONEST NOTE 1: for THIS leaf the conclusion is subsumed by its own hbig
-- (244-count, and wallLp n >= largeP n elementwise); the value of the chain
-- is (i) sibling nodes without a count hypothesis, (ii) a fully kernel-verified
-- census stage - when the final contradiction n + 1 != 3*phi(n) is landed,
-- nothing above it is literature-side.
-- HONEST NOTE 2: instantiation at the leaf needs heq by exact_mod_cast from
-- the Nat-form equation; hsq/h3/h5/hodd/h13/hmut/hbig come from the leaf's
-- hypothesis set (see NOTES t315/t316 for the per-hypothesis sourcing).
-- ============================================================================

/-- Every q ∈ wallLp n is a ValidPrime: primality from primeFactors,
541 < q from the filter, q % 13 ≠ 1 from hmut applied at r = 13. -/
theorem valid_of_mem_wallLp (n : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (q : ℕ) (hq : q ∈ wallLp n) : ValidPrime q := by
  obtain ⟨hqF, hq541⟩ := Finset.mem_filter.mp hq
  exact ⟨Nat.prime_of_mem_primeFactors hqF, by omega, hmut 13 h13 q hqF⟩

/-- wallLp members are >= 547: q is prime and > 541; q = 547 gives 547 ≤ q,
otherwise the kernel 541 -> 557 bridge (wall_r547_bridge) does. -/
theorem wallLp_ge_547 (n q : ℕ) (hq : q ∈ wallLp n) : 547 ≤ q := by
  obtain ⟨hqF, hq541⟩ := Finset.mem_filter.mp hq
  have hp : q.Prime := Nat.prime_of_mem_primeFactors hqF
  by_cases h : q = 547
  · omega
  · have hbridge := wall_r547_bridge q hp hq541 h
    omega

/-- The product over wallLp is positive: every factor is positive at q >= 547
(same div_pos spine as t306's factor_ne_zero, via Finset.prod_pos). -/
theorem wallLp_prod_pos (n : ℕ) (hq547 : ∀ q ∈ wallLp n, 547 ≤ q) :
    0 < ∏ q ∈ wallLp n, factor q := by
  refine Finset.prod_pos fun q hq => ?_
  have hqR : (547:ℝ) ≤ q := by exact_mod_cast hq547 q hq
  have hqpos : (0:ℝ) < q := by linarith
  have hpos : (0:ℝ) < factor q := by
    simp only [factor]
    exact div_pos (by linarith) (by linarith)
  exact hpos

/-- **census_of_leaf_Lp (t316 MILESTONE)**: the L'-route census. From the
leaf's own hypotheses - squarefree, odd, ¬3∣n, ¬5∣n, 13 ∈ primeFactors,
mutual q % r ≠ 1, the equation cast, and the 244-count - the product bound
over wallLp n = primeFactors.filter (541 < ·) is PROVED
(wall_mass_upper_Lp), so census_step fires: 34 ≤ (wallLp n).card.
No literature-side hypothesis anywhere in the chain. -/
theorem census_of_leaf_Lp (n : ℕ) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (heq : (n : ℝ) + 1 = 3 * (n.totient : ℝ))
    (hbig : 244 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card) :
    34 ≤ (wallLp n).card :=
  census_step (wallLp n) (fun q hq => valid_of_mem_wallLp n h13 hmut q hq)
    (sum_lower_gt_decimal (wallLp n) (fun q hq => wallLp_ge_547 n q hq)
      (∏ q ∈ wallLp n, factor q) rfl
      (wallLp_prod_pos n (fun q hq => wallLp_ge_547 n q hq))
      (wall_mass_upper_Lp n hsq hodd h3 h5 h13 hmut heq hbig))

-- t316 axiom profile evidence (expect subsets of [propext, Classical.choice,
-- Quot.sound]; census_of_leaf_Lp additionally shows the t315 milestone):
#print axioms valid_of_mem_wallLp
#print axioms wallLp_ge_547
#print axioms wallLp_prod_pos
#print axioms census_of_leaf_Lp
