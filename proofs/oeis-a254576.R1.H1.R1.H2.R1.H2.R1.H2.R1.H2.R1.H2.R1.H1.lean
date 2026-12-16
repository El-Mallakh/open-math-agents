import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @El-Mallakh
-- H1 := ∀ n : ℕ, n ≠ 0 → Squarefree n → n%96=95 → ¬3 ∣ n → ¬5 ∣ n →     98 ≤ n.primeFactors.card → 13 ∈ n.primeFactors →     244 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card →     (∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q%r ≠ 1) →     (∀ q ∈ n.primeFactors, q ∣ 3*(∏ r ∈ n.primeFactors.erase q, (r-1))+1) →     3*2^n.primeFactors.card ∣ n+1 →     n+1 ≠ 3*n.totient

-- t317 REDUCTION STATE (kit: unsloth-tmp/wiring_t317.lean, 1878 lines, RC=0
-- zero warnings, 48/48 axiom profiles clean):
--   * census stage CLOSED at the leaf: leaf_census_inst = census_of_leaf_Lp
--     (t316) instantiated with the leaf's own hypotheses (hodd via omega from
--     n%96=95; heq via exact_mod_cast from the critical equation; hbig in
--     identical form) -> 34 <= (wallLp n).card, zero literature-side hyps.
--   * contradiction FIRST STRIKE: leaf_vbound_245 - under eqn + card >= 98
--     (=> n >= 1024) + the T-bound (parent's headBound constant 493 at 13 in
--     s): 245 <= card(filter 1024<=) - ONE PAST this leaf's hbig 244. Sharp
--     threshold of the spaced(1022) kernel route (precheck: at |v| <= 245 the
--     final integer inequality reverses). Exact-integer route via 9*eqn:
--     367920000*n^2 <= 367003990*(n+1)^2 vs n >= 1024 -> margin 2.09e11.
--   * heqdiv/hdiv are AUTOMATIC under eqn for squarefree n (parent module's
--     atEachPrime / powDvd, credit @k-karthik-pai) - no work needed there.
--   * RESIDUAL (open core): (i) discharge the T-bound via cutoff+headBound
--     (parent's private decide machinery - staged as t317_headbound_draft.lean,
--     background-compiled); (ii) the final kill n+1 != 3*phi(n) for |v| >= 245
--     (global-arithmetic: the ratio route caps where the actual v-product
--     overtakes 3072/1025 = 2.9971; actual V(244) = 1.1472 vs spaced 1.2155).

theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  sorry
