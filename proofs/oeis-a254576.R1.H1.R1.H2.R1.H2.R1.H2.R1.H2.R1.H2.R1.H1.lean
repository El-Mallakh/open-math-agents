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
--
-- t318 UPDATE (kit: unsloth-tmp/wiring_t318.lean, 2203 lines, RC=0 zero
-- warnings, 5 new decls, all profiles [propext, Classical.choice, Quot.sound]):
--   * TIGHTENED T-bound: cutoff' extends the parent's membership screens from
--     {7,11,13} to the full wheel {7,11,13,17,19,23,29,31} (the leaf's hmut
--     is the FULL mutual sieve) -> constant C=473, kernel-verified over ALL
--     128 w=true screen combos by decide +kernel (Python 256-combo scan:
--     max 200*ratio = 472.14; parent's 493 is exactly tight for its 3-screen
--     mechanism - 492.85 - so the extension is the only tightening route).
--   * leaf_vbound_310_full : 310 <= card(filter 1024 <=) UNCONDITIONALLY from
--     the leaf's own hypotheses (eqn + card >= 98 + h13 + hmut + 3,5 notin) -
--     +65 over t317's 245. Spaced(1022) route capped at |v| <= 309; the
--     exact-integer refutation 385792081920000 <= 385490660225000 is FALSE
--     with margin 3.01e11 (healthier than t317's 2.09e11).
--   * RESIDUAL (updated): the kill for |v| >= 310. Quantified upgrade paths:
--     (1) TRUE-PRODUCT route (order-statistics lemma: i-th smallest prime
--     >= 1024 in v is >= the i-th prime >= 1024) reaches |v| >= 693 at C=473
--     - the spaced bound's LINEAR (1022+2k)/1022 growth is the cap; true
--     V(k) grows like log(p_k)/log(1024) (Mertens).
--     (2) full-sieve C*_full in [469,473] (B&B admissible-set floor
--     200*T* = 468.13, 68 primes) - only ~0.9% below the extended-screen
--     bound; the headSet mechanism captures nearly all available tightening.

theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  sorry
