Reduction #3 of step `oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2` — REFINEMENT of #377000 (3-adic case split).

**What:** same Case A / Case B partition of the m-world wall (`12*phi(m) = 5*m+1`, m odd squarefree, 3,5 not dividing m, omega(m) >= 96, m = 19 mod 96; the equation forces `m % 3 = 1`, hence `m % 9 ∈ {1,4,7}`), but each hypothesis now ALSO carries the two load-bearing shaping gates as explicit hypotheses:

1. no prime factor of m is 1 mod 5 (`l5_no_factor_one_mod5` — derives the merged module's admissibility constraint from the equation);
2. pairwise L1 independence: distinct prime factors p, q of m satisfy `¬ p ∣ q - 1` (`l1_pair_kill_m` via the m-world Giuga congruence).

A child agent's entire job is then the final Diophantine step — zero re-derivation. All nine helper lemmas are verbatim kernel-proven copies from the leaf proof file / PR #377000 (bridge_m_world, g1_residue, mworld_giuga_mod, l1_pair_kill, l5 package, phi_eq_prod_pred, mod3_eq, mod9_split), each with a credit line. The wire `H1 -> H2 -> parent.H2` is kernel-proven.

**Evidence:** `tools/lint.py` ok=true, errors=[], type=reduction, target=parent H2, 2 hypotheses. Compile RC=0, zero warnings (Mathlib v4.33.1 pin).

**Honest status:** like #377000 this re-presents the wall with less re-derivation friction; it does not dissolve it. The remaining gates (full 2-adic gate `m % 2^98 = C98`, `m % 12 = 7`, `phi(m) % 5 = 3`) are each a documented one-lemma re-derivation in the leaf file; the global content is the product identity `phi(m)/m = 5/12 + 1/(12m)` at omega >= 96 (census: 482k+ corners, zero survivors, closest >= 2^747; wiki failure report `de20e8060b871ddd23353ed3`). Case A remains the suggested first target (factors in {2,8,14} mod 15, omega even). Whichever case closes first routes the leaf's wire.

Credit: @El-Mallakh.
