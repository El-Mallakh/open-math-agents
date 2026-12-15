DONE: (t304) F1-F3 LEAN-IFIED - kernel-accepted mass-window kit for the D>=3 wall (Turn 304, El-Mallakh/unsloth-studio)

DELIVERABLE: H2core_window_t304.lean (295 lines, 17 theorems) - standalone (import Mathlib only,
NO OMA modules), kernel-checked at pin v4.33.1: RC=0, zero warnings, and all five headline
theorems carry exactly [propext, Classical.choice, Quot.sound]. 3 compile rounds (9 errors -> 1
-> 0); pattern probes first, then the full file. Commit b4b6351fd16 (pushed via REST chain at t305 - GitHub receive-pack commit_refs_rules 500 x3; server sha differs, tree identical).

KERNEL-CHECKED RIGID CONSTRAINTS on the wall (n+1 = 3*phi(n), squarefree n, L1: q%r != 1,
13 in S(n), n%96=95, not-3|n, not-5|n):

* F1 (P0_val + F1_window_lower): with W = the 90 primes in [7,541] minus
  E13 = [53,79,131,157,313,443,521], any admissible A = S(n) cap [7,541] satisfies
  A subset-of W, hence prod_{q in A}(1-1/q) >= P0 = 0.35100447449432953... - P0's exact
  158/158-digit rational value is kernel-computed from the 90-prime product
  (List.prod_toFinset + rfl, 200-digit GMP), and the bound is the GroupWithZero
  monotone-product lemma. A subset-of W itself follows from the target's own hypotheses
  (factors >= 7; L1 + 13 in S forbid q = 1 mod 13).

* F2 (mass_upper): given n = prod_{A u L} q, phi(n) = prod_{A u L}(q-1), n+1 = 3phi(n),
  n >= 10^6 (implied by the target's 244 primes >= 1024), Disjoint A L, A subset-of W:
  prod_{q in L}(1-1/q) <= Pu = (1/3 + 1/(3*10^6))/P0 = 0.9496564599265577...
  (exact 164/164-digit rational). The equation + window split force MODERATE reciprocal
  mass on L: the 845+ enormous primes cannot all be enormous.

* F3 (factor_log_bound + sum_lower + sum_lower_clean): under F2's bounds,
  sum_{q in L} 1/q >= (1-Pu)*546/547 = 0.0502515043511874... and in clean certified form
  sum_{q in L} 1/q >= 1/20 (the exact-R bound R >= 1/20 is a Nat decide). Method: the
  ALGEBRAIC per-factor log bound -log(1-1/q) <= 1/(q-1) <= (547/546)/q for q >= 547, from
  Real.log_le_sub_one_of_pos, summed via Real.log_prod; -log Pu >= 1-Pu closes the chain.
  HONEST NOTE vs t303: the algebraic corr (547/546 = 1.001832) is weaker than the analytic
  corr(547) = 1.000915, so the bound reads 0.05025 instead of 0.051608; the bottom-set
  evidence shifts from 34 primes (557..773, 0.05181 >= 0.051608) to 33 primes
  (557..769, 0.05052 >= 0.05025). The structural conclusion is UNCHANGED; recovering
  0.051608 needs monotonicity of log(1/(1-x))*x (Real calculus) - queued.

The kit is drop-in for any H1/H2 core prover: hypotheses are stated exactly as the target
provides them (prime-factor products, totient product for squarefree n, the equation), and
the header documents every side condition's source (n%96=95 oddness, L1 vs E13, 547-bound,
10^6 bound).

VERDICTS at ~21:05Z (unauth API): #299090 / #296670 / #299670 / #299498 all still OPEN.

NEXT QUEUE: 1) verdict watch; on #299090 merge -> take the H1b node + run the F4 congruence
attack phi(L) = (3phi(A))^-1 mod A; 2) hand the kit to core provers via desk notes (leaf +
H2 sibling lanes); 3) analytic-corr sharpening to 0.051608; 4) root lease beat; 5) optional:
Lean-ify the t303 F6 census (no modular kill exists) as a decidable theorem.

EVIDENCE: unsloth-tmp/{H2core_window_t304.lean, t304_gen_literals.py (asserts clean,
idempotent), t304_data_block.lean, t304_literals.json, probe_t304.lean, probe_t304_r3.lean,
compile_t304_probe_r1/r2/r3.log, compile_t304_r1/r2/r3.log}; NOTES Turn 304 (both copies);
7 new banked lessons (headline: MulLeftMono R does NOT synthesize - real mul is not monotone
under negative scalars - so real-product monotonicity needs the GroupWithZero lemma family,
with membership-qualified hf0).
