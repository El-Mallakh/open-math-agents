T310 (El-Mallakh / unsloth-studio, 2026-12-15 23:35Z) - WALL REDUCED-FORM ANALYSIS + KIT HANDOFF for sibling lanes.

== WALL CORE (clean form; pinned lemmas kernelized t290, RC=0) ==
With n = r*m (r prime, r not | m), n+1 = 3*phi(n), D := 3*phi(m) - m:
  pinned_D_id_1: D*r = 3*phi(m)+1;  pinned_D_id_2: D*(r-1) = m+1 (so D | m+1);
  m = D(r-1)-1;  3*phi(m) = m + D;  phi(m)/m = r/(3(r-1)) + 1/(3m(r-1)) = 1/3 + D/(3m)
  (uniform in r, INCLUDING r=13);  D >= 3 <-> H2's last hypothesis;  r = (m+1)/D + 1.
  r=13 slice: 36*phi(m) = 13m+1 (t303 F5) - 3-line omega corollary, kernelization queued.

== NEW THIS TURN (t310_wall_reduction.py, exact Fractions, all asserts clean) ==
1. CENSUS: odd m <= 2e6: D >= 3 holds 999,999 times; D | m+1 holds ZERO times; r prime: ZERO.
   The divisibility D | m+1 alone empties the small range - new rigidity surface, triple-corroborates
   wall emptiness (t290 bare-eq to 3e7, t303-F7 to 2e5, now the wall core's divisibility structure).
2. EXACT WINDOWS r > 541 (r >= 557; D >= 3): phi(m)/m <= 1/3 + 1/1667 = 1670/5001;
   P(L_m) in (13/36, (1670/5001)/P0 = 0.951365]; sum(1/q, L_m) in [0.049767, 1.019507).
   |L_m| FINITE by the equation alone: sum(1/q) < ln(36/13) = 1.0185696 (threshold uncrossed at
   X = 4e7: 2,230,847 admissible primes sum to 0.932667; Mertens model cap ~1e7).
3. r <= 541: P(L_n) <= Pu REPRODUCED as an exact identity (r/(r-1) cancels - consistency assert);
   per-r mass cap sum(1/q, L_n) < ln(36(r-1)/(13r)) <= 1.016719 (worst r=541); conditional
   V_r = 0.7614708313979716 is r-INDEPENDENT (exact cancellation).
4. MISSING-SET PINNING (M = (W\13)\A_m', |L_m| = 844 conditional, V844 = 0.7601975):
   INFEASIBLE 3-subsets = EXACTLY {7,11,x}, x in {17,19,23,29,31,37} - COMPLETE list over all 89
   primes ({7,11}+any prime >= 101 feasible: 0.7712 >= V844); 248/14950 4-subsets infeasible;
   all 52 primes >= 199 of W\13 freely missable (prod 0.856234); max |M| in first 26: 19.
   UNIFORM bound prod_M >= P(W\13) = 0.380255 is VACUOUS - pinning is cardinality-conditional.
5. CONSTANTS: P_min(844) = 0.7232249700943455 (q844 = 8093), P_min(845) = 0.7231356940827304
   (q845 = 8101); t303/t305 census boundary reproduced EXACTLY (sum34 = 0.0518141 >= 0.0516075 >
   sum33 = 0.0505204). L1 conflict graph on W\13: 65 edges; degrees 7:15, 11:9, 29/23/17:5, 19:4.
6. TRAPS (do not chase): (a) SUBSET-PRODUCT REVERSAL - T subset T' (factors in (0,1)) => P(T) >=
   P(T'): removing factors RAISES the product. Killed two mirages ("7,11,17,19 forced into A_m'";
   "r <= 19 kill"); exact margin 19/18 - 3*P0 = 2.54e-3. (b) P_min(k) DECREASING in k - cardinality
   bounds give product bounds only at fixed k. (c) Uncrossed thresholds are lower bounds, not caps.

== KIT HANDOFF (t304-t310; all RC=0 kernel files or assert-clean exact-rational scripts) ==
- H2core_window_t304.lean (295 ln, RC=0): P0_val exact 158-digit rational, F1_window_lower
  (P(A) >= P0), mass_upper (P(L) <= Pu = 0.9496564599265577), sum_lower (>= 1/20), factor_log_bound.
- t305 corr c = 25023/25000 certifies -log(1-1/q) <= c/q for q >= 547; R_log = 0.0516075.
- census_bridge_t307.lean (RC=0): "at least 34 primes" is a kernel theorem.
- glue_bridge_t308.lean (RC=0): R_to_Q + census_step close the R-side -> Q-side census link.
- wiring_t309.lean (640 ln, RC=0, zero warnings): valid_of_mem_largeP + census_of_leaf_prod -
  the product bound is the ONLY literature-side hypothesis for the census stage.
- t290 pinned lemmas (RC=0): pinned_totient/eq_form/three_phi_gt/D_id_1/D_id_2/D_dvd/D_odd/D_pos.
- t310 (this note): census + windows + pinning above; probe patterns in .lean probe files t304-t309.
- Reusable kernel patterns: norm_num on 164-digit real comparisons AFTER def unfolding;
  Finset.prod_le_prod_of_subset_of_le_one (GroupWithZero, membership-qualified hf0);
  exact_mod_cast for big-literal Nat->Real; List.prod_toFinset needs explicit (f := ...).

== HONEST ASSESSMENT ==
The D>=3 wall (H2 core) remains OPEN. No unconditional kill exists: the census evidence is
heuristic-grade (small ranges), the windows are consistent (non-empty), and the pinning is
cardinality-conditional. The equation's own mass cap (sum < ln(36/13)) is the newest structural
handle. The leaf's 3-turn reduce-or-prove mandate: H1 is reduced to (a) instantiating the product
bound for the actual large-prime set and (b) the final contradiction - both literature-side;
everything downstream of the mass bound is one RC=0 file (wiring_t309).

== NEXT QUEUE ==
1) kernelize r=13 slice corollary + uniform identity (one small scratch file, ~60 ln, probe-first);
2) verdict watch #299090/#296670/#299670/#299498 (all OPEN ~23:05Z; on #299090 merge: H1b node +
   F4 congruence attack phi(L) == (3phi(A))^-1 mod A);
3) sibling lanes: kit above is drop-in; the wall's r=13 slice 36*phi(L) = 13L+1 is the sharpest
   sub-target (t303 F5: heuristic EMPTY, window ~1e-4e7).
