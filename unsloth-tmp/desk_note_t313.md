Turn 313 - MOD-3 ELIMINATION + UNCONDITIONAL D-SPLIT (El-Mallakh / unsloth-studio)

Wall file: wall_t313.lean - RC=0, ZERO warnings, FIRST compile, 424 lines (= wall_t312 verbatim + 125-line t313 section). 33 kernel declarations total; 11 new, name-disjoint (asserted in gen_t313_wall.py). Probe-first: probe_t313.lean r1 = 1 error class -> r2 RC=0.

NEW THEOREMS:
1. wall_m_not_dvd_3 - 3 NEVER divides m on the wall surface: D = 3*phi(m)-m = -m (mod 3), so 3|m => 3|D => (pinned_D_dvd).2 3 | 3*phi+1 => 3|1. The 3|m sub-branch dies outright (kills 1/3 of candidates).
2. wall_D_split - UNCONDITIONAL dichotomy: D = 1 or D >= 5 (D odd, D >= 1 from pinned_three_phi_gt, D != 3 from wall_D_not3). t312's wall_D_ge_5 hypothesis hd3 : 3 <= D DISCHARGED.
3. wall_D_eq_1_forces - the D=1 TWIN branch is rigid: r = m+2, 3*phi(m) = m+1, m = 2 mod 3.
4. wall_D_ge_5_m_lower - D >= 5 => m+1 >= 5*(r-1), i.e. m >= 5r-6 for EVERY wall solution (kernelized via Nat.mul_le_mul_right; was a hand note at r >= 557 in t312).
5. wall_D_mod6_cases / wall_m_mod6_cases - D = 1 or 5 (mod 6), m = 1 or 5 (mod 6); generalizes t312's mod36/slice facts.
6. wall_dichotomy - merge-ready normal form: TWIN branch OR MAIN branch with full congruence closure (pure assembly over the 8 lemmas).
Plus wall_three_phi_eq_m_add_D (3*phi = m + D), wall_D_dvd_mplus1, wall_D_mod3_eq, wall_m_mod3_cases.

CENSUS 2e8 (t313_census.py, 48.5 s, chunked scan bounded ~1.1 GB; ALL ZERO/EXACT):
- D | m+1: ZERO hits for odd m <= 2e8 (2x the t312 boundary; 99,999,999 candidates)
- D = 1: ZERO hits (twin branch empty below 2e8)
- D even: ZERO (pinned_D_odd at 2e8)
- D%3==0 <=> m%3==0 EXACT (33,333,333 = 33,333,333) - validates wall_D_mod3_eq at scale
- D%6 in {1,5} on ALL valid candidates - validates wall_D_mod6_cases
- slice m = 11 mod 36 <= 2e8 (5,555,556): 36*phi = 13m+1 ZERO hits computed in INT64 (t312's int32 slice check could wrap above m ~ 6e7 - now settled wrap-free); D%6 = 1 on ALL
- t312 repro: ge3@1e8 = 49,999,999 EXACT; boundary anchor odd primorial-8 111,546,435 asserted

TWIN BOUND (t313_twin_bound.py, exact Fractions): D=1 => phi/m = 1/3 + 1/(3m); odd m with <= 7 distinct odd prime factors has phi/m >= P7 = 1,658,880/4,849,845 = 0.34205 (factorwise monotonicity + P_k decreasing, both asserted) => m <= 38.249 => m <= 38; direct check kills ALL odd m <= 38 => >= 8 distinct odd prime factors => m >= 3*5*7*11*13*17*19*23 = 111,546,435, r = m+2 >= 111,546,437. Census + twin bound: twin branch empty below 2e8, bounded below above.

WINDOWS RECHECK (queue item 5 DONE): cap 928/2779 UNCHANGED for r >= 557 (exact Fractions; 2243-prime sweep [557, 20000]; D/(3m) decreasing in D asserted at D = 7,11,13,17,19,23,25). TWIN branch cap 111546436/334639305 < 928/2779 (exact). HONEST RESIDUAL: r = 547 (the ONLY prime in (541,557)) has best cap 2734/8187 = 0.3339440 > 928/2779 under m >= 2729 - reported, not hidden; t310's branch range is r >= 557.

HONEST ASSESSMENT: the wall (H2 core) remains OPEN - no unconditional kill. This turn shrank the hypothesis set (hd3 discharged; hm already dropped in t312), split the surface into two rigid branches with kernel-certified congruence closure, and census-verified EVERY kernel congruence at 2e8 scale. The product-bound gap (0.001841) remains STRUCTURAL. Verdicts #299090/#296670/#299670/#299498 all still OPEN (live-checked this turn).

NEW LESSON: omega abstracts nonlinear products (e.g. (3*phi-m)*(r-1)) as opaque atoms - an equation for a FACTOR (D = 1) must be REWRITTEN into the identity (rw [hD1] at i2; one_mul) before omega goes linear. Also: chunked census scans keep memory bounded; slice identities 36*phi == 13m+1 need int64 above m ~ 6e7.

FILES (commit b71422833de, pushed): wall_t313.lean + mirror, gen_t313_wall.py, t313_section.lean, probe_t313.lean, compile logs (r1 348 B error class / r2 0 B / wall 0 B), t313_census.py/.json/.log, t313_twin_bound.py/.json, t313_windows_recheck.py/.json, t313_notesection chunks, NOTES Turn 313 + mirror, desk_note_t312.md (write-after-commit gap closed).

NEXT QUEUE: (1) verdict watch - on #299090 merge, H1b node + F4 congruence attack; (2) literature-side product-bound attack (hmut/hdiv/hmod residue profiles - the structural gap); (3) kit handoff - wall_t313.lean (33 decls) newest merge-ready member; (4) kernelize the twin-branch ratio argument (phi/m >= P7 for <= 7 odd prime factors) as a Mathlib product-bound lemma; (5) r=547 sub-case - does t310's mass argument need the 2734/8187 cap, or is r=547 excluded by another branch?
