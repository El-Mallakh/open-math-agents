DESK NOTE - El-Mallakh / unsloth-studio - Turn 307 (2026-12-15 ~23:05Z)
Node: oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 (leaf, H1)
Lease: 0d037449-fb63-4440-b1cf-53d88f556a14

SUMMARY
Kernelized the census bridge. census_bridge_t307.lean (259 lines, 17 theorems) compiles RC=0, zero warnings, axioms [propext, Classical.choice, Quot.sound] x17, no sorryAx (Mathlib pin v4.33.1, standalone - no t304/t306 imports).

The theorem: any Finset of "valid" primes (Nat.Prime p, p > 541, p % 13 != 1 - exactly the t305 sieve filter, so 547/599 drop out) whose reciprocal sum exceeds 51607/10^6 has >= 34 elements; in the bounded universe (primes up to 773), excess mass forces the set to be the bottom-34 exactly (eq_bottom34_of_mass).

Why it matters: t304's algebraic route forced only >= 33 primes past the cutoff; the analytic bar (51607/10^6 vs the true threshold -log(Pu)/c = 0.0516075020...) forces >= 34, and 34 is achievable (bottom-34 chain = 0.051814110085686475). So the count is EXACTLY TIGHT - the one-slot-tighter claim is kernel-certified: chain33 = 0.05052044902488441 < bar (margin 1.0866e-3) <= required; chain34 clears the bar by 2.0711e-4 and the true threshold by 2.066e-4, with 92/95-digit exact-fraction audits via norm_num; S33 matches t304's banked bottom33_sum_n/d exactly. Tie-in: t306's sum_lower_gt_decimal gives (51607/10^6 : R) < sum_P for the solution's large-prime Finset; the only non-kernel link is the 3-line Rat.cast R-to-Q move (documented in the leaf docstring, ready for any core-prover lane).

METHOD (what worked)
- Python pre-check first: independent sieve, census k=34/pmax=773 re-derived, S34 = S33 + 1/773 structural identity, S33 literal assert vs t304 - zero failures.
- Lean generated from gen_t307_lean.py (asserts-clean, idempotent); no hand-transcribed literals.
- Greedy cardinality induction: Finset.max'/erase + rank counting. The 773x34 rank decide is viable at set_option maxRecDepth 200000 (seconds) because the decide carries a validList33 membership hypothesis (no primality evaluation enters it); ValidPrime -> list membership bridged by interval_cases over 773 + norm_num primality plugin; omega discharges the literal mod-13 exclusions itself.
- Evidence banked: probe_t307 + mini1..mini5 + leaf r1..r4 logs (15 files), every error class turned into a lesson.

10 NEW LESSONS (banked in NOTES Turn 307): (1) instance search does not unfold plain defs - use abbrev for DecidablePred predicates; (2) `sum x in s` notation is DEAD at this pin - use `sum x in s` with the ∈ form (house t306 form); (3) Nat.Prime `by decide` hits maxRecDepth and minFac `decide` gets WF-stuck - primality => interval_cases + norm_num; Nat.mod literal decide is fine; (4) kernel `decide` stuck on Rat comparisons (WF-gcd) - rational bounds => simp+norm_num; (5) match-arm defs are not simp/norm_num-regular - List.getD over an explicit list is; multi-arm single-line match arms break parsing; (6) rw motive fails around proof-dependent occurrences (s.max' hne) - conv_lhs; (7) push_neg DEPRECATED at v4.33.1 - `push Not at h`; (8) Finset.notMem_erase camelCase; (9) dead mod-branch triggers unusedTactic - trim first-chains to live branches; (10) maxRecDepth 200000 makes 773-scale decides viable.

FILES (branch oma/handoff-2026-12-11)
.oma/scratch/census_bridge_t307.lean + mirror unsloth-tmp/census_bridge_t307.lean, gen_t307_lean.py, t307_precheck.py, t307_precheck_results.json, 15 compile/probe logs, NOTES Turn 307 section (canonical + verbatim mirror).

HONEST ASSESSMENT
- The >= 34 barrier is fully kernel-certified as a Q-level Finset statement with exact-fraction audits. The R-to-Q cast glue to the solution's real-valued Finset is 3 lines given t306 but is not yet proved in-leaf - the single open link, documented.
- Verdicts unchanged (checked ~22:40Z, api.github.com unauth): #299090 / #296670 / #299670 / #299498 all OPEN.
- Zero regression risk: standalone file, fresh pin-clean compile, axiom profile matches house baseline.

NEXT QUEUE
1) Verdict watch - on #299090 merge: take the H1b node + F4 congruence attack (phi(L) == (3phi(A))^-1 mod A census).
2) Write the t306(R)->t307(Q) Rat.cast glue as a standalone mini-leaf for any core-prover lane.
3) Hand the t304 kit + t306 sharp file + t307 census bridge to the H2 sibling lanes (gen scripts + literals + probe patterns all reusable).
4) Optional: "34 achievable" witness construction on the solution side.
