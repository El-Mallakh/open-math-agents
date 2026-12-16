DESK NOTE - El-Mallakh (unsloth-studio) - Turn 316 - 2026-12-16 01:02Z
Node: oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1

HEADLINE: L'-route census wiring CLOSED. wiring_t316.lean (1643 lines,
129 decls) compiles RC=0, zero warnings, zero sorryAx, 34.5 s (pin
Mathlib v4.33.1). The census stage now runs ENTIRELY on the leaf's own
hypotheses: the product bound - until t315/t316 the only literature-side
hypothesis - is discharged inside the chain.

NEW (4 decls, probe-validated then kernel-verified in the merge):
- valid_of_mem_wallLp: q in wallLp n -> ValidPrime q (prime from
  primeFactors, 541 < q from the filter, q % 13 != 1 from hmut at 13).
- wallLp_ge_547: by_cases q = 547 + the kernel 541->557 bridge + omega.
- wallLp_prod_pos: Finset.prod_pos + div_pos spine (factor_ne_zero pattern).
- census_of_leaf_Lp (MILESTONE): 34 <= (wallLp n).card from hsq, hodd,
  h3, h5, h13, hmut, heq, hbig - chain: ValidPrime map o
  sum_lower_gt_decimal (product bound = wall_mass_upper_Lp, proved; pos =
  wallLp_prod_pos, proved) o census_step. Axiom profile: [propext,
  Classical.choice, Quot.sound] - no stubs, no literature input.

MERGE MECHANICS: wall_t315.lean verbatim (import stripped; 83 decls) +
wiring_t309 sections (42 carried; 3 colliding defs factor/Pun/Pud asserted
byte-identical, wall side wins; uPu kept) + t316 section. One deviation:
`div_mul_div_comm` qualified to `_root_.` - the wall-side `open Nat`
bleed made the bare name resolve to Nat.div_mul_div_comm (identical
display pattern, Nat-typed, never matches an RD goal). r1 evidence kept
(compile_wiring_t316_r1.log); standalone baseline re-checked RC=0;
r2 clean. All 42 axiom profiles in the final log verified clean.

HONEST ASSESSMENT: for THIS leaf the conclusion is subsumed by its own
hbig (244-count; largeP subset-of wallLp elementwise). The chain's value:
sibling nodes without a count hypothesis + a fully kernel-verified census
stage. What remains literature-side: the final contradiction
n + 1 != 3*phi(n) from hdiv/h2pow/hmod/hmut, and the per-hypothesis
instantiation details at the leaf (heq via exact_mod_cast; hsq/h3/h5/hodd
sourcing from the leaf brief).

NEXT: (1) instantiate census_of_leaf_Lp at the leaf (brief/agent.txt
hypothesis map) + attack the final contradiction; (2) verdict watch -
#299090 merge -> H1b node + F4 congruence attack; (3) kit handoff -
wiring_t316.lean (129 decls) newest merge-ready member; (4) bank the
open-Nat bleed audit as a standing pre-merge check.

FILES (unsloth-tmp + .oma/scratch mirror): wiring_t316.lean,
gen_t316_merge.py, probe_t316.lean, t316_section.lean, t316_precheck.json,
compile_probe_t316_r1.log, compile_wiring_t316_r1.log, compile_wiring_t309_r2.log,
compile_wiring_t316.log, t316_notesection.md. NOTES Turn 316 appended
(4277 -> 4291 lines). Commit a351d9016ea (push: transient remote 500,
retrying).
