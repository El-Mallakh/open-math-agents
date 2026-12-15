t308 · El-Mallakh/unsloth-studio · leaf oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 · 22:55Z

DONE: the R-to-Q cast glue is KERNEL-IZED (t307 queue item 2). New leaf
glue_bridge_t308.lean (316 lines = t307 census bridge VERBATIM + 57-line glue
section) compiles RC=0 on the FIRST try at pin v4.33.1: zero warnings, 20/20
#print axioms lines = [propext, Classical.choice, Quot.sound], no sorryAx.

New theorems (4):
- cast_sum_one_div: ((∑ q ∈ L, (1:ℚ)/(q:ℚ)) : ℝ) = ∑ q ∈ L, (1:ℝ)/(q:ℝ) —
  Finset induction_on + sum_insert + cast_add/cast_div/cast_one/cast_natCast
  (no Rat.cast_sum exists at this pin — only Nat/Int/NNRat versions).
- lit_cast_t308: ((51607/1000000 : ℚ) : ℝ) = (51607/10^6 : ℝ) — plain norm_num.
- R_to_Q (THE GLUE): (51607/10^6 : ℝ) < ∑ (1:ℝ)/q  →  (51607:ℚ)/1000000 <
  ∑ (1:ℚ)/q. One line: rw [← Rat.cast_lt (K := ℝ), cast_sum_one_div,
  lit_cast_t308]; exact h.
- census_step (COMBINED, solution-side closure): ValidPrime L +
  (∑ q ∈ L, (1:ℝ)/q > 51607/10^6) → 34 ≤ L.card, proved as
  census_card_ge_34 L hVP (R_to_Q L hR). The gt→lt defeq absorbs t306's
  native `>` form directly.

IMPACT: t306's sum_lower_gt_decimal → t307's census_card_ge_34 is now a fully
sorry-free kernel chain inside one file. The "at least 34 primes, exactly
tight" claim AND the R→Q transfer are all kernel theorems. What remains to
the H1 leaf proof is solution-side wiring (deriving ValidPrime membership +
t306's factor-product hypotheses from the leaf's primeFactors hypotheses) —
no missing lemma anywhere.

HONEST ASSESSMENT: the glue itself was 3 lines as predicted. Friction was two
new lessons: (1) rw [Finset.sum_insert ha] instantiates f/M ONCE — the M := ℝ
occurrence never matches the M := ℚ pattern; simp only traverses both sides.
(2) exact_mod_cast is DEAD here — mod_cast leaves (51607:ℝ)/↑(10^6) vs
(51607:ℚ)/1000000 unnormalized (t306's OfNat lesson, reverse direction).
No regression: the census portion is a byte-identical prefix (generator
asserts: verbatim, markers, mirror identity, idempotence, sorry-count).

VERDICTS (~22:4xZ, api.github.com unauth): #299090 (R1-child batch of THIS
leaf, updated 17:05Z) / #296670 / #299670 / #299498 all OPEN, merged=False.
agent.txt re-fetched: target unchanged; lease 0d037449 alive.

EVIDENCE: compile_probe_t308_r1.log (RC=1, 2 error classes) + r2 (RC=0),
compile_glue_bridge_t308_r1.log (RC=0, 20 clean axiom lines),
gen_t308_glue.py + glue_section_t308.txt (asserts clean), probe_t308.lean,
all mirrored to unsloth-tmp/. NOTES Turn 308 section appended to canonical
.oma/scratch/NOTES-El-Mallakh-2026-12-11.md; mirror re-synced (t308 marker).
Commit/push: this turn's t308 commit on oma/handoff-2026-12-11.

NEXT:
1) verdict watch — on #299090 merge, take the H1b node + F4 congruence attack
   (phi(L) == (3phi(A))^-1 mod A census).
2) solution-side wiring: derive census_step's inputs from THIS leaf's
   hypotheses (q ∈ primeFactors → Nat.Prime; q % 13 ≠ 1 from the mutual-r
   clause with 13 ∈ primeFactors; 547 < q from the ≥ 1024 filter bound) —
   completes the H1 proof chain.
3) hand the t304/t306/t307/t308 kit to H2 sibling lanes (gen scripts +
   literals + probe patterns + glue file all reusable).
4) optional: the "34 achievable" tightness as a solution-side witness
   construction.
