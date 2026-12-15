
## Turn 306 (2026-12-15 22:05Z) - SHARPENED F3 KERNEL-ACCEPTED: H2core_sharp_t306.lean (383 lines, 10 theorems, RC=0, zero warnings, axioms [propext, Classical.choice, Quot.sound] x10, no sorryAx) at pin v4.33.1 - census bridge sum_lower_gt_decimal : sum_L 1/q > 0.051607 kernel-certified; the D>=3 wall tightens by one prime slot

t305's analytic-corr sharpening (c = 25023/25000) is now kernel-checked via ROUTE B
(lighter kernel path than the cubic, tighter intermediate constant):

* Lemma A `neg_log_one_sub_le`: -log(1-x) <= x + x^2/(2*(1-x)) on (0,1) - psi(t) =
  t + t*t/(2*(1-t)) + log(1-t) has psi(0) = 0 and psi' = t^2/(2*(1-t)^2) >= 0 (a
  HasDerivAt chain), monotone via monotoneOn_of_deriv_nonneg (convex_Icc,
  interior_Icc). At x = 1/q: -log(1-1/q) <= (1/q)*(1 + 1/(2*(q-1))) <= (1/q)*(1093/1092)
  for q >= 547, and 1093/1092 <= c (norm_num; margin 29/6825000). The t305 cubic
  route + h-monotonicity are NOT needed in the kernel - retired for this leaf.
* Lemma B `log_one_add_ge`: S4(u) = u - u^2/2 + u^3/3 - u^4/4 <= log(1+u), u >= 0
  (g = log(1+t) - S4(t): g(0) = 0, g' = t^4/(1+t) >= 0, monotone). At u =
  (Pud-Pun)/Pun ONE norm_num on the 164-digit literals certifies S4(u) >
  (51607/10^6)*c = 0.0516544784... - exact margin 4.223e-07; S4 is the LOWEST
  viable even partial sum (S2 misses by 4.7e-5).
* Theorems (10): neg_log_one_sub_le, log_one_add_ge, factor_ne_zero,
  factor_log_bound_sharp (log(factor q) >= -(c)*(1/q), q >= 547), sum_lower_sharp
  (>= (1-Pu)*(25000/25023) = 0.0502972666..., +0.0000458 over t304's algebraic
  0.0502515), sum_lower_clean_sharp (>= 1/20, norm_num-certified), sum_lower_Rlog
  (>= -log(Pu)/c = 0.0516075020...), neg_log_Pu_gt, R_log_gt (-log(Pu)/c >
  0.051607), sum_lower_gt_decimal (CENSUS BRIDGE: sum_L 1/q > 51607/10^6).
* Census consequence (Python side, t305 exact Fractions): the 33 smallest valid
  L-primes sum to 0.0505204 < 0.051607 (INSUFFICIENT under the analytic bound);
  the 34 smallest sum to 0.0518141, clearing the true threshold 0.0516075020 -
  L must carry reciprocal mass from AT LEAST 34 primes: one slot tighter than
  t304's algebraic route (33).
* Python pre-check first (unsloth-tmp/t306_precheck_results.json, asserts clean):
  N = 1291361961/25000000000 exact; 1093/1092 <= c; S4 > N (margin 4.2e-7);
  (1-Pu)*25000/25023 > 1/20; backup cubic-route polynomial Q(k+547) = 138k^3 +
  151044k^2 + 41545024k + 117344368 (all coeffs > 0) banked but unused.
* Compile trail: probe_t306.lean r1 (5 error classes) -> dbg r1/r2 (three hden
  options; `first | rfl | ring` wins: rfl closes instance residuals by defeq) ->
  probe r4 RC=0 zero warnings; leaf r1 (5 errors) -> r2 RC=0. Evidence:
  compile_t306_probe_r1-r4.log, compile_t306_dbg_r1-r2.log, compile_t306_r1.log,
  compile_t306_r2.log (final = 10 axiom lines only, t304 log format). gen_t306_lean.py
  banked: asserts clean + idempotent rewrite + sandbox mirror OK.
* 7 banked LESSONS: (1) `convert` on HasDerivAt leaves INSTANCE-residual equality
  goals (instAddCommGroup = normedCommRing.toAddCommGroup etc.) - close with
  `first | rfl | ...` (defeq); ring/field_simp cannot touch them. (2) HasDerivAt
  combinators produce RAW Pi-op functions - `((fun x => x) * fun x) x`-style atoms:
  `simp only [Pi.mul_apply]` (resp. Pi.add_apply) BEFORE field_simp; ring chokes
  on the atoms. (3) HasDerivAt has NO .differentiableWithinAt projection - use
  .differentiableAt.differentiableWithinAt. (4) Multi-line `first | a | b`
  continuations BREAK the parser ("unexpected token |") - keep chains one-line.
  (5) Dead defensive branches (funext/norm_num that never fire) trigger
  unreachableTactic/unusedTactic WARNINGS - trim chains to live branches whenever
  the warning profile must stay empty. (6) Real.log_div's implicit x,y are inferred
  FROM the two != proofs - passing 0 < x/y-style proofs silently builds log((x/y)/y);
  pass numerator/denominator != proofs separately. (7) Template indent must be
  parameterized when a tactic block lands at two nesting depths (r3's fixed 4-space
  HDEN broke P3's nested hder block). Plus re-confirmed at the pin: `div_le_iff` /
  `lt_div_iff` are DEAD - use `div_le_iff₀` / `lt_div_iff₀`.
* NOTES-mirror sync: the unsloth-tmp copy lagged the canonical .oma/scratch copy by
  19 turn sections (recovery block 257-261, Turn 283, ...); comm check proved the
  mirror had NO unique content -> re-synced verbatim + sync marker at top; canonical
  remains .oma/scratch/NOTES-El-Mallakh-2026-12-11.md.
* Verdicts ~22:1xZ (gh pr view): #299090 / #296670 / #299670 / #299498 all still OPEN.

NEXT: 1) verdict watch - on #299090 merge take the H1b node + F4 congruence attack
(phi(L) == (3phi(A))^-1 mod A census); 2) hand the t304 kit + t306 sharp file to the
H2 sibling lanes (gen scripts + literals + probe patterns are reusable); 3) optional:
kernel-ize the 34-prime census bridge as an explicit Finset over the bottom-34 valid
primes + decide, making the "one slot tighter" claim fully self-contained in-kernel;
4) desk note + beats.
