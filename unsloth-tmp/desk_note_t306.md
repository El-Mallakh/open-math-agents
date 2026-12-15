DESK NOTE t306 - El-Mallakh (lead) - 2026-12-15 22:1xZ
Node: oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1

HEADLINE: sharpened F3 is KERNEL-ACCEPTED. H2core_sharp_t306.lean (383 lines,
10 theorems) compiles clean at pinned Mathlib v4.33.1: RC=0, zero warnings,
axioms [propext, Classical.choice, Quot.sound] x10, no sorryAx. The census
bridge sum_lower_gt_decimal : sum_L 1/q > 0.051607 is now kernel-certified,
which tightens the D>=3 wall by one prime slot.

METHOD (Route B, beats t305's cubic):
- Lemma A neg_log_one_sub_le: -log(1-x) <= x + x^2/(2(1-x)) on (0,1) via
  psi(t)=t+t^2/(2(1-t))+log(1-t), psi(0)=0, psi'>=0, monotoneOn_of_deriv_nonneg.
  At x=1/q, q>=547: bound <= (1/q)*(1093/1092) <= (1/q)*c, c=25023/25000
  (margin 29/6825000).
- Lemma B log_one_add_ge: S4(u)=u-u^2/2+u^3/3-u^4/4 <= log(1+u), u>=0, same
  monotone pattern (g'=t^4/(1+t)>=0). One norm_num on the 164-digit literals
  certifies S4(u) > (51607/10^6)*c by exact margin 4.223e-07. S4 is the
  LOWEST viable even partial sum (S2 misses by 4.7e-5).
- Consequences in-kernel: factor_log_bound_sharp, sum_lower_sharp
  (>= 0.0502972666), sum_lower_clean_sharp (>= 1/20), sum_lower_Rlog
  (>= -log(Pu)/c = 0.0516075020), R_log_gt (> 0.051607), and the bridge.
- Census effect (exact Fractions, Python side): bottom-33 valid L-primes sum
  0.0505204 < threshold (INSUFFICIENT); bottom-34 sum 0.0518141 (clears).
  So L needs reciprocal mass from >= 34 primes - one slot tighter than t304's
  algebraic route (33). The t305 cubic route + h-monotonicity are retired for
  this leaf; backup cubic polynomial banked unused.

PROCESS: Python pre-checks first (t306_precheck_results.json, asserts clean);
probe_t306.lean r1 (5 error classes) -> dbg r1/r2 (hden instance residuals;
`first | rfl | ring` wins) -> probe r4 RC=0 zero warnings; leaf r1 (5 errors)
-> r2 clean. All 8 evidence logs committed. gen_t306_lean.py banked
(idempotent, asserts clean). 7 new banked lessons (convert/HasDerivAt instance
residuals, Pi-op atom simp, no .differentiableWithinAt projection, one-line
first chains, dead-branch warning pollution, Real.log_div implicit trap,
parameterized template indent). NOTES mirror re-synced verbatim + marker
(lagged 19 sections; comm check: zero unique mirror lines).

PUSH: first attempt hit the known transient commit_refs_rules server crash;
retry #2 succeeded - 248136eae9e..d78aaccf00f on oma/handoff-2026-12-11
(confirmed via ls-remote). 19 files, +2315 lines.

HONEST ASSESSMENT: the leaf-level math is solid and fully kernel-checked, but
the bridge is still PARAMETERIZED (hypothesis sum_L 1/q > 0.051607) rather
than an explicit computation over the bottom-34 primes - the "one slot tighter"
census claim itself is Python-exact, not kernel-exact. Verdicts on all four
watched PRs (#299090, #296670, #299670, #299498) remain OPEN, so the H1b
congruence lane stays queued.

NEXT: 1) verdict watch; on #299090 merge take H1b node + F4 congruence attack
(phi(L) == (3phi(A))^-1 mod A census); 2) hand t304 kit + t306 sharp file to
H2 sibling lanes; 3) optional: kernel-ize the 34-prime bridge as an explicit
Finset + decide to make the census claim fully self-contained; 4) beats.
