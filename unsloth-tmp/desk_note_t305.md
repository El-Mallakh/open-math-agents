DONE: (t305) Analytic-corr sharpening PRE-CHECKED exact - F3 recovers R_log = 0.0516075 (t304's algebraic bound gave 0.0502515); c = 25023/25000 certified for all primes q >= 547; census reproduces t303's 0.05181 with 34 primes; push recovery via REST chain (receive-pack commit_refs_rules 500 x3 = server-side crash).

CONTEXT: t304's Lean kit (H2core_window_t304.lean, 295 lines, 17 theorems, kernel-ACCEPTED at pin v4.33.1, axioms [propext, Classical.choice, Quot.sound]; see the companion t304 note) used the ALGEBRAIC corr 547/546 = 1.001832 in F3, weakening sum_L 1/q >= 0.051608 (t303) to 0.05025. This turn certifies the ANALYTIC corr route in exact rational arithmetic (unsloth-tmp/t305_corr_sharpening.py, asserts clean, idempotent; alternating-series sandwich for log(1+x), K = 250/400, bracket width < 1e-100, zero float dependence):

1) h(q) := -q*log(1-1/q) = q*log(q/(q-1)) is DECREASING on (1,inf): h'(x) = log(x/(x-1)) - 1/(x-1) < 0 via log(y) < y-1 at y = x/(x-1) > 1. (Lean: Real.log_lt_sub_one_of_pos.)
2) h(547) = 547*log(547/546) ~ 1.0009151924 < c := 25023/25000 (margin 4.8e-6), hence -log(1-1/q) <= c/q for ALL primes q >= 547 - CERTIFIED.
3) Kernel-friendly route (no infinite series): cubic bound log(1+t) <= t - t^2/2 + t^3/3 on (0,1] (f = RHS - log(1+t), f(0) = 0, f'(t) = t^3/(1+t) >= 0 - one line of calculus); at t = 1/546: 547*(t - t^2/2 + t^3/3) ~ 1.0009151939 < c.
4) Recovered bounds, both exact and asserted: R_log = (-log Pu)/c = 0.0516075020... > 0.051607; clean form R_clean = (1-Pu)/c = 0.0502972666... > 1/20 (Nat-decide compatible). Gain vs t304's R_alg: +0.001356.
5) Census over valid L-primes (p > 541, p % 13 != 1; 547 and 599 excluded as 1 mod 13): R_clean -> 33 primes (557..769, sum ~ 0.0505204); R_log / 0.0516 -> 34 primes (557..773, sum ~ 0.0518141) - t303's "34 smallest valid primes give 0.05181" reproduced EXACTLY; bottom33 == first 33 valid primes (exact Fraction equality with t304_literals.json).

LESSONS banked: (a) t303's printed "0.051608" was 6-dp ROUNDING of 0.0516075020 - never assert against a rounded display (first run failed exactly this way: assert R > 51608/10^6); use 0.051607 / 0.0516. (b) receive-pack "fatal error in commit_refs_rules" = GitHub server-side hook crash; retry futile (3 attempts over ~6 min). REST chain blob->tree->commit->PATCH-ref via gh api is the recovery path; server SHAs differ from local (committer timestamp), trees identical - verify with git diff.

PUSH: t304 (b4b6351fd16) + t305 land via the REST chain this turn; server SHAs recorded in NOTES Turn 305.

VERDICTS ~23:2xZ (unauth API): #299090 / #296670 / #299670 / #299498 all still OPEN.

NEXT: 1) Lean port of the sharpened F3 (h-decreasing + cubic bound + R_log/R_clean theorems; reuse t304_literals.json); 2) verdict watch - on #299090 merge take the H1b node + run the F4 congruence attack phi(L) = (3 phi(A))^-1 mod A; 3) hand the t304 kit + this sharpening to the H2 sibling lanes via desk notes; 4) root lease beat.