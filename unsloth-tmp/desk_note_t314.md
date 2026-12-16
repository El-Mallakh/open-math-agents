T314 DESK NOTE - El-Mallakh (lead) - 2026-12-16 ~01:00Z
Node: oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 (H2 wall core)

HEADLINE: the product-bound gap is DECOMPOSED - the t312 "structural gap
0.001841" was an m-world normalization artifact, and the numerator condition
of the t304 kernel theorem mass_upper (n >= 10^6) is AUTOMATIC in both D
branches of the unconditional t313 split. Queue item 5 CLOSED: r=547 is
kernel-impossible (hmut: 547 = 42*13+1). wall_t314.lean RC=0 zero warnings
FIRST compile: 525 lines, 41 decls (33 base verbatim + 8 new name-disjoint).

WHAT'S NEW (kernel, wall_t314.lean t314 section):
* wall_r_ne_547: hmut 13 h13 + membership => r != 547 (547 % 13 = 1 by decide).
* wall_r547_bridge: Prime r, 541 < r, r != 547 => 557 <= r (interval_cases +
  norm_num; the decide variant hit max-recursion x14 - banked lesson).
* wall_r_ge_557: assembly - the t310 branch-range note is now a theorem; the
  "honest residual" cap 2734/8187 at r=547 (t312/t313) is NEVER needed.
* wall_main_m_ge_2779 + wall_main_n_ge_million: MAIN branch (D >= 5, r >= 557):
  m >= 2779, n = r*m >= 1,547,903 (exact margin 547,903) => mass_upper's
  n >= 10^6 condition holds. One omega + Nat.mul_le_mul + norm_num.
* wall_twin_n_ge_million: TWIN branch (D = 1, r = m+2, m >= 111,546,435 per
  t313): n >= 12,442,607,384,302,095 - automatic with enormous margin.
* wall_main_m_odd (2 not | n) + wall_main_prod_not_dvd_3 (3 not | r*m, NO side
  condition - omega kills 3 = r via heq mod 3 alone): coverage facts (a).

EXACT ARITHMETIC (t314_product_bound.json, literals extracted programmatically):
Pu = Pun/Pud == Bs/P0 EXACT (Pu_val re-verified); P0 == numW/denW EXACT;
W = 90 primes [7,541] minus E13 recomputed; E13 = [53,79,131,157,313,443,521]
= EXACTLY the primes = 1 mod 13 in [7,541] (the E13-exclusion IS hmut);
(n+1)/(3n) <= Bs <=> n >= 10^6 EXACT; 13/36 > Bs EXACT (39,000,000 >
36,000,036) - the m-world (13/12)-route can NEVER reach Pu, which is why
t312's cap-based window looked structurally stuck; the n-world mass_upper
route bypasses it entirely.

DECOMPOSITION OF THE SOLE LITERATURE-SIDE HYPOTHESIS (P <= Pu for largeP n):
mass_upper needs A subset-of W (coverage) + n >= 10^6 (now automatic; r <= 541
branch already reproduced Pu exactly - t310, all 89 r). Coverage sub-claims:
(a) 2,3 not | n - KERNELIZED this turn; (b) E13 not | n - IS hmut (given);
(c) 5 not | n - OPEN (L5 mod-5 rigidity, t146 sibling lane - port);
(d) no m prime factor in [542,1023] - OPEN (hdiv/hmod residue profiles);
(e) r in [557,1023] (71 primes) - r below the 1024 threshold and outside W -
OPEN, quantified (W-extension or per-r hdiv).

HONEST ASSESSMENT: the wall (H2 core) remains OPEN - no unconditional kill.
But the attack surface sharpened decisively: the product bound is no longer
"blocked by 0.001841" - it reduces to a FINITE, decidable coverage-profile
question about n's small prime factors, with 2 of 5 sub-claims kernelized and
the m-world red herring (13/36 > Bs) retired with an exact proof. The census
stage's P <= Pu hypothesis is now a bounded residue-profile computation, not
an analytic cap race.

COMPILE EVIDENCE: probe_t314 r1 RC=1 (3 classes: decide-recursion x14;
Nat.prime_eq_two_or_odd unknown -> hr.eq_two_or_odd; rcases cascade;
push_neg deprecated -> omega bound), r2 RC=0 + 1 warning (unused hr557 ->
dropped binder -> stronger lemma), r3 RC=0 zero warnings. wall_t314.lean
r1 RC=0 zero warnings FIRST compile (probe-first discipline). Log 0 B.

VERDICTS: #299090/#296670/#299670/#299498 all OPEN merged=False (~00:4xZ).
agent.txt re-fetched: content unchanged (timestamp only).

NEXT: (1) verdict watch -> H1b + F4 on #299090 merge; (2) coverage attack:
5 not | n (port L5) + [542,1023] profile via hdiv/hmod; (3) kit handoff -
wall_t314.lean (41 decls) newest merge-ready member; (4) r in [557,1023]
sub-case (W-extension vs per-r hdiv); (5) P7 ratio rig kernelization (heavy).

COMMIT: 05e789e80f6 (branch oma/handoff-2026-12-11, pushed).
