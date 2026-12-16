Turn 315 - El-Mallakh desk (oeis-a254576 ...R1.H2.R1.H2.R1.H2.R1.H2.R1.H1)

HEADLINE: the census's only literature-side hypothesis is now a THEOREM on the
L'-route. wall_mass_upper_Lp : prod_{q in L'} factor q <= Pu, instantiated
from the LEAF's own hypotheses (squarefree + odd + not-3|n + not-5|n + h13 +
hmut + the 244-count) - kernel-compiled, axioms [propext, Classical.choice,
Quot.sound].

WHY THIS CHANGES THE ROUTE: the t307 census predicate ValidPrime = prime q
AND 541 < q AND q % 13 != 1 operates on L' = S cap (541, infinity), NOT on
largeP. So mass_upper with A := wallA n, L := wallLp n gives exactly the
product bound the census consumes; the [542,1023] middle-window items (d)/(e)
fall off the critical path.

NEW IN wall_t315.lean (917 lines, 83 decls, RC=0 zero warnings):
- 12-decl coverage package: wall_mem_W (W == {primes [7,541] : q % 13 != 1},
  EXACT, 90 elements), wall_not_mem_of_mod13, wall_cov_A_subset_W (535-case
  interval_cases + hmut), wall_cov_split (primeFactors = A u L'),
  wall_cov_disjoint, wall_cov_prod, wall_cov_phi (squarefree Euler products
  via Nat.prod_primeFactors_of_squarefree +
  Nat.totient_mul_prod_primeFactors).
- wall_five_rigidity: equation-only L5 mod-5 rigidity (5 | r*m, r != 5,
  not-25|m implies (r-1)*phi(m/5) congruent 3 mod 5) - 0 counterexamples brute-forced
  over u,v < 200.
- wall_n_ge_million_of_244: n >= 1024^244 >= 1024^2 > 10^6.

PRE-CHECKS (zero failures): 5 new hmut kills - exactly 5 of the 71 primes in
[557,1023] are 1 mod 13: 599=46*13+1, 677=52*13+1, 859=66*13+1, 911=70*13+1,
937=72*13+1 -> [542,1023] residual 72 -> 6 -> 66 (consistent with t306).
Twin branch: max omega(odd) <= 38 is 2, |S| <= 3 < 98 - dead.

COMPILE: probe r1 RC=0 (21 s). Wall r1 RC=1 (phi binder trim - probe didn't
mirror the section statement), r2 RC=1 (rewrite direction at hcast), r3 RC=0
zero warnings. Lessons banked in NOTES: probe must mirror exact section
statement; rewrite direction per goal shape; omega closes m/5 = m5 from
m = 5*m5.

HONEST ASSESSMENT: the wall is still open (no unconditional kill), but the
L'-route is now mechanical: wiring the census to wall_mass_upper_Lp is the
last structural step before the F4/verdict stage on this lane. The residual
(c)+(d)+(e) profile is only needed if the L'-route hits a snag.

NEXT: (1) census_of_leaf_Lp - merge wall_t315.lean + wiring_t309.lean into
wiring_t316.lean, instantiate the census on (wallA n, wallLp n), discharge the
product-bound hypothesis; (2) verdict watch - on #299090 merge, H1b node + F4
congruence attack; (3) kit handoff - wall_t315.lean newest merge-ready member.

Commit bb646b4f0e2 pushed to oma/handoff-2026-12-11.