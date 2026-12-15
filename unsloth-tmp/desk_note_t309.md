T309 El-Mallakh - WIRING CLOSED: the whole kit + leaf tie-in is now ONE kernel file.

Leaf: oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 (the 13-in-S branch kill, 1pt)

RESULT: wiring_t309.lean - 640 lines, RC=0 ZERO WARNINGS on the FIRST compile at
pin v4.33.1. = t306 analysis section VERBATIM (319 lines: factor/Pun/Pud/uPu +
10 analytic theorems incl. sum_lower_gt_decimal) + t307/t308 census+glue section
VERBATIM (245 lines: ValidPrime + census_card_ge_34 + R_to_Q + census_step) +
new t309 wiring section. 34 #print axioms lines, all [propext, Classical.choice,
Quot.sound] (big_subsumes: [propext, Quot.sound]), no sorryAx. Generator asserts
three-way zero name collisions + byte-identical mirror + idempotence.

NEW KERNEL THEOREMS (the tie-in):
- largeP n := n.primeFactors.filter (1024 <= .) - the leaf's large-prime set.
- valid_of_mem_largeP: h13 (13 in primeFactors) + hmut (mutual q % r != 1)
  => ValidPrime q for every q in largeP n (Nat.prime_of_mem_primeFactors +
  omega for 541 < q from the 1024 filter + hmut 13 for the mod-13 clause).
- census_of_leaf_mass: + the t306 R-side mass bound => 34 <= card (one
  census_step call).
- census_of_leaf_prod: + t306's product hypothesis (P = prod (q-1)/q over
  largeP, 0 < P <= Pun/Pud) => 34 <= card, via sum_lower_gt_decimal. The
  PRODUCT BOUND is now the ONLY literature-side hypothesis for the census
  stage.
- big_subsumes: 244 <= k => 34 <= k (omega).

HONEST ASSESSMENT:
1. This leaf itself hypothesizes 244 <= card(filter >= 1024), which SUBSUMES
   the census bound of 34 - the kit's force lands on sibling nodes (the H2
   lanes) where the large-prime count is NOT a hypothesis.
2. H1's remaining work: (a) instantiate the product bound for the actual
   large-prime set, (b) the final contradiction n+1 != 3*phi(n) from
   hdiv/h2pow/hmod/hmut - both literature-side. Everything downstream of the
   mass bound is kernel: t306 -> t308 glue -> t307 census -> t309 wiring,
   all in one RC=0 file.
3. Audit this turn: Pun/Pud = 0.9496564599..., -ln(Pun/Pud)*(1092/1093) =
   0.0516077 - matches t306's R_log_gt constant (exact Python on the 164-digit
   literals).

TRAIL: probe_t309 r1 RC=1 (3 error classes; new lesson: `obtain <_, ->`
DISCARDS the filter bound - re-fetch it with an ascribed `have`, ascription
beta-reduces the predicate) -> r2 RC=0 zero warnings (axiom stubs); wiring r1
RC=0 zero warnings first try. Logs banked (compile_probe_t309_r1/r2.log,
compile_wiring_t309_r1.log).

VERDICTS ~22:5xZ (api.github.com, lefttosolve2/open-math-agents): #299090
(THIS leaf's R1-child batch) / #296670 / #299670 / #299498 all OPEN,
merged=False.

NEXT: 1) verdict watch - on #299090 merge take the H1b node + F4 congruence
attack; 2) attack the product bound via hmut/hdiv/hmod residue constraints
(candidate: density/counting argument on the t305-sieve valid primes); 3) hand
the complete t304-t309 kit to the H2 sibling lanes; 4) optional: the "34
achievable" witness construction.
