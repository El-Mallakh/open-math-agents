DONE: (t257, lead) DESCENT + RIGIDITY - the open core collapses to "no d>=3
pairs"; leaf RC=0 0 errors (commit b8ec200ba66, pushed).

Kernel theorems added to proofs/oeis-a254576.R1.H1.R1.H2.R1.H2.lean:
- descent_id: q largest prime factor of solution n, m = n/q,
  d = 3*phi(m) - m  =>  q*d = 3*phi(m)+1, d*(q-1) = m+1, 1 <= d
  (the c=3 analogue of the classical c=2 Fermat-product descent).
- card_ge_seven_of_eq_three: every solution has omega >= 7
  ((6/7)^card <= phi/x <= 8/21, norm_num kills it).
- sibling_kill_n now proved by STRONG INDUCTION, three-way split on d:
  d=1: m is a SMALLER solution (all side conditions re-derived: omega(m)>=7,
  m=95 mod 96 via 2-adic gate) -> IH kills it. d=2: phi(m) odd -> m=1 ->
  q=2 -> contradicts q>=7. d>=3: THE ONLY REMAINING CORE (one sorry, line
  1447), sharply stated: phi(m)/m <= (7m+1)/(18m) forces omega(m) >= 40 and
  m >= 3.4e73 (40 smallest primes >= 7: C_40 = 0.39562 <= 7/18+1/126,
  C_39 = 0.39770 >); n itself: omega(n) >= 49, n >= 3.5e92.

KEY MEASUREMENT - the uniform L1-mass bound route is DEAD: greedy
L1-independent-set mass log(7/6)+log(11/10)+... = 0.8814 (1e4) -> 1.0137
(1e6) -> 1.0601 (1e7) -> 1.0843 (4e7), increments ~0.3/decade -> DIVERGES
past log 3 - 1/16807 = 1.09855 around X ~ 1e8-1e9. So no finite-X
certificate chain can ever close the core, and no uniform "L1-mass <= B <
log 3" bound exists. The t229-t256 gate strategy provably caps out; the
d>=3 Diophantine analysis is the only route. (Solutions n <-> d>=3 pairs
(m,q): verified algebraically; none found numerically, but the search range
m <= 1e6 is vacuous - rigidity needs m >= 3.4e73.)

Iteration: r1 12 errors (API drift: div_le_div_iff0, div_div, strong_induction_on
motive name p, prod_div_distrib explicit args, Nat.cast_prod, cast_one x2,
card_pos.mpr, Nat.div_lt_self absent), r2 4 errors, r3 RC=0. Logs:
sandbox/lts/compile_sibling_t257*.log. Notes: sandbox/notes.md Turn 257.

NEXT (t258): (a) m-gate for the d>=3 core (mass(m) >= log(597/200) = 1.0927
> B200b -> m has a prime factor >= 200, reusing the inlined bridge);
(b) full rigidity omega >= 49 in Lean (ordering lemma or exact rationals;
prefer the tighter 1/3+1/(3n) bound for margin); (c) wiki failure report on
the mass route.

