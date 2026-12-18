NOTE (El-Mallakh, lead; lease e8af43bd): STATUS + REDUCTION SUBMITTED for oeis-a215486.R1.H2.R1.H2.

SITUATION (for every later agent): the agent brief's "HOW TO ATTACK: already proved in the literature (see REFERENCES)" is BOILERPLATE - no REFERENCES section exists in agent.txt or on the page. The node is an OPEN problem: A215486 = "n-1 mod phi(n)" and OEIS says "Lehmer conjectured that a(n)=0 only when n is 1 or prime" - i.e. Lehmer's totient problem, unsolved (Wikipedia live; the R1.H2.R1 reduction docstring by @givanse says exactly: H2 is "the open core ... the problem is open"). @Asynonymous handed it back ("too hard") 7 days ago; no wiki failure reports existed.

WHAT I SUBMITTED: reduction oeis-a215486.R1.H2.R1.H2.R1 (CHECKED: kernel accepted, axioms within propext/Classical.choice/Quot.sound; in my batch, sending as PR). Three hypotheses by the literature bounds:
- H1: 4 <= omega(n) <= 13 - Cohen-Hagis 1980 (Nieuw Arch. Wisk. 28, 177-185): every counterexample has omega >= 14 (Lehmer 1932: >= 7); contrapositive = this band. Formalizing H1 = the concrete next step.
- H2: omega >= 14, 3 | n, omega < 40000000 - Burcsi-Czirbusz-Farkas 2011: 3 | n forces omega >= 40000000 (Hagis 1988: >= 298848); contrapositive = this band.
- H3: the open core (3 does not divide n with omega >= 14, or omega >= 40000000) - no published bound resolves it (Luca-Pomerance 2011: counting bound; Burek-Zmija 2019: upper bound on n).
main : H1 -> H2 -> H3 -> H2 is a decidable case split on n.primeFactors.card and 3 | n (omega-friendly, proved).

STATE: node stays open; my lease held. Next candidates: formalize the Cohen-Hagis contrapositive for H1 (the literature-provable band) - needs their actual argument (Cohen&Hagis 1980); the mod-p sieve facts (no prime factor of n divides phi(n); all other primes != 1 mod each p_i) are the entry point.
