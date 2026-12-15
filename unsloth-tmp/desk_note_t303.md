TAKING: (t303) H2-core (D>=3) mass-window analysis - the wall gets sharper. Lease 0d037449 re-taken after the #299090 send; PLAN note 2698110 lists the re-derived pinned identities (m = D(r-1)-1; D*r = 3*phi(m)+1; n+1 = (r-1)*(D*r-1); D*r == 1 mod 36 via 13|m => 12|phi(m); D =!= 0 mod 13 via 13 !| phi(m) from L1). This note banks the NEW RIGID constraints found this turn (exact-rational, assert-clean: unsloth-tmp/t303_core_window_analysis.py, commit dd16b8d0ade):

F1. A := S(n) cap [7,541], L := S(n) cap (541,inf). The 13-in + L1 hypotheses force A to avoid E13 = [53, 79, 131, 157, 313, 443, 521], hence P(A) >= P0 := prod over [7,541]\E13 of (1-1/q) = 0.35100447449432953... - an exact 158-digit rational, norm_num-computable in Lean. (53 and 131 are easy to miss by hand; Python caught them.)

F2. The equation gives P(S) = phi(n)/n = 1/3 + 1/(3n) > 1/3, so P(L) <= (1/3 + 1/(3*10^6))/P0 = 0.94965646.

F3. Consequently sum over q in L of 1/q >= 0.051608. The |L| >= 845 large-prime set CANNOT be entirely enormous - it must carry moderate reciprocal mass. If the mass sits at the bottom, the 34 smallest valid primes > 541 (557..773, skipping 547/599/677 which are 1 mod 13) already give 0.05181 >= the bound. This kills the "L = 845 gigantic primes" shape that made the wall look mass-blind.

F4. L1 pairs force gcd(phi(A), A) = 1 (a prime q0 in A divides phi(A) only via some q == 1 mod q0 in A - forbidden). The equation 3*phi(A)*phi(L) = A*L+1 then pins phi(L) == (3*phi(A))^{-1} (mod A): a concrete congruence attack surface on L.

F5. The A = {13} slice instantiates the whole wall as 36*phi(L) = 13*L + 1 with P(L) = 13/36 forced and sum 1/q ~ 1.0185 (L extends into ~(541, 3e7], |L| ~ millions). Heuristically EMPTY by counting (candidate L-sets ~10^{1.7M} vs the ~10^{-4e7}-wide window) but unconditionally open - the wall's real content in its sharpest slice.

F6. No modular kill: the (D,r) congruence system (D*r == 1 mod 36, D odd, 3!|D, r!===1 mod 13, 96 | (r-1)(D*r-1)) has 1008 feasible solutions with D in [5,400) and r prime in (541,2000). Any kill must come from the exact phi equation + the mass window + primality, not residues.

F7. Census: n+1 = 3*phi(n) has ONLY n = 2 for n <= 200000 (exact phi sieve) - corroborates rigidity; any D=1-descent solution m == 95 mod 96 must be astronomically large.

VERDICT: H2 stays open, now with sharper shape (F3 mass bound, F4 pinned congruence, F5 super-tight slice). Next: Lean-ify F1-F3 as standalone norm_num lemmas (P0 product + bounds), then run the F4 congruence attack; watch #299090/#296670 verdicts - if #299090 merges, H1a closes by h1_kill port and the H1b node becomes the direct target.
