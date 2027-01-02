T404 DESK NOTE - oeis-a014197.R1.H2.R1.H2 (El-Mallakh, lead)

HEADLINE: The parity shrink. R11's residuals R5/R6 both carried
not-4|x - and partner_double/partner_half close EVERY not-4|x world
by a parity case split. t403's routing parked them without trying.
The stub drops 12 -> 10 disjuncts (HthirteenDeep6): R5/R6 GONE.

PLUS two corner kills (t404 B-absorption probes, all phi identities
verified over grids a=2..10, c=1..6 BEFORE kernelization):
* R2's 3|x half closes for EVERY c via the NEW unitary family
  phi(2^a*3^c*13^3*157) = phi(2^(a+2)*3^(c+1)*13^4) (a>=2, c>=1;
  ratio 316368/316368 - the banked S4 core).
* R2's 7-only half closes for 7||x via
  phi(2^a*7*13^3*157) = phi(2^(a-1)*157*24337) (24337 = never-prime).
* R3 closes except the (v2=2, v3>=3) corner via F1/L2/F2 2-adic
  swaps (F2 uses the never-prime 13).
R1/R4 sharpen with and-4|x. Residuals now: old six + R1' (probe-dead
at absorption depth 2) + R2corner [4|x, not-3|x, 49|x] + R3corner
[not-8|x, 27|x] + R4'.

KERNEL: R12.lean, 800 lines, RC=0 zero sorry ZERO WARNINGS (8
rounds). 16 new decls, all standard axioms. Leaf 181 -> 192 lines,
warning profile identical to baseline.

BIGGEST LESSON BANKED: the omega-divergence trap - omega scans the
WHOLE context; with not-49|x, not-13^4|x, not-157^2|x, not-24337|x
in scope its residue case analysis diverges (800k heartbeats). Fix:
pure terms (Nat.sub_add_cancel (Nat.le_of_succ_le ha2)). Diagnosed
by mini-file bisection. Plus: totient_prime_pow spawns (k-1)
exponents (normalise after the chain); nested (x ▸ (y ▸ h)) fails
motive inference (stepwise rw [<- hC]); the last Or-disjunct gets no
Or.inl; a false "not-7|C1" (v7(C1)=1!) caught by sanity.

NEXT (t405): W4 families (already probe-verified: F3, e=1 c>=2,
e=2 157-lift, e=3 24337 family) -> kernelize, killing everything in
R4' except (v2=2, 13^3||x, 27|x). Then the 157^2/342733^2 corners
with 24337-absorbed bases.

PRs: #438994 (t403/R11) open; t404/R12 PR to follow on branch
red-a014197-r1h2r1h2r12-t404.
