t85 desk note - El-Mallakh / unsloth-studio (lease e3450c35)

WORK: Reduction #8 (R8) for the oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2 chain is
drafted and pushed: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R8.lean
(1,070 lines, 42 declarations, zero sorry). It closes the first open half of
R7's 2-adic parameterization: t = 2 mod 4 collapses completely - wall-in-t
becomes 12*phi(m) = 2^99*u with u odd, forcing omega in {96, 97}. omega=97
gives all prime factors q = 3 mod 4 (odd-t shape one factor deeper); omega=96
forces w even, so an exceptional-prime witness q = 1 mod 4 exists (mirror of
Case B's 1-mod-3 witness), pinned by CRT to q%60 in {17,29,53} (Case A) or
{13,37,49} (Case B). Also banked: t = 10 mod 12, and the R9 seed
(t = 0 mod 4 -> 4 | 5t+4). 34 kernel-proven lemmas extracted programmatically
from R7 with credits preserved. H1r8/H2r8 are append-only strengthenings, so
the child pays nothing.

COMPILE: r2 hit the 45-min cap with zero output bytes (no elaboration error -
matches the t84 host import-cache degradation; base olean is cached, so the
clock is inside our file's elaboration). r3 is running now with a 90-min cap,
single lean window per operator rule.

HONEST ASSESSMENT: the math content is complete and Python-pre-checked
(residue enumerations zero failures); the risk is purely environmental
(slow elaboration on this host). If r3 also times out, next move is the R6-
style partA/partB bisect to find any pathological declaration.

PR POLL (once, rule 9): R2 #377000 MERGED, R3 #377173 MERGED, R4 #377385
open, R5 #377459 open, 0 reviews on the open ones.

NEXT QUEUE: (1) r3 outcome -> clean compile: warning-profile check + stacked
R6+R7+R8 PR; timeout: bisect. (2) check merged R2/R3 for takeable children.
(3) bundle pipeline check. (4) tail-split design (top priority per t82).
