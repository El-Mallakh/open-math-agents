T296 - REDUCTION LANDED + LINT-CLEAN (turn 2 of the 3-turn mandate, banking now):

The H1 obligation of leaf ...R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 is now split, in a
kernel-compiled 452-line reduction file (reductions/oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean,
0 sorries, compile RC=0 zero warnings, lint ok=True):

H1a = the <=844 density kill, VERBATIM h1_kill (t289 bank, RC=0, riding PR #296670) -
      closes by port, nothing new to prove.
H1b = the D>=3 core, STRENGTHENED: carries the two rigidity facts the descent preserves
      exactly at every level - 13 in primeFactors of every cofactor (new kernel lemma
      thirteen_mem_cofactor) and L1-independence on the cofactor's primes (L1_cofactor).
      The leaf's 244<=#filter(1024) bound is provably NOT carryable (drops <=1 per D=1
      descent) - recorded in the file header as a finding, not a gap.
wall_step_str/wall_str = t293's banked wall adapted to thread the rigidity through the
strong induction; main : H1a -> H1b -> parent.H1 is the 4-line case split. No sorry
anywhere, so it passes the axiom audit that killed the sorry-file route.

BONUS for the sibling lane: the strengthened core gives t266-t269 three extra constraints
for free - no prime factor === 1 [MOD 13], 12 | m+D, m === 0 [MOD 13].

HONEST ASSESSMENT: H1b is still open (it is the wall's real content - the mass-counting
route is dead by the t295 pre-check: density-feasible instances exist, so the kill must be
arithmetic descent). What landed is the SHARPEST form of the residual: everything provable
by inheritance is now in the hypotheses. Stale-reduction-copy lesson re-confirmed and fixed
(parent module re-fetched from PR #273193 raw, builds RC=0).

NEXT: submit via oma.sh (needs gh auth - may still be down; reduction is banked in git +
this note regardless). If auth returns: check + submit the leaf, and open the strengthened-
core H2 leaf for the sibling lane.
