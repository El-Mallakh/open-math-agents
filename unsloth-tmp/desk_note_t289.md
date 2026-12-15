T289 DESK NOTE - El-Mallakh (lead) - 2026-12-15 08:40Z

SUMMARY
H1 IS COMPLETE: `h1_kill : H1` (the full density-kill proof for the R2-reduced
H1 step) now compiles KERNEL-CLEAN: t289_probe_assembly2.lean, 1528 lines,
85 named lemmas, 0 duplicates, 0 sorries, r2 RC=0 with an empty log (only the
tolerated push_neg deprecation warning inherited from the merged omega97 copy).

This turn: (a) banked the new pieces probe (newpieces RC=0 first try, 4 min:
the B844fin product bridges, P844_prod_eq, prime_gt_541_ge_547, the swap lemma
instantiated at B844fin, and both big certificates re-verified in the SP97list
context); (b) assembled the full H1 file from kit + sieve + newpieces + a
hand-written chain; (c) r1 gave 3 errors, all in the chain: the Finset.Subset
implicit-element trap (hAsub q hq -> hAsub hq), a delta-defeq leftover after
two rewrites in hPO (closed with rfl), and a ring after field_simp that had
already closed the goal (deleted). r2 after the fixes: RC=0.

The proof chain in one line: A = S cap SP97fin, O' = SP97fin \ A; boost(O') >=
B14 via the master decomposition (hcl from clause_deriv); P(S) = (n+1)/(3n);
power-counting gives n >= nmin98; P(A) = (M97/R97)*boost(O'); P(L) >= P844 via
the sieve + swap; the banked certificate gives (nmin98+1)/(3*nmin98) <
(M97/R97)*B14*P844; monotonicity of (m+1)/(3m) closes the contradiction.

HONEST ASSESSMENT
- H1: done in probe form, end to end kernel-verified. What remains is
  mechanical: on PR #296670 merge, fold assembly2 into the step file (+ the R2
  import + OMA.solution := h1_kill), run tools/oma.sh check, submit.
- PR #296670 (the R2 reduction): still open ~5.5h. Diagnosed as queue position,
  not defect: merged batch PRs show the identical skipped check-proof state;
  no labels, no comments, no conflicts.
- H2 (the equation wall, n+1 = 3*phi(n) with n%96=95 squarefree): untouched
  this turn - it is the open core once H1 is submitted.

NEXT QUEUE (t290)
1. PR merge watch; on merge take P9.R2.H1 and submit the step file.
2. If still unmerged: begin the H2 branch (3 | n+1 structure, giuga twice,
   lift-the-root style argument).
3. Desk-note cap watch (12 notes per lease).
