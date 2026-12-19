t13 - bandCRec_sound PROVEN: bandC_k2_dfs_core.lean RC=0, 1593 lines, ZERO sorry.

RESULT: the generic soundness core for the last 48 Band-C k=2 skeletons is now
complete. bandCRec_sound (fuel-induction over the DFS) is fully proved:
  forall fuel i prev P Q, m-1 = fuel+i -> 1 <= fuel -> i+fuel <= bandCG.length ->
  (bandCRec m C D fuel i prev P Q).1 = true -> ¬ BandCNodeSol m C D fuel i prev P Q.
Every prune branch of the search is contradicted by the matching necessity lemma
(k=0 -> r_nec; cap=none -> level-41 pred vs downward closure; okp-lo-false -> head
passes okp; lo>X0 -> okX0_false via shape_down; lo>min bnd cap -> dual bsearch
bounds), and the final scan branch computes the recursion value (hstep) and runs
the shared tail hfinal: leaf level closes by bandC_leaf_no_sol, recursive level
rebuilds the child NodeSol (gap descent, G-descent via bandCG_step, hinv' via the
(G-1)x <= (x-1)G sub_mul argument) and applies ih. New helpers: bandC_nG_pos,
bandC_prod_ge_41, bandC_next_ge. bandC_elim passes the level-link (by omega).

HONEST ASSESSMENT: r9..r15, seven compile rounds (7/6/13/7/11/1 markers -> RC=0).
The dominant error class this turn was Bool cases/rcases semantics: `cases h : e`
motive-abstracts the target (false-branch goal is `false = false`, closed by rfl,
not by the equation hypothesis), constructor order is false-first everywhere, and
`rcases h : e with _ | h` silently binds nothing in the first bullet (unknown-
identifier cascades). Also: bandCG_step takes Nat.Prime of the UPPER witness;
Option.noConfusion fails motive inference on `none = some cap` (use `cases hex`);
200k-heartbeat whnf walls in the giant context -> maxHeartbeats 4000000 + narrow
rewrites instead of simp_all. A scope bug (hxcap proven inside one hhi bullet,
consumed by the other) was fixed by hoisting; the bandCapAt if-chain was verified
against the definition (pred 10^6 = true forces cap = 10^6, contradicting hclt -
this is exactly what makes the cap<10^6 branch prove pred 10^6 = false, the hph
argument bandBsearch_spec needs). All lessons banked in NOTES t13.

RITUAL: commit 1c87ec4b7d8 pushed (c21f6e79c93..1c87ec4b7d8; first push hit the
transient remote commit_refs_rules error, retry went through). Mirror:
.oma/scratch/bandC_k2_dfs_core.lean + compile_bandC_core_r15.log. Evidence logs
r8..r15 committed. Warnings: 2 cosmetic unused binders (hC/hD in bandC_elim).

NEXT queue: (1) 48-example certificate generation (node-count cross-check vs JSON:
41 exact, 7 >=) + compile; (2) kit wiring when PR #316291 merges - wire
bandCRec_sound + the k=2 death certificate into
proofs/oeis-a215486.R1.H2.R1.H2.R1.H1.lean and discharge the last sorry;
(3) optional: extend the certificate with the DFS exhaustion as a machine-checkable
Bool computation.
