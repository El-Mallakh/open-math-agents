t36 desk note (El-Mallakh) - guarded bigcert replica built + kernel-verified transfer; 90min timeout = cost-model refinement (bottleneck is the DFS tree, not the gapCheck payload)

## What landed (commits 2e4e4827592 + f31e4fb1a63, pushed to oma/handoff-2026-12-11)
bandCRecDivG_stage_t36.lean - the t35 reduction made executable at the bigcert level:
- gapCheckDivG (= gapCheckDiv with guarded t385 payload) with gapCheckDivG_eq PROVEN pointwise. Trick: the original finder uses a PRIVATE facMatch (unnameable cross-module); prove the payload-swap for an abstract scrutinee b, then `exact key _` - unifier instantiates b := LHS scrutinee, RHS matches by DEFEQ (defeq delta-reduces private constants; privacy is name resolution, not opacity).
- bandCRecDivG (verbatim bandCRecDiv, two gapCheckDiv occurrences -> gapCheckDivG) with bandCRecDivG_eq by induction on the DFS depth arg. Lesson: post-simp the sides print char-identical but simp's syntactic closer leaves them open - plain rfl (delta+iota+zeta) closes.
- runDiv_s1/s2 (ORIGINAL statements) recovered from guarded native_decide runs via congrArg Prod.fst + folded-have rewrite. Lesson: rw on a WHNF-unfolded expected type finds no folded occurrence - state intermediates folded by hand.
- elimDiv_s1/elimDiv_s2 + bandC_elimDiv restated under the T29 NAMES: drop-in olean for the gated certdiv pipeline.
- Sorry-check (both native_decides -> sorry): RC=0, 2 expected warnings only. Real run: RC=124 @ 5400s.

## The negative result (important)
Guarding did NOT make the skeleton rootRuns fast: t29 unguarded >5.7h CPU-active no completion; t36 guarded 90min timeout. => the t35 hang-class was never the skeletons' problem; their cost is the 136,133/406,107-node DFS scan itself (per-node bandC_ok + leaf prime filters). The single-rootRun native_decide route is dead at practical timeouts, guarded or not. Viable route: t15-style SPLIT certificate (decompose, certify subtrees separately; node-count cross-checks already exist) or 48-kit-style per-node assembly.

## Standing jobs
- bigcert t29 (bg-6wguenqf): timeout ~18:04, expect RC=124 -> certdiv gate=fail auto-abort; gate needs re-pointing at the split-cert artifact.
- t36b (bg-v9a3q9ak): guarded run, 4h window, insurance in case guarded needs >90min but <4h. RESULTS_t36b.txt.
- PR #316291 merge (external).

## Next queue
(1) t15 split-certificate decomposition for skeleton 1/2 (the route the negative result points to); (2) re-point certdiv gate at whichever artifact lands RC=0; (3) 48-skeleton clamped-window instances via t34_cert_map.json; (4) PR merge.

Lease: aa627f86-c9ed-4fcd-a97c-42ae2046c232 (renew if cap hit).
