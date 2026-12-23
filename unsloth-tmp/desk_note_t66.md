t66 (El-Mallakh, leaf oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2) - REDUCTION MERGED + H1 STEP ATTACK RELAUNCHED

REDUCTION PROOF STATUS - ANSWERED: done and merged. The reduction
reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R1.lean (59 lines: H1
large-factor gate via the t276/t277 dual-mass certificate route, H2 gated
core, zero-sorry wire main : H1 -> H2 -> parent H2) was filed as PR #336918
and MERGED into lefttosolve2/open-math-agents main at 2026-12-23T00:59:53Z.
Byte-verified on main this turn. The leaf now closes when both steps close.

STEP H1 (large-factor gate): registered on the desk (problem API returns the
statement) but desk/next still says not_found_or_solved - sync lag post-merge.
Work continues under the leaf lease; the proof route is the staged machinery:
kill_all_small via certificate duality (W=U_i over all 101,325 admissible
nodes, Btilde 0.85590 < forced weight 0.87547, Python-certified t64) +
gate_kill_t57.lean assembly (64 bounded decides + 3 sorries, plan inline).

DEPENDENCY CHAIN (verified from gate_kill_t57.lean imports): the gate needs
OMA.MasterC0..C31 AND OMA.A254576WireTailT56 oleans. Status:
- tail r3 LAUNCHED this turn on the fixed file (file-level maxHeartbeats
  400000000 / maxRecDepth 2000000 + angle-bracket fix; the t65 cascade root
  cause was the LCNF timeout on the 14k-element record literal). Single heavy
  job, 6h timeout, log scratch_stage/stage_tail3.log.
- masters: the 3167-leaf by_cases dispatch trees are elaborator-pathological
  (canary r2: 76 GB RSS, 37 min, std::bad_alloc). REDESIGN SPEC banked:
  per-500-node segment theorems using the proven inject t50 List.all rfl
  pattern + shallow assembly; regenerate via gen_gate_assembly_t57.py patch;
  stage one at a time (memory-wall rule).
- cache: CycleGraph olean intact + import test compiles - the 00:02 probe
  failure was transient OOM-storm IO; no cache repair needed.

NEXT: tail r3 RC -> #print axioms -> generator patch (segment masters) ->
serial staging -> gate compile (decides first, then the 3 sorries: exp-bound
norm_num attempt, truncation fallback) -> take step H1 when the desk opens it
-> submit the H1 proof. Step H2 (gated core) remains the Mertens-scale
research wall; the J=35217 certificate strengthens but does not close it.
