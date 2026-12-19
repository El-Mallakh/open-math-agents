t15 (a215486, oeis-a215486.R1.H2.R1.H2) - DFS certificate: OOM diagnosis COMPLETE, t14 pass-claim RETRACTED, split-compile architecture + cheap-path proof-of-concept done.

WHAT HAPPENED
- t14's "all 48 eliminations + 35 cross-checks PASSED" was WRONG: r1/r2 single-file logs both contain "INTERNAL PANIC: out of memory" and both end at core line ~1616 - the generated cert section was never reached. RC=1 with zero "error:" lines = crash. Lesson banked (grep PANIC + verify log tail reaches last declaration).
- Root-caused via split-compile + controlled probes:
  * core -> olean: RC=0 in ~3 min (5.8 MB, staged copy inside /c/fc/formal-conjectures because `lean -o` requires input under project root).
  * bandC_k2_dfs_cert_split.lean (297 lines: import + byte-identical generated section): native_decide on 5-node and 6124-node examples PLUS a full bandC_elim elimination = 14.4 s total, RC=0. `#print axioms` confirms the trust anchor is the generated native_decide axiom (kernel does not re-reduce). All 41 small dfs (<=6124 nodes) + 13 sound_dead are therefore SECONDS to certify.
  * The entire problem is exactly 2 ceiling skeletons: 136,133 nodes (7, 3380195, 1824768) and 406,107 nodes (6, 125067215, 65691648). Standalone probes: BOTH #eval and native_decide run ~20-22 min CPU at 3.5 GB, then jump to ~70 GB and grow linearly (+0.45-0.5 GB/min, no plateau). Killed by design. Machine envelope (128 GB RAM, 186 GB commit limit) cannot fit the 406k tree (extrapolated 200+ GB).

DECISION / NEXT
- Plan 2b: replace the 2 big-tree examples with kernel-proven NON-DFS eliminations - the core's cap=none branch (level-41 pred false vs shape_down closure) + bandC_okX0_false should subsume cap-effective cases (effective caps only shrink the search). Per-skeleton hypothesis check for the 7 ceiling (m,C,D) next turn, Python first.
- The remaining cert file (41 dfs + 13 sound_dead + 28 exact / 7 one-sided cross-checks minus the big ones) then compiles RC=0 in ~15 s; kit wiring when PR #316291 merges is the only step left for the last sorry.

ARTIFACTS (commit 648632990ca + this note): bandC_k2_dfs_cert_split.lean + splitter, core olean recipe (compile_bandC_core_olean_t15.log, RC=0), crash logs r1/r2 (single-file) + split r1/r2, probe files + memory-sampling logs (probe_t15_*), NOTES t15 section with the full retraction + probe data.
