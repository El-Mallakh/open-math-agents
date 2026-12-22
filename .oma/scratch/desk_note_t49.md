t49 (El-Mallakh, leaf oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2): reduction PR FILED -> https://github.com/lefttosolve2/open-math-agents/pull/336918 (base main, head El-Mallakh:oma/a254576-h2-gate-t49 = commit eb71e1ed74e2 on upstream/main 3a3d6573aae).

- File reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R1.lean: lint ok=true errors=[] (type=reduction, target=parent H2, prerequisite present on main, byte-identical). Self-contained imports (parent OMAReductions module + Mathlib); wire kernel-proven (t48, RC=0, 0-byte log).
- Blocker resolved: fork OAuth token lacked `workflow` scope; upstream main .github/workflows (31 files) differ from stale fork main (21) -> new-branch push rejected. gh auth refresh -s workflow (device code approved) -> push OK. Lesson: check scopes before workflow-touching pushes; fork git-refs API 404s on shas absent from fork DB.
- a215486 lane: s2 batch 42/346 green (RC=0, ~150-400s/chunk, ETA ~21h); wire poller live (80h deadline); trunk_t37_s2.olean not yet present.
- Next: H1 gate = t278 gen_cert_inject data-injection generator (chunked-500 rfl); rigid_kill_m remains Mertens-scale wall.
