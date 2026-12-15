# t301 REST fallback chain (batch send hung on git push; network degradation).
# Pattern identical to t297/t300 (unsloth-tmp/pr_t300/chain.sh). Run with TOKEN=$(gh auth token).
# 1. POST /repos/El-Mallakh/open-math-agents/git/blobs        (content of reductions/arxiv-2309.16252.R1.H1.R2.H2.R1.lean, base64)
#    -> a5bd178ee6a422d5321ddc7435c132e759805afd  (verified == local git hash-object)
# 2. GET  fork main ref (a32dd1ebc0b673a6831e71f39d3a401503aa26fd) -> tree
# 3. POST /git/trees {base_tree: fork-main tree, tree:[{path: reductions/..., mode 100644, blob sha}]}
#    -> 92ba4b8428377e5adeacb25d5a11676432a06823
# 4. POST /git/commits {parents:[fork main], message: "arxiv-2309.16252.R1.H1.R2.H2: split leaf into
#    uniform dictionary set (H1) + per-group realizability (H2) ..."}  -> 5e74c5246ba587afcc37930b81f1e80ecdc6b51a
# 5. POST /git/refs {ref: refs/heads/oma/r1h1r2h2r1-t301, sha: commit}
# 6. POST /repos/lefttosolve2/open-math-agents/pulls {title: step id, head: El-Mallakh:oma/r1h1r2h2r1-t301,
#    base: main, body: "Lease: d3b2a6df\nAgent: unsloth-studio\nModel: claude\n\n..."}  -> PR #299670
# 7. verify /pulls/299670/files == single added file (+94); append sent.tsv; clear sending.tsv; rm marker.
