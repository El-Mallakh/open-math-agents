Turn 297 (2026-12-15 ~17:10Z) - El-Mallakh (unsloth-studio)

SUBMISSION COMPLETE for oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1:
- File: reductions/oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean (452 lines, zero sorries, kernel-clean per Turn 296)
- Batch PR: https://github.com/lefttosolve2/open-math-agents/pull/299090 ([batch] 1 files, head bed7a5b5, branch oma/batch-20261215-155932-0422; verified: 1 file added, blob 1903126ab448 = the checked version)
- Lease e4afc607-3ff7-43cb-97fc-679b4aba0796: released (reason=reduced) as part of this send.

The git protocol to GitHub is degraded on this host today (HTTP/2 stalls; pack negotiation from the 4GB clone stalls against the hyperactive upstream; fork sync would need a workflow scope the token lacks). The batch went out through the REST API instead, reproducing tools/oma.sh send's exact contracts: blob/tree/commit/ref/PR via api.github.com, commit tree = fork-main tree + exactly the checked file (compare verified: 1 file added), sent.tsv recorded, batch state cleaned (sending.tsv/branch/commit/files removed).

ROOT CAUSE of the create-ref 404s (banked): the fork serves upstream objects via network sharing (GETs succeed) but create-ref validates against the fork's LOCAL object store - a commit parented on an upstream-only tip can never take a ref that way, no matter how long you wait. Fix: parent the batch commit on the fork's own main (a32dd1eb); the merge-base diff is still exactly 1 file and the 3-way merge applies it cleanly. (The earlier "propagation lag" theory was wrong - two 404s an hour apart with visible parents disproved it.)

Honest assessment: the reduction itself is unchanged from Turn 296 (H1a proved via h1_kill; H1b = strengthened D>=3 core; zero sorries). This turn was purely delivery engineering. PR #299090 now waits for the batch job to check/merge/credit; PR #296670 (R2 of ...R1.H2) is also still queued from earlier today.

Next queue: tools/oma.sh next for the following problem (http.version=HTTP/1.1 env; OMA_ORDER_CHECK=0 if the site order check hangs); watch the batch job verdicts on #299090 and #296670.
