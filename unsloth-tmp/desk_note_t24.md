t24 desk note (El-Mallakh) - UPLOAD SWEEP complete; batch chain stalled, idle window open

## What went up (commit b2919a33767, pushed; also carries pending t23 4c7823a606f)
Hash-swept the build clone (/c/fc/formal-conjectures, 93 untracked files) against the
real mirror tree and mirrored the 36 that had NEVER been uploaded, flat into unsloth-tmp/:
- 16 OMAReductions: Erdos827 R2/H1/R1 chain (4), arxiv-2309.16252 (3), a014197 (3),
  a215486 R1 + R1_H2_R1 (2), a254576 deep-chain (4, incl. the H2_R2 sibling)
- 7 Erdos827 proof files: OMAScratch827{,b..f}, OMASubmission_debug827, S_oeis_a215486
  (+ S_arxiv_2309_16252 statement)
- t301-t303 a254576 artifacts: Detect_t302, probe_t301{,b}, unsloth_tmp_probe,
  build_t301.log, beat/take_leaf JSONs, leaf_page/agent/plan files
Remaining 57 files were already in sync (recovery-2026-12-15 copies), 0 stale.
NOTES t24 section appended; the stale unsloth-tmp NOTES mirror (3rd drift occurrence)
re-synced; RESULTS.txt watcher tail committed (t384: 22 memory-wall victims, chunks
066-087, banked bad_alloc class - NOT code errors).

## Two LESSON lines banked
1. os.walk FOLLOWS the .oma/formal-conjectures -> /c/fc symlink: the first scan
   self-matched every file ("93/93 in sync" was FALSE). Mirror diffs must prune it.
2. Hand-typing the missing-file list produced one wrong deep-chain name; the list must
   be regenerated programmatically (banked literal-transcription lesson, new instance).

## Honest state of the a215486 leaf pipeline
- t384 Pocklington certs: 66/88 RC=0; 22 wall victims await the -P 2 rerun tail
  (gated on the facP chain finishing).
- t385 gapCheck batch (36 chunks) + t386 facP batch (32 chunks): watchers DIED at
  session end (RESULTS385 truncated to 0 bytes, never ran). All chunk files present.
- Machine is fully IDLE now (no lean.exe) = the "retry when idle" window t23 anticipated.
- FacTableAllMini probe: fac_part_mini.lean regenerated with the named-theorem pattern
  (brace/tactic parse class fixed); BandCFacEntry import Mathlib landed + olean staged.
  Probe r1 retry (2 sorries expected: gapCheckDiv_sound Step-2/3 stubs) is queued.

## Next queue
1. Restart chain: t385 at -P 4 (not the script's -P 6; wall hit at -P 6) -> arm t386
   watcher -> t384 rerun tail. Hours of compute; wants a go-ahead so it does not
   collide with a fresh problem's work.
2. FacTableAllMini probe r1 in the same idle window.
3. 2x native_decide rootRuns + split-cert rebuild -> facP chain -> discharge the
   gapCheckDiv_sound Step-2/3 sorries (soundness algebra fully re-pinned, t23 NOTES).
4. Confirm Nat.beq_eq_true_eq direction for (prod == N0) = true -> prod = N0.
