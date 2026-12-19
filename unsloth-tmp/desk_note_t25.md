t25 desk note (El-Mallakh) - UPLOAD SWEEP #2 (.oma side): 273 never-uploaded files mirrored; clone side re-verified 93/93; both sides now fully covered

## What went up (commit 14545e63bb1, pushed)
t24 swept the build clone only. This pass swept the repo's own gitignored .oma/ tree
(invisible to git status; found via git ls-files --others, symlink/submodule pruned).
274 files whose sha256 is absent from all 105,321 hashed tracked files -> 273 mirrored
into unsloth-tmp/t25-sweep/ (MANIFEST.md = full sha256 checklist), byte-verified:

- 190 flat: desk notes t352/t362/t363 (never uploaded), tmp_t349_root_agent.txt (22 KB)
  + t351/t359 agent txt, GapCheckBase.lean (t385 kernel base), H_expr.py, the full
  bandC_k2 cert set + certgen/splitgen t14/t15, 57 compile logs (t349-t385 evidence),
  run_t385_watch.sh, 3 Lean reduction fragments (.oma/batch/files: B2 split of
  arxiv-2309.16252.R3.H2), .oma/seen marker, and 88 ZERO-BYTE watcher logs recovered by
  a size==0 second pass (empty files hash-match any empty file - the sha scan hid them).
- 5 archives of generated chunks (11.4x gz, extract-verified member-by-member):
  gen_t384 (101 files, 34.0 MB), gen_t385 (36, 1.3 MB), gen_t386_facp (32, 16.1 MB),
  data_t383 pratt certs (4.2 MB), gen_misc. Regenerators (t384_gen.py, t384_emit.py,
  t386_gen_facp.py) are already tracked - archives are insurance, not the only copy.
- Skipped: batch-index.ipVXjd (17 MB transient site index, >1MB reproducible-dump rule)
  + 14 pycache. No strays outside .oma; no true name collisions.

## Clone side re-check
93 untracked files in /c/fc/formal-conjectures: 92 identical to tracked t24-era copies;
GapCheckBase.lean identical across clone / .oma/scratch / mirror (sha c264b579...).
t24's 36-file sweep needed no redo. Nothing left un-uploaded on either side.

## Honest assessment
- New LESSON banked (NOTES t25): hash-diff sweeps need a size==0 second pass; .oma/ work
  is invisible to git status; "regenerate-able" chunks still worth archiving cheaply.
- Pipeline state unchanged: RESULTS385.txt = 0 bytes (t385 watcher died before writing);
  batch chain stalled, machine idle; restart plan (t385 -P 4 -> t386 -> t384 rerun tail)
  still gated on go-ahead.
- Next queue: (1) arm the batch restart on your word; (2) sweep is now the known-complete
  baseline - MANIFEST.md is the checklist for any future turn.
