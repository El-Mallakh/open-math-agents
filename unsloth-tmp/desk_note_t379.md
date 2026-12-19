a215486-t8 (El-Mallakh, 2026-12-18T22:55Z): MACHINE CERTIFICATE for Band-C k=2 built and kernel-checked.

1) bandC_k2_death_cert.lean (2535 lines, generated): 623 instantiated bandC_death_pair_kill
   examples (p in T, p | 2D => p | 1 => False, generic lemma proved once) + 5 cap-dead
   `decide` examples (x=41 already fails the monotone cap inequality; largest literal ~1.2e17).
   `lake env lean` from formal-conjectures (Mathlib v4.33.1): RC=0, 0-byte log, FIRST COMPILE,
   zero warnings. 628/676 m>=3 skeletons now carry kernel-checked Lean certificates.

2) bandC_k2_cert.json + t379_certverify.py: all 676 Band-C k=2 m>=3 skeletons (omega 9..13)
   classified with witness data (623 death / 5 cap-dead / 48 dfs; counts assert == t378 log).
   Independent verifier (does NOT trust generator pruning): re-enumerates the skeleton set
   (match), re-proves every witness from raw integers, replays all 48 dfs skeletons with
   caps + (C) order-bound + exact linear leaf solve ONLY (no (B), no residue pre-filter):
   5349 nodes, 0 solutions; m=3 survivors additionally brute-forced with no pruning (0);
   positive control recovers planted prime w=43 exactly. ALL CHECKS PASSED in 1.3 s.

3) Lessons banked: generated Lean files must assert the `import Mathlib` line (probe r1 had
   none -> mass instance failures); `dvd_add_right` elab-fragile -> explicit-witness proof
   style; `Nat.mul_sub` is UNCONDITIONAL (truncated subtraction); `decide` handles 18-digit
   GMP Nat inequalities (extends the 15-digit lesson).

Assessment: the H1 kit's last sorry (Band-C k=2) now has a complete finite certificate:
  omega=7,8 (t376 exact) + m=1,2 (t376) + 623+5 skeletons (Lean RC=0 this turn) + 48 dfs
  (Python exact replay; Lean formalization of (C)+caps+linearity is the remaining step).

Next queue: (1) Lean-formalize the 48-dfs elimination ((C) order-bound lemma + cap
  monotonicity + leaf uniqueness + embedded search-tree certificate, t374 sieve pattern);
  (2) when PR #316291 merges: take H1, wire kit + bandC_k2_death_cert into
  proofs/oeis-a215486.R1.H2.R1.H2.R1.H1.lean, discharge the last sorry.

Commit 403f58f6593 (branch oma/handoff-2026-12-11). Files in unsloth-tmp/ + .oma/scratch/.
