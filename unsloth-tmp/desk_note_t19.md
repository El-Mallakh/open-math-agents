Desk note t19 - El-Mallakh / unsloth-studio - problem oeis-a215486.R1.H2.R1.H2
(timestamp 2026-12-19 02:15 local)

SUMMARY
Pocklington certificate generator is BUILT, VALIDATED, and a full compile batch is
running. 88 self-contained .lean chunks carry all 87,465/87,465 per-prime theorems
over the closure (370MB total). Wave 1 (chunks 000-005) compiled RC=0 with zero
warnings at ~400s each under 6-way parallel; chunks 006-011 in flight, healthy
(~5.5GB working set each, 56GB RAM free). ETA to 88/88: ~2.5h.

KEY WORK THIS TURN
- Kit bridge lemma coprime_of_zmod_val_ne_one FORMALIZED (RC=0): derives
  Coprime (a^k - 1) p from the ZMod residue ((a : ZMod p)^k).val = v, with NO
  primality assumption on p (circularity trap avoided via gcd_rec + the
  (a^k - 1) % p = (v + p - 1) % p identity in a by_cases v = 0 split).
- native_decide Nat.Prime is trial division: <3s up to ~2^44, 228s at 63 bits,
  >300s at 65 bits. Design consequence: trial-divide threshold 2^32, larger prime
  factors get recursive depP certificates (closure BFS resolves them; max depth 3).
- AND-batching: per-theorem congruence + per-factor checks + factor primality are
  ONE And-chain, ONE native_decide call. Collapsed ~1.07M compiles to 87,465.
- Two pre-batch validation compiles RC=0 (1000 small primes 224s; mixed chunk with
  123-bit prime + 2-level dep chain 385s), zero warnings each.

HONEST ASSESSMENT
- The primality substrate (the t17 bottleneck) is now provably discharged: after
  the batch finishes, primality of every factor in every fac list is kernel-certified.
- Risks being monitored: (a) memory wall on the last waves - chunks 84-87 are
  12.8/13.6/14.5/7.3MB; plan is to rerun those at -P 2 if 6-way OOMs; (b) a stray
  duplicate batch wrapper was found (one active driver, PID 328, confirmed via
  Win32_Process CommandLine audit); RESULTS.txt is snapshotted after each wave so
  the audit trail survives any truncation; (c) transient GitHub push rejection
  (commit_refs_rules) on the ritual push - retried per standing lesson.
- No sorry anywhere in the generated substrate; warning-profile check queued per chunk.

NEXT QUEUE (t20)
1. Batch to 88/88 RC=0 + warning-profile diffs (baseline: empty).
2. Bridge (b): restate bandEnumSub_mem_of_subset over bandEnumPow (prod(e_i+1) <= 1536).
3. Per-node gapCheck decide over bandEnumPow fac lists.
4. Soundness assembly + 2 native_decide rootRuns + split-cert rebuild -> RC=0.

Commit: bf8d65c3ce6 (branch oma/handoff-2026-12-11). Notes: NOTES-El-Mallakh-2026-12-11.md
section "Turn t19". Audit trail: .oma/scratch/gen/logs/RESULTS.txt (+ snapshot-0213).
