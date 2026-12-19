# Desk note t11 — Band-C k=2 Lean core: rounds 1-3 + X0 discovery (push UNBLOCKED)

## What happened
- Formalizing the (C)-necessity chain exposed a REAL soundness nuance in t380's search:
  the 10^6 scan cutoff (hi = min(cap, 1000000)) is not covered by any proven bound at
  levels where the cap predicate is asymptotically true (T_j > G, j >= 4-ish): there the
  (C)-predicate can stay true up to ~2*C*P/k >> 10^6, and leaf integrality only bounds
  x < 2*D2*Q/k + 2. So "0 solutions" for the 7 cap-10^6 skeletons was CONDITIONAL on
  elements <= 10^6. The 41 all-effective-cap skeletons (28 dfs + 13 sound_dead) are
  unaffected: head <= cap is provable there (pred downward-closedness + bsearch spec).
- FIX designed + written into the core: per-node scan boundary X0 := rem+3+(rem+1)*C*P/k
  with bandC_okX0_false (new Bernoulli-type bound bandC_pow_bound:
  (x-rem-2)*x^(rem+1) <= (x-1)^(rem+2), clean induction + step identity) making okp(X0)
  false ALWAYS => head < X0 proven generically => bnd = bsearch boundary => head <= bnd
  => head scanned => contradiction. No cutoff anywhere; the 7 skeletons become unconditional.
- Also fixed a leaf-polarity bug found while writing the def: run.1 = true must mean
  "exhausted, NO solution" — the leaf branch uses !leafFound.

## File state
bandC_k2_dfs_core.lean (978 lines, committed d7aa78a1a19, pushed): G-list [41..89] +
no-prime-in-gap facts + x_j >= G[j] chain + T_j prefix products + bsearch + spec + gcd
fraction + ok/cap predicates + iff-conversions + capAt (lastX mirror) + downward-closedness
shape lemma + factor/prod bounds + gap walk + getD membership + pow bound + X0 lemma +
leaf found/no-sol + r_nec + c_nec + cap_nec + all-reflection + BandCNodeSol (with hinv/hgi
inductive invariants) + bandCRec (exact t380 mirror, (exhausted, nodes)) + rootRun +
BandCSol + bandCRec_sound (STATED, sorry — the unfold/split spine is next turn) + elim wrapper.

## Compile status (honest)
r1: 90 errors -> r2: 62 -> r3: 63, all classified in logs (mirrored). Fixed en route:
getD reduction w/o simp, List.getD_mem_self / pow_le_pow_of_le_left / mem_iff_get? DEAD in
Mathlib v4.33.1 (replacements: interval_cases / gcongr / manual), omega [...] syntax,
rw-at-theorem, spec needed lo<hi + explicit bsearch reduction, bandC_getD_mem
generalizing-reversion (restructured, fix applied NOT yet compiled — r4 first action).
Remaining: spec succ-case simp reductions, ok_iff calc rw patterns, leaf_no_sol/r_nec
omega/nlinarith gaps, X0 calc pow_succ rewrites. Toolchain probe-verified RC=0:
native_decide + List.range'/filter Nat.Prime/List.all + equation unfolding.

## Ritual
- Push UNBLOCKED this turn: 403f58f6593..d7aa78a1a19 (t10 soundness-repair commit + t11).
  GitHub 500 was transient (5 failed attempts t10-t11, went through on this retry).
- t10 commit a33135a56b6 + t11 d7aa78a1a19 both on origin/oma/handoff-2026-12-11.

## Next queue
1. r4 compile (bandC_getD_mem fix) + remaining r3 classes -> core RC=0 modulo bandCRec_sound.
2. bandCRec_sound proof (unfold/split the 4 ifs + cap match; prune branches via necessity
   lemmas; scan branch via bsearch_spec + all_true + mem_filter/range'; recursive branch
   rebuilds child NodeSol) — 1-2 focused turns.
3. Generate per-skeleton cert file: 48 examples (¬ BandCSol via bandC_elim + native_decide
   run + node-count cross-check vs bandC_k2_soundcaps.json; 41 exact-expected, 7 >=),
   13 sound_dead via cap-none decide checks.
4. Compile generated cert (<=5 parallel jobs); then kit wiring when PR #316291 merges.
