[t35 desk note] El-Mallakh / oeis-a215486.R1.H2.R1.H2 - VM strictness root cause + guarded-cascade REDUCTION PROVED + corrected cost model. Commit ad418de3f1e pushed (branch oma/handoff-2026-12-11). NOTES Turn 35 appended.

WHAT THIS TURN ESTABLISHED
1. t34's "probe399 timeout = table-scan artifact, no slow-entry class" was WRONG (it measured kernel forcing). Single-entry probe (no table import) also timed out 300s, both #eval and #eval! (0-byte log) => per-entry VM cost is data-dependent.
2. ROOT CAUSE (probes t35_probe_a..r.lean): Lean VM `&&` strictness. 2-operand chains are lazy; chains of >=3 operands FORCE the 3rd+ conjunct even when an earlier conjunct is false (hangs on decide (Nat.Prime 77779790927940557293); parameter variant rules out elaboration folding). t385_cascadeBool's 4-conjunct chain therefore forces the primality decide for EVERY divisor in the VM. Kernel decide is fully lazy => t21 short-circuit fact holds kernel-only; all 14,243 chunk certificates stay valid.
3. Entry-399 anchor: divisor d=750820573780568265609500461274485 gives x=77779790927940557293 (67-bit prime, verified) => minFac to sqrt(x)~8.8e9 => hang. Fast large-x divisors all have tiny spf (2, 10957, 12347, 1710691) - explains data dependence exactly.
4. FIX + REDUCTION PROOF: t385_guarded_reduction_t35.lean compiles RC=0 (r4), sorry-free. New defs t385_cascadeBool_guarded / t385_gapCheckBool_guarded (originals untouched; built oleans + certs stay valid) with theorems t35_bool_if_guard, t35_cascadeBool_guarded_eq, t35_gapCheckBool_guarded_eq: guarded = original POINTWISE, all inputs. Probe R evidence: guarded def evaluates entry 399 instantly (false on the prime-x divisor, true on the full 96-divisor entry). Lean lessons banked: r1 if-on-Bool elaborates to decide((a&&b)=true), rfl stuck -> cases on guard vars + simp; r2 `=` binds tighter than `&&` (parenthesize RHS); r3 hand-nested RHS fails to unify with goal chain (keep flat chain in parens).
5. CORRECTED COST MODEL (supersedes t34 inwin predictor):
   - t35_vmcost.py (unguarded model): 11,720/14,243 entries (82%) carry >=1 hang-class x among enumerated divisors (~5%/x over 71+ divisors/entry). Worst non-hang entry: key 8929, 23,094 divisions. 51.5s runtime.
   - t35_vmcost_guarded.py (guarded model, prm only on ap&&rng candidates): candidates_total = 0 TABLE-WIDE, 0 hang entries, 1.4s. Independently verified: ap-true count = 0 over ALL 3,070,240 divisors (no divisor d of any N0 satisfies (d+2DQ) % k == 0).
   => COROLLARY: gapCheckDiv=true is vacuously true table-wide BY CONGRUENCE - the AP residue class contains no divisor of N0 at all; the primality half of the cascade is never semantically needed. The guarded def is VM-instant for all 14,243 entries; any VM re-probing must use the guarded def (or kernel path).

STANDING JOBS
- bigcert (bg-6wguenqf): lean.exe alive at 3.2GB, ~4h into a 6h timeout - genuinely compiling; log gen/logs/bigcert_t29.log.
- certdiv (bg-xjqvjy7v): gated-waiting on RESULTS_bigcert_t29.txt RC=0, then builds the olean + compiles the 48-elimination kit.

HONEST ASSESSMENT
The residual probe399 item is closed well beyond its original scope: exact VM strictness quirk identified, fix implemented AND reduction-proved against the original (so every existing certificate transfers verbatim), and the cost model corrected in both directions (unguarded: 82% of the table is VM-hostile; guarded: 0 candidates anywhere). The vacuous-congruence corollary is a genuine mathematical simplification of the gapCheck payload worth carrying into the H3 closure writeup.

NEXT QUEUE
(1) bigcert RC + gated 48-kit assembly -> H3 closure; (2) 48-skeleton clamped-window instances via t34_cert_map.json; (3) wire t385_cascadeBool_guarded + reduction theorems into the assembly import list (co-import GapCheckBase like the chunks); (4) PR #316291 merge (external).
