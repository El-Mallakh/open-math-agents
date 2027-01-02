# NOTES-El-Mallakh (LIVE lane file, split at t67 cleanup 2026-12-23)
# Pre-t48 history (old lanes: bandC / a215486 t37 / early a254576):
#   archive/NOTES-pre-t48-2026-12-11.md (verbatim). This file = t48 onward.

## CURRENT STATE (t76, 2026-12-23 ~20:35 EST)
- t76: GATE TABLE WALL FOUND + SHARDING FIX LAUNCHED (tail r6 still healthy).
  * Probe ladder (all logs compile_probe_gatecomp{,2,3}_t75_r1.log):
    (1) comp_0+corr_0 as generated (112,500-case bounded decides): TIMEOUT
        900s, peak 30.7 GB. (2) single-case + two 512-block decides: TIMEOUT
        600s. (3) DEFS-ONLY (zero decides): TIMEOUT 600s. VERDICT: the wall is
    the 15 MB of inline table literals (198 pc + 3516 ic blocks, ~1.8M OfNat
    numerals), NOT the decides - the generator inlined what the split
    architecture had modularized. LESSON: never inline >~2 MB of list literals
    in a module that gets re-parsed per probe; shard + import (split pattern).
  * Shard test: 440 ic blocks standalone (1.8 MB): RC=0 in 1m43s - roughly
    linear. FIX: 8 info shards (440/440/440/440/440/440/440/436) + 1 prime
    module (198), emitted by .oma/scratch/emit_table_shards_t75.py as
    OMA.TableInfoT75C{0..7} / OMA.TablePrimesT75 `def blocks` modules;
    batch -P 2 resumable (batch_tables_t75.sh -> bg-5hn3yevu, ETA ~8-10 min,
    logs tablelog_*.log + batch_tables_t75.done).
  * STILL UNKNOWN after sharding: per-decide kernel cost of comp/corr on the
    imported tables (probes 1-2 were parse-confounded). Next probe after
    shards land: ONE 112,500-case decide on imported infoAt - if >5 min,
    re-chunk the 16 spans into smaller blocks before the gate compile.
  * NEXT (ordered): (1) shards green -> patch gen_gate_assembly_t57.py to
    import the 9 modules (infoChunks/plistAt as ++ chains of *.blocks,
    infoAt/rankOf stay in the gate) + regenerate; (2) comp/corr cost probe on
    imported tables -> span re-chunk decision; (3) tail r6 RC=0 -> #print
    axioms + warning-profile; (4) gate compile; (5) 2 sorries; (6) H1 submit.
  * tail r6: 69 KB log = warnings only, 0 errors, lean 42 GB - healthy deep
    in elaboration (~1h in; r4-scale ~2h expected).
  * MEMORY-WALL KILL (t76 add): tail r6 DIED 20:41:38 rc=1 - log warnings-only,
    NO error output, lean PID vanished at 72 GB. Cause: MY table batch launched
    20:34 while tail climbed 42->72 GB; box hit 0.45 GB free -> olean.private
    read failures (the table batch's rc=1s) + tail killed by the pressure.
    LESSON (refines t65): olean read failures = swap-thrash symptom, NOT cache
    corruption; and NEVER launch any batch while a heavy job is >50 GB - chain
    instead. chain_tables_after_tail.sh fired correctly on TAIL6_DONE (tables
    now compiling clean, c4 rc=0); chain_tail7_after_tables.sh (bg-vexzywff)
    launches tail r7 (SAME file - r6 died externally, not a code error) once
    CHAIN_TABLES_DONE appears -> stage_tail7_lean.log, 4h timeout.
  * t76 CLOSE-OUT (20:55): table shards 9/9 GREEN (CHAIN_TABLES_DONE 20:54:09,
    ~1-2 min/shard at -P 2 - the sharding fix fully works). chain fired: tail
    r7 AUTO-LAUNCHED (lean sole job, ~10 GB at start, log clean). GATE
    REGENERATED with table imports: gen_gate_assembly_t57.py patched (9 table
    imports replace the inline pc/ic literals; plistAt reads
    OMA.TablePrimesT75.blocks; infoChunks = 8-way ++ chain of
    OMA.TableInfoT75C*.blocks; infoAt/rankOf unchanged) -> gate_kill_t57.lean
    is now 441,328 bytes (was 15.7 MB, 35x smaller); self-check: 9 table +
    256 split + 1 tail imports, 0 inline literals, 256+256 lineage decides,
    16+16 comp/corr, master_dispatch, 2 sorries - all intact. Mirrored to
    .oma/scratch. Ledger applied: emit_table_shards_t75.py + 4 probe .lean
    files DELETED (conditions met; logs stay in git history). batch_tables
    artifacts + chain_tables script: delete next turn once r7's outcome is
    logged (chain_tail7_after_tables.sh still referenced by the running
    watcher). NEXT: r7 (~2h, sole job now) -> #print axioms + warning-profile
    -> comp/corr cost probe on imported tables (ONE 112,500-case decide; >5min
    -> re-chunk spans) -> gate compile -> 2 sorries -> H1 submit.
  * t76 PROBE VERDICTS + R7 CASUALTY (21:35): comp/corr cost ladder on the
    imported tables (logs compile_probe_{compspan,allform,span*,bool}_t76*.log):
    - instance-form bounded-forall (current gate shape): 4096+16384 file DIED
      bad_alloc @18min; single 112500 DIED bad_alloc (r1, 30.7 GB peak).
    - .all Bool-fold form, inner decide: 4096 RC=0 3m10s (~46ms/case);
      16384 TIMEOUT 600s (linear extrapolation ~13min); 112500 DIED bad_alloc
      @7min. => single mega-spans infeasible in BOTH forms; per-case cost
      ~46ms is the wall (decide-instance evaluation dominates).
    - bool-arith form (compB/corrB = pure Nat cmp+mod, NO inner decide):
      probe in flight (bg-yty295hf, sole job) - verdict decides the design:
      fast -> keep Prop-form spans via bridge; slow -> small-span .all bundles
      (-P 4, ~30h kernel / ~8h wall) OR per-case cost hunt.
    - GATE PARSE BUG fixed on the way: two consecutive /-- docstrings before
      def infoChunks = orphan-docstring parse error (same family as the t57
      docstring-before-set_option lesson) -> generator now emits plain --
      comments; gate regenerated 441,294 bytes, double-docstring assert added
      to the probe extractor.
    - TAIL R7 KILLED 21:18:50 rc=127 bad_alloc - MY probe contention (3-4
      concurrent leans while r7 climbed), NOT a code error. LESSON (twice
      now): probes ride ALONGSIDE a heavy job only while its RSS <20 GB AND
      the probe is single; better - chain probes behind the heavy job. r8
      chained via chain_tail8.sh (bg-b7p5cbhe): fires when lean.exe count hits
      0 (after the bool probe), 4h timeout -> stage_tail8_lean.log.
    - FILES (ledger): probe_compspan_t76.lean, probe_allform_t76.lean,
      probe_span{4096,16384}_t76.lean, probe_bool_t76.lean + logs = probe
      evidence; DELETE the .lean files once the comp/corr design is locked
      in NOTES, logs stay in git history. chain_tail8.sh: delete after r8
      outcome logged.
  * t76 DESIGN LOCK (22:10): bool-arith verdict IN - probe_bool_t76 (4096+16384+
    112500) TIMED OUT 25m; isolated 4096-only bool probe RC=0 in 3m14s vs
    3m10s for the decide-in-all form -> **bool predicates buy NOTHING**; the
    ~24ms/case floor is the per-case kernel machinery (consistent with the
    lineage decides' 25-37ms/case), not the decide instance. BRIDGE probe
    GREEN (probe_bridge_t76 r3, RC=0 12.9s): compB_true/corrB_true shapes
    validated (simpa [compB, hlt, hmod] + Nat.dvd_of_mod_eq_zero; && folds
    LEFT-assoc - match the have-shape accordingly; let-bound e vs infoAt q
    needs the explicit statement form).
    => LOCKED DESIGN: 4096-case .all-bool spans (compB/corrB), 440+440 = 880
    lemmas, bundled 27-28 lemmas per module x 32 modules, -P 4 resumable batch
    (split-batch pattern), ~24h kernel / ~6h wall, CHAINED AFTER r8 (memory
    wall: r8 peaks ~72GB, bundles ~3GB each x 4 = 12GB - too close). Gate
    generator patch (next): comp/corr sections become imports of the 32
    bundle modules + the two bridge lemmas; rankOf_valid consumes via
    List.all_eq_true-style bridge + compB_true/corrB_true. total audit =
    3.6M cases x ~24ms ~= 24h kernel - the irreducible sieve-audit cost;
    X=1.8e6 is fixed by the merged reduction, surface cannot shrink.
    r8 IN FLIGHT (chained fired 21:58, sole job, log clean).
    - ledger: probe_bool4096_t76.lean + probe_bridge_t76.lean = design-lock
      evidence; DELETE both .lean after the bundle generator lands (logs stay).
  * t76 AUDIT PIPELINE STAGED (22:40): (1) audit_base_t76.lean BUILT RC=0 26s
    (shared defs: plistAt/infoAt/rankOf from the table shards + compB/corrB +
    probe-validated bridges + all_range_eq_true via List.all_eq_true - the
    Mathlib name EXISTS in v4.33.1; olean staged). (2) gen_audit_bundles_t76.py
    emitted 32 bundle modules (880 lemmas = 440 comp + 440 corr spans of 4096
    over [7,1.8e6), last span 1849; 28/module, last 12). (3) CANARY RC=0 3m07s
    for 2 lemmas (~93s/lemma - matches estimate). (4) batch_audit.sh (-P 4,
    resumable, ETA ~6h wall) CHAINED behind r8 via chain_audit_after_r8.sh
    (bg-bfqncqex, fires on TAIL8_DONE). (5) r8 HEALTHY: 17.9 GB, reached the
    69,632-byte warning point (same as r6/r7), 0 errors, ~45 min in.
    Pipeline: r8 (~1.5h) -> audit batch (~6h) -> gate generator comp/corr
    patch (import 32 bundles + audit_base; rankOf_valid via all_range_eq_true
    + compB_true/corrB_true; span s=(q-7)/4096) -> gate compile -> sorries ->
    H1 submit.
    - ledger: gen_audit_bundles_t76.py one-shot, DELETE after 32 oleans exist;
      audit_base_t76.lean source KEEP (same window as table sources, until H1
      submission); batch_audit.* + auditlog_* DELETE after green + absorbed;
      chain_audit_after_r8.sh DELETE after fired; probe_bundlecanary_t76.lean
      DELETE after the gate patch lands (log stays in history).
  * t76 GATE ON BUNDLE PATH (22:55): gen_gate_assembly_t57.py patched - gate
    now imports audit_base_t76 + audit_bundle_t76_b0..b31 (NOT the raw table
    shards; audit_base carries plistAt/infoAt/rankOf + compB/corrB + bridges,
    opened via `open OMA.AuditBaseT76`); the 16+16 instance-form comp/corr
    emissions REMOVED (replaced by the 880 bundle lemmas, consumed at compile
    round via all_range_eq_true + compB_true/corrB_true, s=(q-7)/4096 - plan
    comment updated inline). Regenerated: 433,059 bytes; self-check ALL green
    (290 imports = 1+32+256+1, 0 inline defs, 0 comp/corr theorems, 256+256
    lineage, master_dispatch, 2 sorries). Mirrored. The gate is now FULLY
    batch-ready: the moment the 32 bundle oleans + tail olean exist, gate
    compile starts with no further code changes. r8: 19.9 GB, slow climb in
    the heavy phase (same trajectory shape as r6 pre-contention), 0 errors.
  * t76 MONITOR TURN (22:20): r8 24.4 GB, ~1 GB/min climb, 84 GB free, log
    parked at the 69,632-byte warning point, 0 errors - trajectory intact
    (r6's death was contention; r8 solo has ~110 GB headroom). WARNING
    PROFILE BASELINE prepped from r7 (same file): tail7_warning_profile_
    normalized.txt = 385 warnings / 3 classes (201 "never executed" + 183
    unused-tactic f_gchunk_len + 1 unused simp arg) - r8's normalized profile
    must match on completion (protocol check). Audit chain (bg-bfqncqex) +
    batch scripts verified intact. PR poll (once): 0 open rejections.
    Ledger: tail7_warning_profile_normalized.txt (scratch_stage) - DELETE
    after r8's profile check passes (or 24h if r8 stalls).
  * t76 RANKOF_VALID CHAIN PROBED GREEN (22:26): probe_rankof_t76.lean RC=0
    3m07s FIRST TRY - the full consumption chain validated on one span (s=7):
    bundle .all lemma -> all_range_eq_true -> omega bridge (a+(q-a)=q) ->
    compB_true case kills (h5 kills 1-mod-5; hq.eq_one_or_self_of_dvd + omega
    kills the composite spf branch) -> corrB q = true -> corrB_true -> the
    exact And goal (rankOf q < NQ AND plistAt (rankOf q) = q). The LAST
    untested link of the proof chain is now tested; the 440-branch
    rankOf_valid emission in the gate generator is mechanical (master_dispatch
    chain pattern). kill_all_small's 6-step plan (t65) still pending its
    compile round after the gate. r8: 28.6 GB, ~0.8 GB/min, 0 errors.
    PR poll (once): 0 open rejections (fresh asOf).
    Ledger: probe_rankof_t76.lean - DELETE after the 440-branch emission
    lands in the gate generator (log stays in history).
  * t76 rankOf_valid IS NOW A PROOF (22:31): generator emits the flat
    interval_cases structure (probe_intervalcases_t76 RC=0 13s: the expression
    (q-7)/4096 + omega bound yields 440 same-depth goals) + the probe-validated
    leaf block x440. Bundle index math (cb = s//28, rb = (440+s)//28, 28/module)
    verified against the ACTUAL bundle sources for s in {0,7,27,28,29,438,439}
    - all referenced lemma names exist in the right modules (cross-check ALL
    OK; an early spot-check 'failure' was my test's wrong expectation, not the
    generator). Gate regenerated: 768,351 bytes; **sorries now 1**
    (kill_all_small only). Mirrored. r8: 31.7 GB climbing, 0 errors.
    PR poll (once): 0 open rejections.
    Ledger updates: probe_rankof_t76.lean + probe_intervalcases_t76.lean -
    DELETE now (emission landed; logs stay in history).
  * t76 KILL_ALL_SMALL DESIGN LOCKED (22:45) - the hdisj structure DECODED
    from the certificate data (Python, full pass over all 101,325 records):
    - node lists: 169,642 refs, 84,821 DISTINCT nodes, every node in EXACTLY
      2 records (max multiplicity 2), zero within-list dups, node range
      0..142,855 (the 142857 bound in the tail = node namespace, not edges).
    - 84,821 shared nodes <-> 84,821 distinct record PAIRS, exactly 1 node per
      pair (BIJECTION); **100% of pairs satisfy plist(r1) | plist(r2)-1 or
      reverse (0 exceptions)** - the node structure IS the primes' divisibility
      graph (each record's nodeIdx = its divisibility neighbours).
    - hdisj proof plan: k in nodeIdx r1 \u2229 nodeIdx r2 -> M-table facts ->
      divisible(r1,r2) -> q1 | q2-1 (or rev) -> l1_pair_kill_m (both orders).
    - TWO audits needed (both .all-bool bundle patterns, probe-proven shapes):
      (A) M-table: k < 142857: M[k] = sentinel OR divisible(M[k]) - ~142,857
          cases x chunked-lookup+mod ~ minutes;
      (B') membership capture: r < 101325: k in nodeIdx r -> M[k] != sentinel
          AND r in M[k] endpoints - 169,642 cases ~ minutes.
      M = generated chunked node->pair table (emitter from the SAME record
      sources the tail uses: a2indivT56 ++ a2c00b ++ a2c001..a2c202, rank
      order verified == recChunks). (B') + pair-valued M forces co-occurrence
      <= 2 automatically. Bridges + kill_all_small assembly follow the t65
      6-step plan; forced-weight side probe-verified (t65 probe_forcedconst).
    - NEXT CODE: M emitter + audit bundles (A)/(B') + gate kill_all_small
      emission. This is the LAST proof work; everything else is staged.
    - r8: still climbing (32+ GB), 0 errors.
  * t76 R8 AUTOPSY + OOM HOTSPOT KILLED + r9 (23:30): r8 DIED 22:51:30 rc=1 -
    log grew to 73,532 bytes with **INTERNAL PANIC: out of memory** mid-f_gchunk
    region (r6/r7 same signature - NOT contention for r8: solo, ~70 GB free).
    ROOT CAUSE FOUND: f_zq_layout's `all_goals first | exact f_gchunk_len_000 |
    ... | exact f_gchunk_len_201` - a 202-alternative backtracking chain; each
    FAILED exact attempt unified two DISTINCT gchunk a2cXXX expressions (500-
    record lists) -> 202 goals x O(200) heavy unifications = the memory wall.
    183 of 202 alternatives were dead (linter said so). FIX: 202 per-goal
    bullets `· exact f_gchunk_len_NNN` (each syntactically identical -> instant,
    zero backtracking). Patched: file line 841 + generator (also fixed the
    generator's MISSING `⟩` on both refine lines - regeneration hazard - and
    the implicit-concat syntax error the bullets insertion first caused).
  * t76 BATCH KILL + RESTART PLAN: audit batch b2 OOM'd (INTERNAL PANIC) +
    b3 segfaulted (rc=139) at 23:06 under PURE -P 4 contention (synchronized
    decide spikes - same-second deaths); b0/b1/b6/b7 killed mid-module for the
    memory wall (4 orphan leans cleaned, lean count 0 before r9).
    RESTART: batch_audit2.sh (-P 2, ~60 GB peak safe) chained via
    chain_audit2_after_r9.sh (bg-tyqnnepg) on TAIL9_DONE. ~12h at -P 2.
  * t76 M-TABLE BUILT: emit_mtable_t76.py -> mtable_t76_a/b.lean (2 shards,
    142,857 entries: 84,821 pairs + 58,036 sentinels) BOTH RC=0 ~1.5min;
    audit_base rebuilt RC=0 15.6s with SENT/mtableChunks (280 ordered entries -
    a hand-typed mb0218/mb0220 slip + two bracket corruptions caught by the
    programmatic verifier and a clean re-splice)/mAt/divisible/divB. Emitter
    DELETED per ledger. mcap_base (captureB, needs tail nodeIdx) + mdiv/mcap
    bundles: after r9.
  * r9 IN FLIGHT (bg-pmqtftp4, 4h timeout, stage_tail9_lean.log): first check
    9.9 GB, log clean. Pipeline: r9 -> TAIL9_DONE -> batch restart (-P 2) ->
    mdiv/mcap bundles -> kill_all_small assembly -> gate compile -> H1 submit.
    Ledger: stage_tail9.sh / batch_audit2.sh / chain_audit2_after_r9.sh -
    DELETE after their jobs are logged; mtable_t76_a/b.lean sources KEEP
    (table-source window, until H1 submission).
- FILE HYGIENE LEDGER additions (t76):
  * scratch_stage/table_info_t75_c*.lean + table_primes_t75.lean (9 x ~1.8 MB)
    - shard module sources; KEEP until gate regenerates+compiles (recompile
    source), then same window as split sources (after H1 submission).
  * .oma/scratch/emit_table_shards_t75.py - one-shot emitter; DELETE after the
    9 oleans exist and the gate imports them.
  * scratch_stage/batch_tables_t75.sh + .done + .log + tablelog_*.log - job
    artifacts; DELETE after absorbed into NOTES (this section) + all green.
  * scratch_stage/chain_tables_after_tail.sh + chain_tail7_after_tables.sh -
    one-shot chaining watchers (memory-wall serialization); DELETE after r7's
    outcome is logged in NOTES.
  * probe_gatecomp{,2,3}_t75.lean + probe_tableshard_t75.lean + their r1 logs
    - the 3-probe evidence ladder; lessons banked here; DELETE the .lean files
    after the shard fix is in the gate (logs stay in git history).

  * t77 SESSION-LOSS RECOVERY + PIPELINE RELAUNCH (13:00): the t76 background
    chain DIED ~01:05 with the studio session. Forensics from disk artifacts:
    the restart batch ran b0 (log 00:31 -> olean 01:04 RC=0) + b1 (parallel,
    olean 01:04 RC=0), STARTED b2/b3 at 01:04 (auditlog stamps), then every
    process died (6 zero-byte auditlogs, no RC lines). The t76 memory summary
    "b0/b1/b6/b7 complete" was WRONG - actual complete = b0/b1 only (b6/b7
    were first-attempt mid-module kills at 23:06). LOST in the wipe (gone from
    disk AND git): stage_tail9.sh, batch_audit2.sh, chain_audit2_after_r9.sh,
    build_batch.py, emit_mtable_t76.py, mtable_t76_a/b.lean SOURCES (olean
    INTACT: a=129.7 MB / b=128.0 MB @ 22:46/22:47; audit_base compiled against
    them 23:18 RC=0; regen path = re-emit from certificate data if ever needed).
    SURVIVED + verified this turn: tail source carries the 202-bullet OOM fix
    (staged == scratch, 279,674 B, 202x `exact f_gchunk_len_`, 0 `first |`
    chains), 256 bridge_split oleans (Dec 23 18:15), all 32 bundle sources,
    audit_base (staged == scratch), gate_kill_t57.lean (792,485 B; 291 imports
    = Mathlib + 256 split + 32 bundles + audit_base + tail; sorry lines = 1 -
    rankOf_valid is no longer a sorry, kill_all_small is the SOLE remaining one).
  * t77 RELAUNCH: run_tail9_bundles_t77.sh + run_bundle_t77.sh - serial chain:
    stage 1 tail SOLO (critical path + most fragile; r6/r7/r8 OOM history;
    ~66 GB free at launch, 128 GB box), stage 2 bundles b2..b31 @ -P 2 (~45
    min/module -> ~11 h; tail-independent, run regardless of stage-1 RC).
    LESSON: the first launch (nohup + disown from a normal terminal call) was
    killed by process-tree teardown when the call exited - lean died at +50 s
    with a 0-byte log and no RC line. The tool's background:true task manager
    is the ONLY launcher that survives across turns on this box; relaunched as
    bg-k5ugp2c7, verified alive at +75 s (lean 236 MB, climbing, log 0 B =
    still importing/elaborating - normal).
  * t77 PR POLL (once): #299090 MERGED, #296670 MERGED, #299670 MERGED,
    #299498 OPEN/queued (head 7a675d13ce5, non-draft, 0 comments; check-runs
    endpoint returned empty this poll - it was check-SUCCESS in the merger
    queue as of t76). Rule 1: everything fileable IS filed; nothing new
    submittable (gate has its 1 sorry); credit on the 3 merges is automatic.
  * t77 HYGIENE: deleted 12 zero-byte stale audit logs in scratch_stage
    (auditlog_b{0,1,2,3,6,7}.log + auditlog_audit_bundle_t76_b{0,1,2,3,6,7}.log
    - first-attempt 23:06 and restart 00:31/01:04 stamps, outcomes digested
    above); removed the sandbox-side .oma/scratch script duplicates (LESSON:
    edit_file/python cwd = .../Math-problems-863f7f93/sandbox, NOT the repo -
    scripts written with relative .oma/scratch paths land in the sandbox mirror;
    write them with the repo absolute path or cp+rm like this turn). NEW FILES
    (purpose / delete-when): run_tail9_bundles_t77.sh + run_bundle_t77.sh -
    pipeline scripts, DELETE after both stages are logged here; stage_tail9_
    lean.log / stage_tail9_rc_t77.log / chain_t77.log / auditlog_bN_t77.log
    x30 / bundle_rcs_t77.log / TAIL9_DONE / BATCH2_DONE - job artifacts,
    DELETE after absorbed into NOTES.
  * t77 REDUCTION ANSWER (standing question: "can a reduction proof be done
    with the work already done?"): YES - and it IS the current backbone. The
    t76 LOCKED design reduces the universal sieve claim over [7, 1.8e6) to two
    .all-bool audit families (M-table divisibility 142,857 cases + membership
    capture 169,642 cases), data-side Python-verified (84,821 node<->pair
    bijection, 100% divisibility, 0 exceptions); the 32 bundles ARE this
    reduction machine-checked in chunks, and kill_all_small assembles the two
    audits + bridges into the final contradiction (t65 6-step plan). No new
    mathematics needed - the remainder is mechanical (compile + assembly).
  * t77 NEXT: (1) tail r9' (bg-k5ugp2c7, 6h timeout) -> RC=0: #print axioms +
    warning-profile check + keep olean; failure: autopsy (f_gchunk region
    should fly past now with the bullets fix); (2) bundles b2..b31 (~11 h,
    watch bundle_rcs_t77.log); (3) mcap_base (needs tail nodeIdx) + mdiv/mcap
    bundles; (4) kill_all_small 6-step assembly (design LOCKED t76); (5) gate
    compile (1 sorry -> 0); (6) step H1 takeability re-check -> submit.

## PRIOR STATE (t74, 2026-12-23 ~20:05 EST)
- t74 STATUS TURN + tail bugfix round (owner standing orders logged below).
  * Batch FINAL: 256/256 green (c29_s0 retry rc=0 19:32; .done complete).
  * tail r5 DIED (~19:50, rc=1): past the intro bug but the rewritten
    all_getD used `List.all_cons.mp` - LESSON: in v4.33.1 List.all_cons is an
    EQ ((a::t).all p = (p a && t.all p)), NOT an Iff, so .mp breaks; also
    `p a && t.all p = true` needs parens (precedence elaborated a decide
    coercion), `cases hpa : p a` yields FALSE branch first, `simp at h2`
    closes False-hypothesis goals outright ("No goals" after), and ih takes
    the index: `ih hta j hjt`. Probe ladder r1->r4 (probe_allgetd_t74.lean,
    compile_probe_allgetd_t74_r{1..4,final}.log): final RC=0 zero warnings.
    File + generator patched with the probe-verified body; r5 killed (lean
    8700), **tail r6 IN FLIGHT** (bg-u74fqjkb -> stage_tail6_lean.log,
    3h timeout). On RC=0: #print axioms + warning-profile check.
  * GATE LINEAGE PRE-CHECK (t74 add, Python, no kernel): .oma/scratch/
    precheck_lineage_t74.py - ALL CLEAR on all three layers: (1) W table
    parsed from Lean sources (a2indivT56 + a2c00b + a2c001..a2c202, recChunks
    order) = 101,325 records, 0 parse failures; (2) W[r] == c[r]
    (bridge_data primes[r][4]) globally: 0 mismatches; (3) all 256 generated
    split files' qslices/cslices reassemble to the global (q,c) lists in
    (k,j,i) order: 0 mismatches, 101,325/101,325 nodes. => the gate's 512
    lineage decides are DATA-TRUE; the kernel only verifies list plumbing.
    Re-run green after save; ledger: DELETE after the gate compile passes its
    512 decides (or re-run after any regeneration of splits/tail data).
  * Gate readiness verified: gate_kill_t57.lean's 258 imports resolve to 256
    split oleans (all present) + Mathlib (toolchain) + h1_wire_tail_t56 (the
    ONLY missing olean - exactly what r5 builds). Gate compile can start the
    moment tail lands.
  * Desk: main_index_unavailable ~19:35-19:44 (server-side); retake loop
    SUCCEEDED 19:44:24 - new lease bdbc037a-344c-40ee-aebf-d9dcf6dcd662,
    t73 note posted (id 3045344), t74 note posted (id 3045383), beats ok.
    PR poll (once, per standing order): 0 open rejections, nothing due.
  * Step H1 registered on the API (statement served); takeability waits on
    desk sync AND the compiled gate (H1 proof = gate) anyway.
- OWNER STANDING ORDERS (t74): (1) no NEW problems until everything due on
  GitHub is submitted; (2) hygiene - every created file gets purpose + delete
  window stated; (3) finish last turn's incomplete items first; (4) reduction
  proofs allowed when needed; (5) previously-contributed problems OK, no new;
  (6) refuse P=N / crypto-cracking offers; (7) end turns updating this notes
  file; (8) end-of-turn update table; (9) PR poll max once per turn.
- FILE HYGIENE LEDGER (t74 sweep; purpose / delete-when):
  * scratch_stage/stage_tail6.sh - one-shot job wrapper; DELETE once r6 is
    logged here (retry_c29.sh + stage_tail5.sh already deleted this turn).
  * retake_loop.sh + retake_loop.log + desk_note_t73.md - loop SUCCEEDED
    19:44 (lease bdbc037a-344c-40ee-aebf-d9dcf6dcd662, t73 note id 3045344,
    beat ok); all three DELETED this turn per ledger.
  * scratch_stage/splitlog_*_retry.log, stage_tail6_lean.log - job logs;
    KEEP until absorbed into NOTES, then delete (evidence rule satisfied).
  * probe_allgetd_t74.lean + compile_probe_allgetd_t74_*.log - v4.33.1
    all_cons lessons + final clean body; KEEP as evidence (r1 errors banked
    above), the .lean body is now banked in NOTES + generator.
  * unsloth-tmp/desk_note_t73.md - DELETE after retake loop posts it.
  * probe_dispatch{,2}_t72.lean + compile_*_r{1,2,3}.log - protocol evidence
    (r1 error logs banked in t72 NOTES): KEEP, revisit at leaf assembly.

## PRIOR STATE (t73, 2026-12-23 ~19:50 EST)
- t73 CLEANUP round 3 (this commit): batch results in - 255/256 green, sole
  failure c29_s0 = transient OOM at -P 4 ("INTERNAL PANIC: out of memory",
  1-line log); SOLO RETRY rc=0 19:32 -> **256/256 GREEN**, .done complete.
  tail r4
  FAILED on a real bug: all_getD cons branch had `intro h' tj` binding the
  Nat binder as `tj`, so `cases j'` hit unknown-identifier then OOM'd in
  error-recovery. Fixed (`intro h'` / `intro j' hj` / `simpa using hj`),
  generator gen_wire_tail_t53.py patched to match, tail r5 launched
  (stage_tail5.sh -> stage_tail5_lean.log). Cleanup: scratch_stage 164M->153M
  (255 green splitlogs deleted, c29 failure+retry kept; cert_inject_t50 /
  cert_fileA2_t52 stage copies rm'd - identical to repo copies; canary/full32
  watcher logs rm'd, superseded by batch log); git-rm unsloth-tmp/
  gate_kill_t57.lean (15MB triple-mirror, byte-identical to canonical
  .oma/scratch copy + stage copy; restore: git checkout HEAD~1 -- path).
  Kept deliberately: recovery-2026-12-15/, erdos827_root/, archive/, all
  probe logs (evidence), 256 split .lean sources + gate_kill stage copy
  (gate compile needs them; revisit after gate olean lands). desk_note_t72.md
  committed. Remaining bulk is all load-bearing until the gate compiles.
- LEASE: 12-note cap hit at t73 note -> released (ok), re-take blocked by
  server-side main_index_unavailable (4 attempts ~5 min). retake_loop.sh
  (bg-gw8q4zv2 -> scratch_stage/retake_loop.log) retries every 90s x60, then
  writes .oma/leases/<id>, POSTs desk_note_t73.md, beats. NOTE+BEAT for t73
  lands automatically on recovery.

## PRIOR STATE (t68, 2026-12-23 ~17:10 EST)
- Leaf: oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2, lease b67815e5-a3f1-4bf3-83dc-e21cf6c40aa0.
- REDUCTION MERGED: PR lefttosolve2#336918 (H1 large-factor gate + H2 gated
  core, zero-sorry wire). Leaf closes when BOTH steps close. Step H1 registered
  on the desk; takeable when sync catches up (desk/next said not_found at t66).
- IN FLIGHT (t70 update):
  * tail r4: SUPERSEDED - failed on all_getD intro bug (see t73 above);
    r5 in flight. Original record: bg-5ty6nzm6 -> stage_tail4{,_lean}.log (three fixes
    in: angle-bracket close at the ZQchunks refine, all_getD rewritten
    self-contained (v4.33.1 getD/get signature drift), cast_sum rewritten
    (monadic do-display blocked the simp pattern)). Clean at 25 min - first
    run past line 142. On RC=0: #print axioms check.
  * split-master batch: bg-zs24p5pp -> batch_split.sh, 256 files (32 chunks x
    8 subs of <=400 leaves, OMA.SplitCKSj namespaces), -P 4, resumable via
    scratch_stage/batch_split.done, ETA ~4.5-6 h. Calibration: probe400 RC=0
    4m05s / 7.1 GB peak / 22.8 MB olean; import probe RC=0 12.8 s (#check of
    a split master works - gate imports stay cheap per module).
- Gate mirror: .oma/scratch/gate_kill_t57.lean (regenerate: python
  gen_gate_assembly_t57.py full; imports fixed t67; dispatch rewrite for
  split modules = NEXT work item: k = r/3167, s = (r%3167)/400, loc = r%400;
  per-sub chunkmatch decides (256 small lemmas replace the 32 big ones)).
- t71 CLEANUP round 3: v3 3167-leaf masters DELETED (superseded by the
  split); stage junk removed (probe_master400 src+olean, canary c0 copy,
  retired v3 watcher artifacts - logs mirrored to stage_logs_t69);
  git-rm ~90 old-lane jsons (t3xx censuses, bandC, closed-lane verdicts) +
  unsloth-tmp t3xx duplicates. scratch 265->106 MB. All in git history.
  NOTE: the 256 bridge_split SOURCE files in scratch_stage (~140 MB) are
  deletable AFTER the batch lands green (regenerable: gen split mode).
- t69 CLEANUP round 2 (commit 7b700212401): rm 17MB stray git-index temp
  (.oma/batch-index.ipVXjd, untracked); git-rm superseded t276 probes
  (probe_fold_100000 / probe_stress100k_data, 20MB), t37 lane manifests +
  plancaches (14MB), stale unsloth-tmp NOTES subset (1.8MB - verified pure
  subset: 342/342 headings present in archive). UPLOADED: stage_masters_v3.sh
  + in-flight job logs snapshot (.oma/scratch/stage_logs_t69/; mirror FINAL
  logs there when jobs complete).
- t67 CLEANUP record: git-rm'd from worktree (all in git history):
  .oma/scratch/gen/ (612 MB), principia/ (19 MB), bridge_full_c0-c7 v1 masters
  (84 MB), t383_pratt_certs*.json; unsloth-tmp t25-sweep/ + lt2_main/gm_tree/
  gm_main.json + oleans/ (140 MB); stage probes/v2-canary/.bak (~98 MB).
  Restore any: git checkout 4f197cacbbb -- <path>.

## Turn t48 (2026-12-22 ~19:30 EST) - REDUCTION PROOF FILED for leaf a254576 H2: large-factor gate H1 + gated core H2, wire kernel-proven RC=0
- LEAF RE-TAKEN: `tools/oma.sh next --problem oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2` renewed lease 6132c926-ae3c-4b24-9e3b-8f3606ed0bc5; teammate notes replayed (t277 certificate assessment: J=35217 standalone, NOT a leaf closure).
- STATE AUDIT: leaf file unchanged since Dec 12 (50,061 bytes), single sorry rigid_kill_m (~line 971); rigid_core_h2/main wire kernel-proven (t148/t220/t222/t224/t225). STEP-0 21st sweep: no open proof PR on the leaf; PR 272494 ("Require 121 large prime factors") CLOSED UNMERGED - superseded by the J=35217 certificate design; wiki failures API: nothing target-specific.
- NEW THIS TURN: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R1.lean (59 lines) - the t278-designed reduction finally BUILT:
  * H1 := large-factor gate: leaf hyps + equation -> ∃ q ∈ (p-2).primeFactors, 1800000 ≤ q. Route: pair-kill independence (kernel-proven l1_pair_kill_m/pairwise_no_dvd_pred) + certificate_duality bridge (bridge_mass_t277.lean; X=1800000 instance: 101,325 nodes, 142,857 edges, Btilde = 855904197833751/10^15 = 0.8559 < log(3*323323/323324) = 1.0986 forced weight from n ≥ 7*11*13*17*19) + t278 data injection (gen_cert_inject generator = remaining work).
  * H2 := gated core: rigid_kill_m strengthened by the gate hypothesis (stall map unchanged: Dirichlet-steerability limit, K*=1110 size-side complete).
  * main : H1 → H2 → parent.H2 - kernel-proven wire, ZERO sorries in the file (defs are the new open steps).
- COMPILE: r1 RC=1, 2 error classes: (1) `-/n` docstring-close typo -> "unexpected identifier; expected command"; (2) wire passed `h1 ... heq` (the existential) where H2's gate wants the unapplied implication `heq → ∃...`. LESSON (banked): when a reduction def states gate-as-implication, the consumer wire must pass the PRODUCER unapplied - apply only at the final heq. r2: RC=0, 0-byte log (compile_red_h2r1_t48.log), compiled from C:\fc\formal-conjectures root as red_h2r1_t48.lean.
- PARALLEL LANE (a215486 t37): batch + poller survived; s2 10/346 green at t47 check, 0010/0011 compiling; 334 stale non-empty s2 logs from the dead 12-21 22:25 run (wrong lake root C:\fc error stubs) confirmed harmless - resumable script keys off .done37.txt RC=0 lines only, re-truncates logs, stages under $STAGE.
- NEXT QUEUE: (1) file the reduction PR (branch oma/handoff-2026-12-11 -> lefttosolve2); (2) H1 proof: gen_cert_inject_t278 data-injection generator (286x500 yblocks, 143000 pad, zAll 101325; chunked-500 rfl pattern for the 186k fold - single rfl hits kernel recursion wall, per wiki salvage note); (3) a215486 unattended: on WIRE_T37_DONE RC=0 -> kit-axiom verify + reduction upload; (4) rigid_kill_m remains the Mertens-scale research wall (no new attack this turn).

## t49 (2026-12-22) — reduction PR filed: lefttosolve2/open-math-agents#336918
- Reduction `reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R1.lean` (59 lines, t48) passes tools/lint.py: ok=true, errors=[], type=reduction, target=parent H2, prerequisite present on upstream main (byte-identical).
- PR branch `oma/a254576-h2-gate-t49` = plumbing commit eb71e1ed74e2 on upstream/main 3a3d6573aae (no checkout; git hash-object/write-tree/commit-tree).
- Blocker resolved: fork OAuth token lacked `workflow` scope; upstream main workflows (31 files) differ from stale fork main (21 files) so new-branch pushes were rejected. `gh auth refresh -s workflow` (user approved device code 10CE-D0AC) -> push succeeded. Lesson banked: check `gh auth status` scopes before new-branch pushes touching .github/workflows; also fork git-refs API 404s for shas absent from the fork DB (read API falls through to parent).
- a215486 lane: s2 batch 42/346 green (RC=0, bytes=0, ~150-400s/chunk, ETA ~21h); wire poller bg-prh9rey2 live (80h deadline, 5-min poll); s2 olean not yet present.
- Next: H1 gate proof = t278 gen_cert_inject data-injection generator (286x500 y-blocks, chunked-500 rfl pattern); rigid_kill_m remains the Mertens-scale research wall.

## Turn t50 (2026-12-22 ~18:00 EST) - H1 GATE DATA INJECTION BUILT: gen_cert_inject_t50.py + cert_inject_t50.lean (6.05 MB, 129,393 lines), kernel compile RUNNING (bg-hs7dgq3t)
- LEAF: oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2, lease 6132c926 (renewed t48; beat ok this turn).
- STATE: leaf file unchanged (single sorry rigid_kill_m:971); reduction PR #336918 open
  (H1 large-factor gate + H2 gated core, wire kernel-proven). t49 NEXT QUEUE item 2
  (H1 gate proof = t278 data injection) EXECUTED this turn.
- WORK: gen_cert_inject_t50.py (new, .oma/scratch) - the H1-wiring data-injection generator:
  * PYTHON PRE-CHECKS (all passed, zero failures): node order idx==pos; 169,642 emitted
    pairs over 101,325 nodes; 84,821 distinct edge indices; ZERO (edgeIdx,y) conflicts
    across node lists; File-A c <= sum(ks)+kappa RE-CHECKED per node from raw JSON
    (independent of cert_check_full_t276.lean RC=0); E = 608145378634098 exact,
    Z = 247758819199653, E+Z = B = 855904197833751 exact.
  * EMITS cert_inject_t50.lean: Y = full 142,857-entry edge-dual array (zeros for the
    58,036 massless edges) padded to 143,000 = 286x500 blocks (yb000..yb285);
    yblocks/yAt block getD accessor (probe_lemmas_t278 r4 architecture);
    okPair = (e < 142857 && y = yAt e); okInc per-node all-gate;
    inc000..inc202 = per-node emitted pairs (nodeIdx, [(edgeIdx,y),...]) in 500-node
    chunks, one List.all rfl theorem each (f_incNNN);
    zb000..zb202 = node slacks kappa in node-index order + per-block len/sum rfl;
    per-block len+sum rfl theorems for all 286 Y-blocks (f_ybNNN_len/sum, 500-length
    and GMP-exact sums); yblkSums/zblkSums literal lists + f_ymass/f_zmass/f_mass_total
    by decide (shallow-fold pattern; NEVER one rfl on the flat 143k/186k fold - the
    wiki failure note's kernel recursion wall, chunked-500 salvage applied).
  * Namespace OMA.A254576InjectT50 (collision-free vs dual_sum_v2/certA defs).
- COMPILE: lake env lean from C:\fc\formal-conjectures, bg-hs7dgq3t, log
  compile_log_inject_t50.log; still running at NOTES time (7+ min; certA-scale file).
  RC recorded in the desk note / next turn's NOTES addendum.
- PARALLEL LANES: s2 chunk batch bg-fwgpxw2b healthy (RESULTS37.txt 146 RC=0 total;
  s2 at 44/346, latest chunks 143-1849s); wire poller bg-prh9rey2 live.
- NEXT QUEUE: (1) on inject RC=0: stage olean, write the H1 wiring file
  (certificate_duality instantiation: inc q from inc-chunks via block access, hcons via
  the probe getD lemmas, hidx/hnd from f_inc folds, hdisj from l1_pair_kill_m,
  hkap/zAt, mass bound from f_mass_total + per-block sums) -> H1 gate proof ->
  reduction file r-compile -> push to PR #336918 branch;
  (2) a215486 unattended (s2 -> trunk_t37_s2 -> kit); (3) rigid_kill_m remains the
  Mertens-scale research wall (no new attack this turn; mod-9/3-adic dichotomy
  sketched in-conversation but NOT banked - re-derive before use).

## Turn t51 (2026-12-22 ~22:10 EST) - H1 WIRING TOOLKIT GREEN: nodup-t51 kernel RC=0 + probe_wire r11 RC=0 (all 5 patterns); t50 injection compile still running (0-byte log)
- NODUP (hnd obligation): gen_nodup_t51.py re-verified the emitter ASCENDING invariant
  in Python (101,325 nodes / 169,642 indices, zero failures) and emitted
  cert_nodup_t51.lean (2.27 MB, 102,160 lines, 203 theorems, namespace
  OMA.A254576NodupT51): sortedLt = structural-recursive adjacent-< Bool chain
  (O(n), deliberately NOT quadratic dedup - kernel cost), one List.all rfl per
  500-node chunk. **Compile RC=0** (bg-j39z7g5e, 3 min, compile_log_nodup_t51.log).
- WIRE PATTERNS probe_wire_t51.lean r1->r11 **RC=0** (compile_probe_wire_t51_r11.log,
  zero errors/warnings; mini 2-block literals mimicking the 286x500 architecture):
  P1 block getD bridge + Nat->Q cast (small-literal: interval_cases + simp;
     at scale: getD_map/getD_eq_getElem + per-block length uniformity f_ybNNN_len);
  P2 okPair_of_okInc helper - obtain <q,ps> := e FIRST (okInc's match does not
     reduce for a stuck e) + getD_eq_getElem (takes l EXPLICITLY - named args)
     + getElem_mem; List.getD_mem does NOT exist in v4.33.1;
  P3 sortedLt -> Pairwise (.<.) -> Nodup via .imp (fun h => Nat.ne_of_lt h);
     List.Pairwise.cons takes a vacuous-head proof + needs the List. prefix;
  P4 sum-of-casts = cast-of-sum, VERIFIED closer:
     simp only [List.map_cons, List.sum_cons]; rw [ih]; push_cast; ring;
  P5 File-A Nat->Q ineq: exact_mod_cast h ALONE (it normalizes both sides -
     no manual cast-add rewrite exists to do afterwards).
  LESSON (r7-r9 misattribution, the big one): the stuck "CharZero ?m" error at
  col-10 was PATTERN 5's bare `have := Nat.cast_le.mpr h` ALL ALONG (the cast
  target stays a metavar with no ascribed goal), not pattern 4 - pattern 4 went
  green at r9 with the dbg_cast.lean-verified sequence. Also: a COMBINED
  rw [map_cons, sum_cons, sum_cons, ih] leaves the same stuck ?m at push_cast;
  the split simp-then-rw sequence elaborates the goal ring eagerly.
- t50 injection compile (cert_inject_t50.lean, 6.05 MB): still RUNNING at NOTES
  time (~55 min), compile_log_inject_t50.log = 0 bytes (zero errors so far),
  bg-hs7dgq3t. RC recorded next turn.
- PARALLEL a215486 lane: run_t37_chunks bg-fwgpxw2b healthy (PASS 1 done
  111/447, remaining 336); wire_t37.sh poller bg-prh9rey2 live.
- NEXT QUEUE: (1) on inject_t50 RC=0: WIRE TAIL generator - Yq/inc definitions at
  scale + the six discharges (hcons/hidx via P1+P2 at scale, hnd via nodup-t51
  + P3, hnode via File-A + P5, hmass via f_mass_total + per-block sums, hdisj
  REMAINS the sole hypothesis = l1_pair_kill_m arithmetic wall) -> H1 gate
  proof -> reduction r-compile -> PR #336918 branch; (2) a215486 unattended
  (s2 -> trunk_t37_s2 -> kit); (3) rigid_kill_m remains the Mertens-scale
  research wall.

## Turn t52 (2026-12-22 18:49 EST) - INJECT r1 RC=1 DIAGNOSED+RECHUNKED (r2 compiling); WIRE-TAIL ARCHITECTURE DECIDED (Design B'); cert_fileA2_t52 emitted+compiling

- T51 ADDENDUM: INJECT_T50 r1 finished 46 min, **RC=1** (wrapper exit 0 masked
  it; log compile_log_inject_t50.log, 2 errors only): maxRecDepth at the
  inc000 DEF (25939:4 - 1.14 MB literal elaboration) + whnf timeout 8M hb at
  f_inc000 (26442). Root cause: NODE-COUNT chunking - chunk 000 (nodes 0-499)
  carries 60,343 pairs vs median 454 / max-healthy 3,704. All other 202 chunks
  + 572 yb + 406 zb theorems + totals compiled clean.
- R2 FIX (gen_cert_inject_t50.py, banked): PAIR-BUDGET chunking - SUB_CAP 2000
  (big nodes split into (idx, slice) sub-entries; okInc is per-entry ps.all so
  the forall semantics is exact), PAIR_CAP 3000, NODE_CAP 500 -> 228 chunks,
  max 2,998 pairs/chunk, max single-node 2,000. Every def gets
  set_option maxRecDepth 2000000 in; every chunk theorem
  set_option maxHeartbeats 64000000 in (r1 observed ~133 hb per yAt lookup:
  14k-lookup node = ~1.9M hb, 34x margin). 6.07 MB, 129,988 lines.
  Compile RUNNING (bg-yhhs8uju, compile_log_inject_t50_r2.log).
- WIRE-TAIL ARCHITECTURE (DESIGN B', decided this turn - the tail's hypotheses
  are FORALL q IN S, variable q; every certified fact is a literal per-node
  list, so access must be uniform):
  * inc q := indices(q).map (fun e => (e, (yAt e : Q))), indices(q) read
    NODE-ALIGNED from nodup-t51 chunks via getD (q/500)(q%500) (layout: chunk
    c = nodes 500c.., last 325; nodup compiled RC=0 t51).
  * hcons: definitional kv.2 = yAt kv.1 + block-getD bridge to Yq.getD.
  * hidx: range certificate (fileA2 okNodeRng theorems).
  * hnd: nodup sortedLt -> Pairwise -> Nodup (P3) uniformly.
  * hnode: NEW cert_fileA2_t52 (below) - File-A re-issued in yAt form.
  * hmass: f_mass_total + per-block sums (inject cert). hdisj: REMAINS the sole
    hypothesis (l1_pair_kill_m wall). hkap/hSlt: zAt node-aligned (inject cert).
  * DATA FACTS: nodes 0-4 = primes 7,13,17,19,23 (13,973/6,382/4,580/4,035/
    3,256 pairs) - ALL ADMISSIBLE, all can lie in S; nodes ascending, q in
    7..1,799,999, all 101,325 admissible; max pairs for nodes >= 5 is 1,969.
- cert_fileA2_t52 (gen_fileA2_t52.py): self-contained (own yblocks/yAt copy, no
  import/staging dep; yb SUM theorems omitted - hmass lives in the inject cert).
  Layout mirrors cert_check_full_t276 (node-aligned 500-chunks) EXCEPT chunk 0:
  nodes 0-4 INDIVIDUAL theorems (f_a2_nd*/f_a2_rnd*, <= 14k lookups each) +
  nodes 5-499 grouped (a2c00b, ~28k lookups, 64M bump); chunks 1-202 node-aligned
  (max ~3.7k lookups). Checks: okNodeA2 (c <= (is.map yAt).sum + kz, Nat) +
  okNodeRng (all e < 142857) per node. Plus cblocks (node-aligned c_q access,
  203 len theorems) for W q := (cAt q : Q). Python pre-checks: yAt-form File-A
  verified for ALL 101,325 nodes (raw==yAt sums, c <= sum + kz, range,
  ascending), zero failures. 5.66 MB, 129,513 lines, 416 bumped check theorems.
  LESSON: name collision caught pre-compile - individual f_a2_a2001..004 vs
  chunk theorems f_a2_a2001..004; renamed individuals to f_a2_nd*/f_a2_rnd*.
  Compile RUNNING (bg-xvqdxr7f, compile_log_fileA2_t52_r1.log).
- PARALLEL a215486 lane: run_t37_chunks bg-fwgpxw2b healthy (RESULTS37 153
  lines, all RC=0, 0-byte logs); wire poller bg-prh9rey2 live.
- NEXT QUEUE: (1) r2 + fileA2 RCs -> NOTES addendum; (2) WIRE-TAIL generator: the
    one new proof object = foldr-append getD bridge lemma ((l.foldr (·++·) []).getD
    i d = (l.getD (i/500) []).getD (i%500) d for uniform 500-blocks; induction +
    omega; P1 validated the mini shape) + the 10 certificate_duality discharges
    (hnode case-split q in {0..4} individual / q >= 5 chunk getD with the
    q-5 offset for a2c00b) + H1 gate + reduction r-compile + PR #336918 branch;
    (3) a215486 unattended (s2 -> trunk_t37_s2 -> kit); (4) rigid_kill_m
    research wall unchanged.

## Turn t53 (2026-12-22 ~17:30 EST, retroactive) - WIRE-TAIL BRIDGE LEMMA KERNEL-GREEN RC=0 (bridge_getD_t53)
- bridge_getD_t53.lean: the ONE new proof object of Design B' - uniform-block getD
  bridge: `(l.foldr (fun a b => a ++ b) []).getD i d = (l.getD (i/500) []).getD (i%500) d`
  for uniform 500-blocks; induction + omega. 4 compile rounds, **r4 RC=0, empty log**.
- Error classes r1-r3 (evidence kept):
  * r1: "Function expected at" + unknown `List.getD_append_eq_right`
  * r2: unknown `List.getD_append` / `List.getD_append_right` - those Mathlib lemmas
    do not exist in v4.33.1 under those names.
  * LESSON: prove the bridge by direct induction on the block list + omega on the
    i/500, i%500 arithmetic instead of hunting append/getD distribution lemmas.
- probe_wire_tail_t53.lean created (mini-scale template: inc_snd, cast_sum_yAt,
  hnode_shape at abstract S with q<3); rounds r1-r3 in flight.

## Turn t54 (2026-12-22 ~18:30 EST, retroactive) - PROBE rounds r3-r7; EDITS LANDED IN WRONG COPY (never compiled in repo)
- probe rounds r5/r6/r7 error classes:
  * r5: `induction ... with | nil | cons` on Nat-typed match - "Invalid alternative
    name nil/cons: Expected zero or succ" (recursor for the wrong type in scope).
  * r6/r7: `congr 1` then `funext x` -> "No goals to be solved" (congr 1 ALONE
    closes the funext-level definitional goal); bare `Nat.cast_le.mpr` -> stuck
    CharZero metavariable (typeclass can't run with metavar args).
- **LESSON (process, important)**: the two t54 edit_file calls used a RELATIVE path
  and were written to the sandbox working-dir copy, NOT the repo scratch copy - edits
  "succeeded" but the repo file was never touched. Always edit/verify at the repo
  absolute path; diff sandbox-vs-repo copies to detect drift.
- t54 ritual (NOTES/commit/desk note) was NOT executed - retroactively written in t55.

## Turn t55 (2026-12-22 19:07 EST) - PROBE r9 RC=0: WIRE-TAIL TEMPLATE FULLY VALIDATED; inject/fileA2 memory-wall diagnosed + relaunched

## Turn t56 (2026-12-22 19:55 EST) - GENERALIZED BRIDGE RC=0 (short last block); WIRE-TAIL GENERATOR WRITTEN + FULL-Scale TAIL EMITTED (246 theorems, 0 sorry)

### Kernel-green proof objects
- `foldr_append_getD_block_gen` (.oma/scratch/bridge_gen_t56.lean, mirrored unsloth-tmp,
  RC=0): two-level getD bridge for chunk layouts whose LAST block may be short (325),
  all others exactly 500. Hypothesis shape: `∃ m s, l = m ++ [s] ∧ (∀ b ∈ m, b.length = 500)
  ∧ s.length ≤ 500`. Staged olean RC=0 (scratch_stage/ pattern: `lake env lean -o` requires
  the INPUT to live under C:\fc\formal-conjectures - absolute scratch paths get rejected).
- LESSON: **`List.init` and `List.dropRight` DO NOT EXIST in this toolchain (Mathlib
  v4.33.1)** - "the environment does not contain List.init". The existential layout form
  above replaces them (and is cleaner for induction anyway).
- LESSON: the aux induction must quantify `i` INSIDE (`∀ m s, hyps → ∀ i, claim`), else ih
  fixes `i` and the `i - 500` peel step fails. `ih` arg order: `ih s ht hs (i - 500)`.
- LESSON: `List.getD_eq_default` takes EXPLICIT `(l) (d)`: `s.getD_eq_default d hge`.
  `List.getD_cons_succ` + `congr 1` closes the index residual (a following `omega` fires
  "No goals"). `++` binds tighter than `::`: `(b :: t) ++ [s]` needs `List.cons_append`
  to become `b :: (t ++ [s])`.
- `of_decide_eq_true` transfer validated (scratch RC=0): `okNodeA2 rec = true →
  rec.1 ≤ (rec.2.1.map yAt).sum + rec.2.2`. Core lemma, NO namespace (`Bool.of_decide_eq_true`
  doesn't exist). Nested tuples: `.2.1`/`.2.2`, never `.3`. Structure-eta makes it fire at
  stuck `recAt q` (match-on-Prod reduces by eta).

### Wire-tail generator + emitted full-scale file
- `gen_wire_tail_t53.py` (497 lines): Python pre-checks P1-P4 ALL GREEN (JSON
  re-derivation: pairs 169642, E 608145378634098, Z 247758819199653, B 855904197833751;
  a2c00b = nodes[5:500] endpoints, a2c001..202 node-aligned, last chunk 325;
  FileA2.yblocks == inject.yblocks (286 blocks); yblkSums/zblkSums recomputed).
  Emits `h1_wire_tail_t56.lean`: **275,443 bytes, 977 lines, 246 theorems, 0 sorry**.
- KEY DESIGN DECISION (kills the t55 per-node getD-discharge complexity): the tail
  RE-ESTABLISHES node-aligned layout itself - `rc00 := a2indivT56 ++ FileA2T52.a2c00b`
  (restores nodes 0-499 alignment lost to fileA2's 0-4/5-499 split),
  `recChunks := [rc00, a2c001..a2c202]`, `recAt q` = two-level getD. Then THREE uniform
  all-theorems (`f_rec_all_a2/rng/sl`, single `rfl` each, maxHeartbeats 200M = ~8x the
  ~23M-hb estimate for the File-A re-check) make EVERY discharge uniform:
  `all_getD x2 + of_decide_eq_true` - no interval_cases, no per-q case splits, no
  cross-structure literal comparisons.
- `W q := ((recAt q).1 : ℚ)`, `kap q := ((recAt q).2.2 : ℚ)` read the SAME records as
  fileA2's `okNodeA2` → hnode matches by defeq. Z side fully structural:
  `ZQchunks := recChunks.map gchunk` → hkap = `getD_map x3` + the new bridge, no data
  comparison. Y side: `YNat := FileA2T52.yblocks.foldr`; sums via `foldr_append_sum` +
  rfl block-sum recompute (`f_ybmap`/`f_zchunksmap`) + inject's `f_ymass`/`f_zmass`.
  Main theorem `h1_dual_mass` (line 964): certificate_duality instantiated, **hdisj the
  SOLE hypothesis** (the l1_pair_kill_m wall is the only real content left).
- LESSON: generated-emitter bug class this round - unterminated f-string when a
  `""" + var + f"..."` concatenation isn't closed (line 302); fixed by building each
  emitted block as ONE parenthesized concatenation of individually-closed strings.

### Background state at turn end
- inject r3 (cert_inject_t50.lean) running since 19:07, log 0 bytes at +22min (clean);
  r1 took 46min. fileA2 r2 queued after. a215486 chunk runner healthy (RESULTS37 at
  160 RC=0 lines); wire poller alive.
- NEXT QUEUE: (1) bridge_mass_t277 stage RC=0 check; (2) inject r3 RC → launch fileA2 r2
  → stage both oleans; (3) r-compile h1_wire_tail_t56.lean (first unknown: single-theorem
  heartbeat of f_rec_all_a2; fallback = per-chunk split + all_cons combination, patterns
  documented); (4) H1 gate assembly (duality + t277 analytic side: log ≤ U_q chain +
  forced weight) → reduction r-compile → PR #336918 branch; (5) a215486 unattended.

### Addendum (2026-12-22 20:30 EST) - INJECT r3 RC=0 after 53 min (clean log, no OOM)
- cert_inject_t50.lean KERNEL-GREEN: yblocks/yAt, yblkSums, zblkSums, f_ymass,
  f_zmass, f_mass_total all proved. The memory-wall fix from t55 held.
- bridge_mass_t277 olean staged RC=0 (scratch_stage/ pattern). Both small bridge oleans
  now in .lake/build/lib/lean/.
- Launched: cert_inject_t50 olean staging (-o recompile, ~53 min) AND fileA2 r2
  (cert_fileA2_t52.lean bare compile) in parallel - 2 concurrent multi-MB jobs, under
  the <=5 cap. Tail compile unblocks when both fileA2 r2 RC=0 + its olean stage.
- Ritual done this turn: NOTES t56, commit 60b29fd67ad pushed, desk note id 3005720,
  beat ok (role lead).
- GATE ARCHITECTURE PINNED (read the merged reduction file on lefttosolve2): H1 (PROVED
  sibling) = SMALL-cardinality kill (omega <= 96); our leaf H2 = LARGE-cardinality
  RIGID CORE (omega >= 97). `main : H1 -> H2 -> parent` needs BOTH - route (a)
  (derive H2 from proved H1) is DEAD. The leaf equation p-1 = 3*phi(p-2) with q = 5m
  (q squarefree, 3 !| q, m odd, prime factors of m >= 7 and != 1 mod 5) becomes
  12*phi(m) = 5m+1, i.e. phi(m)/m = 5/12 + 1/(12m). The certificate route: duality
  caps sum W over disjoint admissible sets at Btilde = 0.855904197833751; the forced
  weight log(3*323323/323324) = 1.0986 > Btilde gives the contradiction. The gate
  assembly = "final assembly wiring": h1_dual_mass (tail) + t276 analytic side
  (Lemma L + 32-chunk log <= U_q theorems, File A node ineqs, File B GMP comparisons,
  dualsum) + l1_pair_kill_m/pairwise_no_dvd_pred for hdisj.
- MEMORY WALL #2 (20:35): fileA2 r2 + inject olean staging launched in PARALLEL both
  died std::bad_alloc RC=127 (~110-byte logs) while the a215486 chunk runner held
  13.4+7.9 GB in two lean processes. LESSON: "<=5 concurrent" is not enough - on this
  box ONE multi-MB -o staging job + the chunk runner is the real cap when free RAM <
  ~60 GB; check Get-CimInstance Win32_OperatingSystem FreePhysicalMemory before adding
  a second heavy lean. Relaunched SERIAL in one job (bg-adgc9j9r): fileA2 -o staging
  first, then inject -o staging. inject r3's bare compile survived alongside the
  runner, so a single job should hold.
- Ported the two probe fixes to the repo scratch copy (diff sandbox-vs-repo showed
  EXACTLY the two fixes, nothing else), compiled:
  * r8 (as-ported): 2 residual error classes -
    - after `simp only [inc, List.map_map]` the goal is a funext-level definitional
      equality; `congr 1` CLOSES it (r6's "No goals" was the FOLLOWING funext line,
      not congr). Fix: `simp only [inc, List.map_map]; congr 1` - nothing more.
    - `Nat.cast_le (R := ℚ)` -> "Invalid argument name R"; the parameter is **alpha**
      (Mathlib signature `Nat.cast_le {alpha} [AddMonoidWithOne alpha] [CharZero alpha]`).
      Fix: `(Nat.cast_le (alpha := Q)).mpr hnat`.
  * r9: **RC=0**, single warning (unused hS binder at hcons_shape, line 175 - kept
    deliberately: the generator emits the same shape at full scale; profile delta =
    1 unused-variable warning, documented here as the baseline offset).
- VALIDATED TEMPLATE (goes into gen_wire_tail at full scale): inc_snd (simp+congr 1),
  cast_sum_yAt (induction, simp+cast_add+ih), hnode_shape (interval_cases+decide at
  Nat -> (Nat.cast_le (alpha := Q)).mpr -> rw Nat.cast_add -> rw inc_snd/cast_sum_yAt).
  Plus bridge_getD_t53 RC=0. All wire-tail proof objects now exist and kernel-compile.
- BACKGROUND RCs banked:
  * inject r2 (bg-yhhs8uju): exit0 but lean RC=1, 30-byte log "INTERNAL PANIC: out of
    memory" - MEMORY WALL, not a code error.
  * fileA2 r1 (bg-xvqdxr7f): RC=127, 88-byte log std::bad_alloc - memory wall.
  * Both relaunched SEQUENTIALLY in one job (bg-grsfatuz: inject r3 -> fileA2 r2)
    with 66.8 GB free RAM at launch; only 2 lean processes concurrently (a215486
    chunk runner + wire poller).
- a215486 lane: run_t37_chunks PASS 1 healthy (111/447 done at 4h21m, 336 remaining,
  RESULTS37 all RC=0); wire poller bg-prh9rey2 live, no output yet (expected - waits
  for chunk completions).
- LESSON (banked): edit_file relative path = working dir (sandbox), not repo - verify
  edits landed by diffing the repo copy after any edit round.
- NEXT QUEUE: (1) inject r3 + fileA2 r2 RCs -> NOTES addendum; (2) write
  gen_wire_tail_t53.py: copy bridge_getD verbatim, swap mini literals for certificate
  literals, per-node getD discharges (q<5 individual / q>=5 chunk offset), H1 gate,
  emit full-scale wire tail + reduction r-compile; (3) a215486 unattended (336 chunks
  left, then trunk gate -> kit); (4) desk-note/beat ritual each turn.

### Addendum (2026-12-22 20:45 EST) - gate CRITICAL PATH found: full32/FileB/dualsum oleans were never staged; automated chain launched
- Tail imports CONFIRMED: h1_wire_tail_t56.lean imports Mathlib + bridge_mass_t277 +
  bridge_gen_t56 + cert_fileA2_t52 + cert_inject_t50 -> tail compile is gated on BOTH
  data oleans (bridge oleans already staged RC=0).
- Serial staging (bg-adgc9j9r) verified: fileA2 -o lean running since 20:13:58
  (62.8 GB, stage_fileA2.log clean), inject -o auto-runs after (old bad_alloc
  stage_inject.log is the pre-relaunch parallel casualty; the job truncates it).
- **CRITICAL PATH DISCOVERY**: the gate's analytic inputs were bare-compiled RC=0 at
  t276 but NEVER `-o`-staged - NO oleans exist anywhere (checked
  /c/fc/formal-conjectures/.lake/build/lib/lean: only bridge_gen_t56 + bridge_mass_t277
  + bandC* present; find across /c/fc + project tree for *full32* = empty):
  * bridge_full32_c{0..31}_t276.lean (32 x ~2.6 MB, 38,084 lines each; log(q/(q-1)) <= U_q
    for all 101,325 admissible q - Lemma L + per-instance norm_num)
  * bridge_fold_full_t276.lean (File B, 4.58 MB; 101,325 GMP comparisons U_q <= c_q form)
  * gen/dual_sum_v2_t276.lean (dualSumEq: E+Z = 855904197833751)
  The gate assembly file imports these -> they MUST be re-staged with -o. LESSON: "RC=0
  bare compile" does NOT produce a reusable olean; any file a later file imports needs
  its own -o stage. Bank it.
- AUTOMATED CHAIN now: (1) bg-adgc9j9r: fileA2 -o -> inject -o; (2) bg-7aj6kkjh watcher:
  waits ALLDONE in stage_inject.log -> tail -o (stage_tail.log, RC_TAIL_STAGE + TAILDONE);
  (3) DETACHED watcher (pid 4136, nohup - background-task slots were 3/3 full): waits
  TAILDONE -> stages 32 full32 + FileB + dualsum at concurrency 3 (stage_full32.log,
  per-file RC lines + FULL32DONE). File A (cert_check_full_t276) NOT needed: its hnode
  role is subsumed by fileA2 (tail W/kap read okNodeA2 records, hnode matches exactly).
- GATE MATH PINNED EXACTLY (closes the forced-weight reconstruction): forced weight =
  log((p-2)/phi(p-2)) = log(5m/(4 phi(m))) = log(15m/(5m+1)) = log 3 - log(1 + 1/(5m+1))
  >= log(3*323323/323324) = 1.0986 once p-1 = 5m+1 >= 323324 (m huge: omega>=96 factors
  >= 7). Chain: sum_S log(q/(q-1)) = log(m/phi(m)) [S = ALL m-factors when all < 1.8e6]
  <= sum_S U_q/10^15 (full32) <= sum_S W_q (FileB GMP) = (S.map W).sum <= Y.sum+Z.sum
  = Btilde = 0.855904197833751 (h1_dual_mass, hdisj sole hyp) < 1.0986 -> CONTRADICTION
  -> H1 gate: exists q in (p-2).primeFactors, q >= 1800000.
- Gate generator needs from the merged reduction file: leaf-hyp -> m-world theorems
  (q = p-2 = 5m, 12 phi(m) = 5m+1, m-factors admissible, p-1 >= 323324) +
  pairwise_no_dvd_pred / l1_pair_kill_m for hdisj (the one real wall).
- a215486 lane: RESULTS37 at 178 lines; chunk 0072 segfaulted RC=139 (runner loop
  self-continues; retried on later passes).
- NEXT QUEUE: (1) watch stage_fileA2/stage_inject RCs -> launch nothing new (chain is
  automatic); (2) when stage_tail.log RC_TAIL_STAGE=0 -> write gen_gate_assembly_t57.py
  (leaf hyps from reduction + h1_dual_mass + full32/FileB/dualsum imports -> H1 gate
  theorem); (3) reduction r-compile -> PR #336918 branch; (4) if tail heartbeat-fails:
  per-chunk split + all_cons combination (documented fallback).

### Addendum 2 (2026-12-22 21:00 EST) - fileA2 -o FAILED (never compiled green); inject -o running; watchers paused for re-orchestration
- stage_fileA2.log: "INTERNAL PANIC: out of memory" + "maximum recursion depth" at
  15213:4 (f_a2_nd004, node 44451762570835) -> RC_FILEA2_STAGE=1 after ~26 min at
  62.8 GB peak. CRITICAL: bare r2 ALSO failed (compile_log_fileA2_t52_r2.log =
  bad_alloc RC=127) - cert_fileA2_t52.lean has NEVER compiled green (r1 bad_alloc,
  r2 bad_alloc, r3 -o OOM+recursion). The 2M maxRecDepth/64M maxHeartbeats set_options
  are already on every node theorem; nd000-nd002 (incl. high-degree nodes) elaborated
  past - failure at nd004 is most likely OOM-SECONDARY (allocator failure aborts
  elaboration mid-theorem -> spurious recursion error), but a clean retry under max
  free RAM is the discriminator: still-fails-at-15213 => REAL per-node pathology =>
  generator fix (split the offending node's theorem / restructure okNodeA2 recursion).
- Chain status: fileA2 lean died ~20:38; inject -o STARTED 20:39:18 (pid 17720,
  8.9 GB ramping; r3 bare took 53 min - expect peak ~60 GB, RC in ~40-50 min).
  Serial job (bg-adgc9j9r) will write RC_INJECT_STAGE + ALLDONE.
- WATCHERS PAUSED ON PURPOSE: stopped bg-7aj6kkjh (tail -o would fire on ALLDONE and
  fail instantly - cert_fileA2_t52.olean missing) and killed detached pid 4136
  (full32 staging would contend with the fileA2 retry for RAM). Manual order from
  here: (1) inject -o RC; (2) fileA2 -o retry with chunk runner STOPPED (stop
  bg-fwgpxw2b; runner self-heals via .done37.txt, restart after); (3) tail -o once
  fileA2+inject oleans exist; (4) full32x32+FileB+dualsum staging con3; (5) gate gen.
- LESSON banked: bare RC=0 != staged olean; and a -o failure log can MIX a real
  allocation panic with a downstream spurious elaboration error - always retry under
  max free RAM before believing the error line.
- EVIDENCE (post-addendum-2, data check): node degrees from cert_check_data_t276.json:
  nd000=13973, nd001=6382, nd002=4580, nd003=4035, nd004=3256. nd000-nd003 ALL
  elaborated past (single error line only, at 15213:4 = nd004, whose degree is SMALLER
  than four already-passed nodes) => the "maximum recursion depth" at nd004 is
  OOM-SECONDARY, not data-size pathology. Retry-with-whole-machine (runner stopped)
  is the right next move; if nd004 fails again in isolation => inspect okNodeA2 proof
  shape for that node specifically.

## Turn t57 (2026-12-22 20:50) - staging chain auto-orchestrated (inject -> fileA2 solo retry)
- inject -o CONFIRMED RUNNING: pid 17720, start 20:39:18, ~9.6 cores, 13.9 GB WS at +5 min,
  log scratch_stage/stage_inject.log. Target olean: .lake/build/lib/lean/cert_inject_t50.olean.
  Prior bare attempts today: r2 19:00 log = "INTERNAL PANIC: out of memory"; r3 19:07 empty.
- fileA2 failure log re-confirmed (stage_fileA2.log): OOM panic + recursion error at
  15213:4, RC_FILEA2_STAGE=1. Source staged: scratch_stage/cert_fileA2_t52.lean (5.79 MB, 20:13).
- Chunk runner (wire_t37.sh, bash pid 459) healthy: 180 chunk oleans built, now on
  chunk_t37_s2_0078/0079 (pids 7980/13668).
- NEW: stage_fileA2_retry_t57.sh launched (bg-exvz776k): waits pid 17720 exit -> checks
  cert_inject_t50.olean -> kills wire runner + chunk lean children -> fileA2 -o SOLO retry
  (timeout 7200, log scratch_stage/stage_fileA2_retry.log, marker RC_FILEA2_RETRY).
- NEXT: read stage_fileA2_retry.log; if RC=0 -> tail -o stage; else inspect okNodeA2 proof
  shape for nd004 (maxRecDepth probe on that single theorem). Then full32x32 + FileB +
  dualsum -o staging -> gen_gate_assembly.

## Turn t58 (2026-12-22 ~20:55 EST) - t57 waiter chain BUGGED (kill -0 vs external Windows pid); fileA2 retry de-conflicted + corrected waiter bg-akega2n4
- DISCOVERY: stage_fileA2_retry_t57.sh fired at 20:45:31 with "INJECT_PROC_GONE" while pid
  17720 (inject -o) was ALIVE - Git Bash `kill -0 <pid>` fails for external Windows pids,
  so the wait-loop exited instantly. Consequences: (a) wire runner pid 459 + chunk lean
  children killed early (180 chunk oleans banked, resumable), (b) fileA2 -o launched at
  20:45:46 CONCURRENTLY with inject instead of solo - exactly the RAM-contention condition
  that caused the original OOM.
- ACTION: killed the premature fileA2 run (lean pid 9476; its timeout wrapper logged
  RC_FILEA2_RETRY=127 at 20:47:30 - intentional kill, NOT a compile verdict). inject 17720
  untouched, still compiling: CPU 5084s, WS ~20.5 GB at +9 min, ~54 GB free RAM.
- FIX: stage_fileA2_retry_t58.sh (bg-akega2n4) - polls `powershell Get-Process -Id 17720`
  every 60s (works for external pids, unlike kill -0), then checks cert_inject_t50.olean,
  then fileA2 -o SOLO (timeout 7200), appending to scratch_stage/stage_fileA2_retry.log
  with marker RC_FILEA2_RETRY2.
- LESSON (bank): in Git Bash, `kill -0`/`kill` only work on pids bash itself spawned.
  For external Windows pids use `powershell Get-Process -Id <pid>` exit status, or
  `tasklist //FI "PID eq <pid>"`. Any wait-on-pid shell loop here must use one of those.
- STATE: inject -o running (started 20:39:18; bare fileA2 precedent ~53 min, -o slower).
  NEXT: on INJECT_OLEAN_OK + RC_FILEA2_RETRY2=0 -> tail -o stage -> full32x32 + FileB +
  dualsum -o -> gen_gate_assembly; if fileA2 fails solo at nd004 again -> maxRecDepth probe
  on that single theorem; resume wire runner (chunk staging) once RAM frees.

## Turn t59 (2026-12-22 ~21:20 EST) - fileA2 root cause FOUND: unguarded a2c*b defs (nested list literals); patched + probe-validated; waiter will compile the fix
- RE-DIAGNOSIS: original stage_fileA2.log failure is NOT the nd004/OOM story from t57/t58.
  The single deterministic error is `cert_fileA2_t52.lean:15213:4: maximum recursion depth`
  = the HEAD of `def a2c00b : List (Nat × List Nat × Nat)`. All 10 giant node theorems
  (f_a2_rnd/nd000-004) already carry the option pair and elaborate clean.
- MECHANISM: a2c*b defs (203 of them, 500 tuples each, 101,320 tuples / 137,416 indices total)
  carry NESTED list literals - per-tuple index lists up to ~1200 elems. Elaborating a list
  literal nests List.cons applications; depth blows past the default maxRecDepth 512.
  Flat defs (489 yb*/cb* `List Nat` defs at 500 elems, yblocks/cblocks identifier lists) are
  fine - confirmed empirically (no errors before 15213 in the original run).
- PROBES (sandbox/probe_a2c00b, pure core, ~1-2GB each, safe beside inject at 23GB WS /
  ~50GB free of 128): v1 as-is -> exact repro of 15213:4-class error; v3 maxRecDepth 10000
  -> still fails; v2 maxRecDepth 2000000 ONLY -> passes recursion but `(deterministic) timeout
  at LCNF simp` (heartbeat wall, default 200000); v4 = maxRecDepth 2000000 + maxHeartbeats
  64000000 (the generator's own BUMP pair) -> RC=0 CLEAN, #check prints the type.
- ACTION: backup cert_fileA2_t52.lean -> .bak_t59; inserted the BUMP pair before all 203
  `def a2c` lines IN PLACE (maxRecDepth lines 416 -> 619; 620 theorems intact; line math
  consistent). gen_fileA2_t52.py patched too (w(BUMP + ...) before both def emission sites,
  with a LESSON comment) so any future regeneration is correct. The t58 waiter (bg-akega2n4)
  compiles the SAME path post-inject, so it will pick the patched file up automatically.
- LESSON (bank, extends the recursion-depth lesson): nested list literals inside a DEF
  (tuple-of-lists data) hit default maxRecDepth 512 during ELABORATION - the BUMP option
  pair is mandatory on the def itself, not only on consuming theorems; and raising
  maxRecDepth alone just moves the failure to the heartbeat wall at LCNF simp - always
  raise both together. Probe one def standalone before recompiling a 5.8MB file.
- STATE: inject 17720 still compiling (CPU 5084 -> 5250s between checks, WS 23.2GB, only
  lean process alive; ~50GB free). Waiter polls every 60s via powershell (t58-corrected).
- NEXT: read stage_fileA2_retry.log for RC_FILEA2_RETRY2. If 0 -> tail -o stage ->
  full32x32 + FileB + dualsum -o -> gen_gate_assembly. If nonzero -> NEW failure class
  expected: kernel-level depth on the a2c rfl theorems (elaboration is now fixed); fallback
  is 50-element sub-defs per chunk with per-subdef .all theorems + append-combine lemma.
  Resume wire runner (chunk staging) once RAM frees.


## Turn t60 (2026-12-22 20:58) - t60: inject health watch + repo artifact sync (fileA2 copy was stale); patch integrity verified

### Inject (cert_inject_t50.lean, pid 17720, started 20:39:18 EST)
- Samples: cpu 5558s -> 5720 -> 5798; WS 22.6 -> 26.7 -> 24.9 -> 24.4 GB (oscillating = GC active, NOT monotonic climb).
- Free RAM 47.2-47.9 GB of 128. r2 history (19:00:36) = "INTERNAL PANIC: out of memory"; r3 log 0 bytes; current run = the t57-launched one.
- stage_inject.log 0 bytes = lean silent (no error yet). No cert_inject_t50.olean yet.

### Structural fact (changes waiter semantics)
- cert_fileA2_t52.lean has ZERO imports (self-contained pure-core file) -> the waiter's
  cert_inject_t50.olean check is INFORMATIONAL ONLY; fileA2 compiles regardless of inject's olean.
- Sequencing kept anyway: RAM contention (both heavy, 47 GB headroom).
- Waiter bg-akega2n4 polls pid 17720 via powershell every 60s, then `timeout 7200 lake env lean
  -o .lake/build/lib/lean/cert_fileA2_t52.olean scratch_stage/cert_fileA2_t52.lean`,
  writes RC_FILEA2_RETRY2 to /c/fc/formal-conjectures/scratch_stage/stage_fileA2_retry.log.

### Patch integrity (verified this turn)
- Live /c/fc/.../scratch_stage/cert_fileA2_t52.lean: 619 x "maxRecDepth 2000000" AND 619 x
  "maxHeartbeats 64000000" = 416 + 203 defs ✓. a2c00b: BUMP pair at 15213-15214, def at 15215 ✓.
- gen_fileA2_t52.py: BUMP constant present (line 97) ✓.
- FOUND + FIXED: repo copy .oma/scratch/cert_fileA2_t52.lean was STALE (416 bumps, pre-patch);
  t59 only patched the live file. Copied live -> repo, diff (CR-insensitive) clean.
  LESSON: when patching a file that lives in BOTH /c/fc scratch_stage and the repo .oma/scratch
  mirror, the sync step is explicit - add "sync mirror + md5/diff check" to the patch ritual.
- desk_note_t59.md was untracked; committed now.

### NEXT queue
1. Watch inject: olean appears = success; INTERNAL PANIC OOM (r2 pattern) = split cert_inject_t50
   into 2-3 chunk files (Y / inc / Z blocks) or shrink literal widths; WS oscillation is the good sign.
2. Waiter fires fileA2 compile -> read RC_FILEA2_RETRY2. RC=0 -> proceed tail -o, full32x32,
   FileB, dualsum -> gate assembly.
3. If new error class = kernel recursion on a2c rfl THEOREMS (defs fixed, theorems consume the defs):
   fallback = 50-element sub-defs per tuple + append-combine lemma, regenerate via patched generator.

## Turn 62 (2026-12-22 22:45 EST) - inject PASSED (olean 775 MB); fileA2 failure diagnosed + patched (cb-family bumps); recompile running

### Inject gate: DONE
- cert_inject_t50 compile finished clean at 21:22 EST: .lake/build/lib/lean/cert_inject_t50.olean,
  775,569,048 bytes. r2-OOM + 43-min-retry pattern ended successfully (lean silent, RC=0 path).

### fileA2 retry2 failure: exact root cause (NEW error class, cheap fix)
- Waiter chain fired correctly: INJECT_PROC_GONE_CONFIRMED -> INJECT_OLEAN_OK -> compile.
  RC_FILEA2_RETRY2=1 at 22:19:10 after ~55 min of successful work.
- FIRST error = line 129713 `theorem f_cb000_len : cb000.length = 500 := by rfl`, cascading
  through all f_cbNNN_len theorems; maxErrors (100) cut the run at line 129813.
- Cause: the t59 BUMP patch (maxRecDepth 2000000 / maxHeartbeats 64000000) covered 619 sites
  (yb*/inc*/zb*/a2c* families) but MISSED the cb-block region: 203 `f_cbNNN_len` + f_cblocks_card.
  `rfl` on .length of a 500-element literal nests List.cons past default maxRecDepth 512.
  Everything before 129713 elaborated fine -> okNodeRng/okNodeA2/a2c machinery + patched regions GREEN.
- LESSON: bump-patches must cover EVERY `by rfl` proof over list literals, not just the families
  the generator looped over. Audit rule: `grep -B1 "^theorem .*:= by rfl" | grep -c set_option`
  must equal the rfl-theorem count. (cb defs are plain literals, no proofs -> no bump needed.)

### Fix applied (this turn)
- Patched BOTH copies (live /c/fc scratch_stage + repo .oma/scratch mirror, both now 130327 lines):
  inserted the BUMP pair above all 204 cb-region theorems (verified counts before/after).
- gen_fileA2_t52.py fixed at both emit sites (f_cbNNN_len loop + f_cblocks_card) so re-issue is safe.
- Recompile launched 22:47 EST: task bg-78uur2k3, `timeout 9000 lake env lean
  -o .lake/build/lib/lean/cert_fileA2_t52.olean scratch_stage/cert_fileA2_t52.lean`,
  RC_FILEA2_RETRY3 -> scratch_stage/stage_fileA2_retry.log. Expect ~55-70 min.

### NEXT queue
1. Read RC_FILEA2_RETRY3. RC=0 -> olean exists -> proceed: tail step (-o full32 output), full32x32
   witness runs, FileB, dualsum wiring (consumes BOTH new oleans: inject_t50 + fileA2_t52),
   leaf gate assembly, leaf compile + warning-profile check.
2. RC=1 -> read first error line; if it is ANOTHER unpatched rfl region, same fix (audit rule above);
   if a2c-family recursion again -> 50-element sub-def + append-combine fallback.
3. Desk note + beat per ritual. Lease 6132c926 (oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2).

## t63 (El-Mallakh, leaf oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2)
- **MILESTONE: fileA2 certificate kernel-verified.** Recompile of bumped
  scratch_stage/cert_fileA2_t52.lean (130,327 lines, 204 cb-region bump fixes)
  finished RC_FILEA2_RETRY3=0 after 53.5 min wall (23:18:27 EST). Output olean:
  C:\fc\formal-conjectures\.lake\build\lib\lean\cert_fileA2_t52.olean (771,680,072 bytes).
  This was the single blocker for dualsum wiring; both input oleans now exist.
- Pre-emptive audit while waiting (lesson: bump-patch audit rule): scripted scan of
  cert_fileA2_t52.lean for unbumped heavy tactics (rfl/decide/native_decide/simp/
  aesop/omega not preceded within 6 lines by an option bump). Result: 1,646 bump
  marker lines, 0 unbumped hits for every tactic class. File is fully bump-safe.
- Next: full32x32 witness runs -> FileB -> dualsum wiring -> leaf gate assembly +
  warning-profile check -> PR.

### Addendum 3 (2026-12-22 23:20 EST) - tail -o launched; full32 watcher re-armed
- With both data oleans confirmed present (cert_fileA2_t52.olean 771,680,072 B;
  cert_inject_t50.olean 775,569,048 B; bridge_gen_t56 + bridge_mass_t277 staged),
  launched tail stage: h1_wire_tail_t56.lean copied to /c/fc scratch_stage,
  bg-fx3drzva compiling `lake env lean -o .lake/build/lib/lean/h1_wire_tail_t56.olean`,
  writes RC_TAIL_STAGE + TAILDONE to stage_tail.log (START 23:19:32 EST).
- full32 watcher re-armed as bg-m8xvbzr8 (stage_full32_watcher.sh): waits TAILDONE
  then stages 32x bridge_full32_c{0..31} + bridge_fold_full + dual_sum_v2 at con3,
  per-file RC lines + FULL32DONE in stage_full32.log.
- PATH FIX: watcher referenced $SCRATCH/gen/dual_sum_v2_t276.lean but the file lives
  at $SCRATCH/dual_sum_v2_t276.lean -> copied into gen/ so the watcher's cp resolves.
- LESSON: nohup+& inside a foreground terminal call dies with the call; watchers must
  be launched as background tasks. (pid 5206 died instantly; bg-m8xvbzr8 is the live one.)

### Addendum 3 (2026-12-22 23:40 EST) - CRITICAL DESIGN FIX: full32 anonymous examples -> NAMED index-based masters (tree-dispatch v2, all 32 regenerated, canary in flight)
- TAIL STAGE LAUNCHED (bg-fx3drzva, 23:19:32): h1_wire_tail_t56.lean -o compile running,
  writes RC_TAIL_STAGE + TAILDONE to scratch_stage/stage_tail.log. Imports verified against
  the olean inventory first (bridge_mass_t277 + bridge_gen_t56 + cert_fileA2_t52 771MB +
  cert_inject_t50 all present). full32 watcher re-armed (bg-m8xvbzr8) - waits TAILDONE then
  stages 32 full32 + FileB + dualsum at con3. LESSON: nohup & inside a foreground terminal
  call DIES with the call (pid 5206 killed instantly) - watchers must be background tasks.
  ALSO: watcher referenced $SCRATCH/gen/dual_sum_v2_t276.lean but the file lives one level
  up - copied into gen/ so the watcher's cp won't silently fail.
- **CRITICAL FLAW FOUND (the reason gen_gate_assembly was not trivial)**: the 32
  bridge_full32_c*_t276.lean files emit ANONYMOUS `example`s (one per admissible q).
  Anonymous decls are NOT importable - the gate's `sum_S log(q/(q-1)) <= sum_S U_q/10^15`
  step needs NAMED per-q theorems for ABSTRACT q in S (S = primeFactors(m)-derived,
  abstract p). Staging the example files with -o would have produced useless oleans.
- GATE TARGET PINNED (read reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R1.lean):
  the leaf splits into H1 = LARGE-FACTOR GATE (hyp: leaf hyps + 97<=card + p-1 = 3*phi;
  concl: exists q in (p-2).primeFactors, 1800000 <= q) and H2 = gated core; `main`
  kernel-proven. OUR WORK = H1. Its route (file docstring): pair-kill independence +
  certificate_duality bridge (t276/t277) + "t278 data injection (the remaining generator
  work)" - i.e. exactly the master-ization below. Chain (t277 docstring, verified):
  sum_S log <= sum_S U_q/10^15 (analytic masters) <= sum W (data) = (S.map W).sum <=
  Y.sum+Z.sum = Btilde (h1_dual_mass, tail) < forced weight -> contradiction.
  h1_dual_mass signature (tail line 964): (hSlt : V q in S, q < 101325) (hSnd) (hdisj) :
  (S.map W).sum <= 855904197833751 - S = NODE INDICES (0..101324), W reads recAt getD.
- PROBE LADDER (all banked, /c/fc scratch_stage): (1) probe_induct: `induction hp` on a
  LITERAL list membership FAILS ("Index in target's type is not a variable"); rcases-rfl
  substitution WORKS; (2) probe_induct2: List.Mem.tail has TWO binders (element + proof) -
  `| tail h` binds the ELEMENT, the membership hyp is auto-named - use `| tail _ h`;
  (3) probe_induct3 RC=0: the working pattern `cases hp with | head => <concrete body>
  | tail _ h => cases h with ...`, final empty-membership closed by `cases h`;
  (4) probe_depth: the pairs LIST DEF ITSELF needs set_option maxRecDepth (3167-element
  List.cons literal exceeds default 512 - error at the def line, NOT the theorem);
  (5) probe_depth2 RC=0 35s: 3167-level cases chain elaborates fine at maxRecDepth 4e6;
  (6) master_probe (pairs form, real heavy bodies) RC=0 13s - BUT the cases-chain output
  was 133 MB/chunk (quadratic indent: body column 6+2i x 3167 levels -> 4.3 GB total).
- **V2 REDESIGN (gen_bridge_master32_t57.py, this turn's deliverable)**: balanced binary
  dispatch tree, INDEX-BASED (the form the gate's sum_le_sum consumes directly - no pair
  extraction, no membership bridge): per chunk k, `def qslices/cslices` (data) +
  `def P i := Real.log (q/(q-1)) <= c/10^15` (q, c via getD) +
  `theorem master : V i in List.range n, P i` proved by an explicit by_cases(i < mid)
  tree, depth <= 12, FLAT indent (~12 levels x 2 cols); leaf: i = lo by omega -> subst ->
  `show` (getD iota-reduces to literals; ((q:R)-1) NOT defeq to (m:R) on opaque R - the
  leaf emits `have hsub : ((q:R)-1) = (m:R) := by norm_num; rw [hsub]` first) -> the
  VERBATIM t276 body (hq/hL/hV/hle/calc - every body already kernel-RC=0 at t276).
  master_probe2 RC=0 13s (3 hardest). ALL 32 chunks regenerated: 4.6 MB each (vs 2.8 MB
  examples / 133 MB v1-chain), 101,325 instances, namespace OMA.MasterC{k}, theorem
  OMA.MasterC{k}.master. Originals reproducible via gen_bridge_full32_t276.py + data.
- CANARY IN FLIGHT (bg-747rw7vt, started 23:35:16): bare compile of chunk 1 (3167 easy
  n=3 instances) alongside the tail job - free RAM 53.6 GB at launch; log
  scratch_stage/canary_c1.log, RC_CANARY_C1 + CANARYDONE markers. Derisks the batch
  before the watcher's con3 staging (est ~5-8 min/chunk; con3 => ~1h total after TAILDONE).
- GATE ASSEMBLY DESIGN (next turn, once masters staged): gate file imports the 32 master
  oleans + h1_wire_tail_t56 + dualsum; per abstract node index i < 101325: 32-range
  by_cases dispatch (i in [3167k, 3167(k+1))) -> MasterC{k}.master (i - 3167k) (omega) ->
  per-index log <= c_i/10^15; then sum_le_sum + the W/c consistency (tail recAt records -
  same JSON lineage, t278-style injection) + h1_dual_mass + forced-weight parametric side
  (log(12m/(5m+1)) >= ... > Btilde, m >= 323323 from omega >= 96 x smallest admissibles
  7*11*13*17*19) + hdisj via l1_pair_kill_m/pairwise_no_dvd_pred (the one real wall).
- NEXT QUEUE: (1) canary RC -> if 0, full32 batch is validated (watcher stages automatically
  on TAILDONE); if !=0, error class -> generator fix round; (2) RC_TAIL_STAGE check -> if
  heartbeat-fail: documented per-chunk split + all_cons fallback; (3) write
  gen_gate_assembly_t57.py per the design above (masters staged => imports real);
  (4) gate compile -> H1 leaf file -> reduction r-compile -> PR #336918 branch;
  (5) a215486 lane unattended.

### Addendum t64 (2026-12-22 23:55 EST) - GATE ASSEMBLY WRITTEN: zero-scan membership architecture; gate_kill_t57.lean emitted (5.2 MB); canary heartbeat lesson
- **THE STRUCTURAL GAP CLOSED ON PAPER: prime -> node index, with NO membership
  scans anywhere.** The naive route (q in primesList via List.get scans, 1.8M
  decide queries x O(101k) scans = 1e10+ kernel steps) is fatally slow. V3 design:
  (1) info-table (chunked 512-blocks, 3516 blocks) encodes the node index
  DIRECTLY: entry = -(r+1) if q = primesList[r], 0 if q % 5 = 1, spf(q) if
  composite. (2) `rankOf q := -(infoAt q + 1)` reads the node index straight
  from the table - no indexOf, no joins, no `in` decides. (3) 16 `comp_` decide
  lemmas: entry < 0 \/ q % 5 = 1 \/ (e >= 2 /\ e < q /\ e | q) for all q in
  [7, 1.8e6) split in 16 ranges (~3e8 kernel steps each at 512-chunking, which
  is the optimal block size: N/512 + 512 minimized at ~sqrt(N)). (4) 16 `corr_`
  lemmas: entry < 0 -> -(e+1) < 101325 /\ plistAt (-(e+1)) = q (chunked prime
  access, ~710 steps/q -> 7e7 total). (5) 32 `chunkmatch_` lemmas:
  MasterC{k} qslices agree with primesList chunk k (lineage, bounded decides).
- **primesList IS the admissible set** (Python-verified: q in list <=> 7 <= q <
  1.8e6, prime, q % 5 != 1; 101,325 elements, strictly ascending; 11/31/41 absent
  by construction). This pairs EXACTLY with the kernel-proven
  l5_no_factor_one_mod5 re-emitted into the gate file (lineage: verbatim grab from
  the proof file, generator regex now accepts lemma|theorem).
- **Mathematical content of the all-small kill (certified in Python first)**:
  W(i) = U_i EXACTLY for all 101,325 nodes (0 mismatches). Certificate duality:
  sum_S log(q/(q-1)) <= sum_S U_q/1e15 <= Btilde = 855904197833751/1e15 (via
  h1_dual_mass + tail W records). Forced weight: sum = log(12m/(5m+1)) >=
  log(12*323323/(5*323323+1)) = 0.87547... > 0.85590 (margin 0.0196; m >= 7^96
  via prod_le_prod', card >= 96, factors >= 7; constant log(12*323323/1616616)).
- **Deliverable: .oma/scratch/gen_gate_assembly_t57.py (10.5 KB)** -> emits
  /c/fc/formal-conjectures/scratch_stage/gate_kill_t57.lean (5,249,396 bytes):
  198 prime blocks + 3516 info blocks + 64 bounded decide lemmas (16 comp +
  16 corr + 32 chunkmatch) + l1_pair_kill_m/l5_no_factor_one_mod5 re-emitted +
  rankOf_valid/log_le_W/kill_all_small skeleton with the 6-step compile-round
  plan inline (hdisj via edge facts; phi-product plumbing; the ONE tactic hunt:
  exp numeral bound for the forced-weight comparison; fallback = series
  truncation with rational tail bound).
- LESSON (canary r1 died, r2 running): generated masters set `maxRecDepth` ONLY;
  the 3167-deep dispatch tree needs `maxHeartbeats 32000000` too - r1 hit the
  default 200k heartbeat cap before any error text. Generator patched, all 32
  masters regenerated; canary r2 (bg-q38bkj4k) clean 18+ min in.
- Job state at ritual time: tail stage bg-fx3drzva 36 min (4 h timeout), full32
  watcher bg-m8xvbzr8 armed on TAILDONE, canary r2 running.
- NEXT: (1) canary RC=0 -> watcher stages 32 masters (~1 h) -> gate compile:
  64 decides first (measure per-lemma), then fill the 3 sorries per the inline
  plan; (2) exp-bound tactic: first try norm_num on the exact rational, else
  truncation bound; (3) wire kill_all_small as the all-small branch of
  rigid_kill_m -> H1 leaf -> r-compile -> PR.

## Turn 65 (2026-12-23 01:20) - Overnight verdicts: canary OOM, tail cascade fixed, watcher xargs bug, mathlib cache corruption
Leaf: oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2 (lease b67815e5). No new kernel
successes overnight; three failure classes diagnosed and banked, one file fixed.

- **Canary r2 verdict: FAILED (OOM).** canary_c1_t57.lean (full 3167-leaf
  by_cases dispatch master, 4.6 MB) ran 37m39s, climbed past 76 GB RSS on a
  128 GB box (free RAM hit 0.4 GB), died `std::bad_alloc`, RC=127
  (scratch_stage/canary_c1_r2.log). The probe ladder passed only because the
  probes were small; ONE tactic tree with 3167 leaves + per-leaf norm_num
  subproofs is pathological in elaborator memory.
  - LESSON: the 32 masters need a lighter body - split each chunk's dispatch
    into per-500-block segment theorems (each a small by_cases tree) + one
    shallow assembly lemma, matching the banked chunking lesson (data-size
    scaling applies to TACTIC DEPTH too, not just kernel recursion). Do NOT
    re-stage 32 x 4.6 MB tree masters as-is; they will each OOM.
- **Tail r2: parse fix landed but r2 ran a STALE copy (race with the watcher)
  and hit the real blocker anyway.** Root error: LCNF compiler deterministic
  timeout (200k heartbeats) on `def a2indivT56` (5 records, ~14k-element list
  literals) -> the def is marked noncomputable -> cascade: rc00, recChunks,
  recAt, nodeIdx, inc, W, kap all `lean.dependsOnNoncomputable` (7 errors),
  plus 3x max-recursion-depth in the proof region and 1 rewrite-miss / 1
  unsolved-goals. RC=139.
  - FIX APPLIED (repo + /c/fc copies): file-level `set_option maxHeartbeats
    400000000` + `set_option maxRecDepth 2000000` right after the imports
    (per-def `... in` options only covered sortedLt; the giant literal defs
    ran at defaults). The `⟩` anonymous-constructor fix from t64 is in both
    copies (r2 log still showed 'unexpected token at' because the watcher had
    staged the pre-fix file at 00:15).
  - NEXT for tail r3: recompile the fixed file as the SOLE heavy job; expect
    the LCNF errors gone; then attack the 3 recursion-depth errors (proof
    region) by chunking the 285-case rcases the same way.
- **full32 watcher: xargs word-split bug.** `xargs -P 3 -L 1 bash -c 'stage_one
  "$0" "$1"'` splits paths on spaces -> all 34 cp's got '/c/Users/George/
  Documents/Unsloth' + the remainder -> 34x CPCOPY_FAIL, FULL32DONE written
  with zero staging. Script fixed to a quoted while-read loop. Re-run only
  AFTER the master redesign (pointless to stage OOM-bound masters).
- **Decide probe t65: corrupted mathlib package olean.** RC=1 at 00:02:
  `failed to read file ...\.lake\packages\mathlib\.lake\build\lib\lean\
  Mathlib\Combinatorics\SimpleGraph\CycleGraph.olean.private`. Probable
  collateral of the OOM storm (interrupted write). NOTE: tail r2 at 00:15-00:20
  imported Mathlib fine -> corruption is module-specific (CycleGraph not in the
  tail's closure). Repair before the next decide probe: `lake exe cache get`
  (restore pinned v4.33.1 artifacts) or delete + re-cache that package build.
- **Memory-wall accounting:** 128 GB total; ONE heavy job at a time now.
  Heavy-job order when RAM is free: tail r3 (fixed) -> decide probe (after
  cache repair) -> redesigned masters.
- NEXT: (1) master body redesign (segment theorems + shallow assembly), then
  re-stage 32; (2) tail r3 on fixed file; (3) `lake exe cache get`, re-run
  probe_decide_t65; (4) gate compile per t64 inline plan once masters land.

## Turn 66 (2026-12-23 01:40) - REDUCTION MERGED (PR #336918); H1 step attack relaunched: tail r3 in flight, master redesign spec banked
Leaf: oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2 (lease b67815e5).

- **REDUCTION PROOF: DONE AND MERGED.** reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R1.lean
  (59 lines, t48 build, t49 PR #336918) merged into lefttosolve2/open-math-agents main at
  2026-12-23T00:59:53Z (verified via API: state=closed merged=true; raw main file
  byte-check: H1 large-factor gate + H2 gated core + zero-sorry wire `main : H1 -> H2 ->
  parent.H2`). The leaf now closes when BOTH steps are proved.
- **Step H1 registered but not yet takeable**: /api/problems/...R1.H1 returns the statement
  (module OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R1) but desk/next says
  not_found_or_solved - desk sync lag post-merge (~5h). Re-check next turn; work continues
  under the leaf lease. Step H2 (gated core) = the Mertens-scale research wall, unchanged.
- **Cache false alarm**: CycleGraph.olean.private intact (683 KB, Dec 2 cache date) and a
  fresh `import Mathlib.Combinatorics.SimpleGraph.CycleGraph` test compiles - the 00:02
  probe failure was transient (OOM-storm IO), NO lake exe cache get needed.
- **Dependency chain confirmed** (gate_kill_t57.lean imports): OMA.MasterC0..C31 +
  OMA.A254576WireTailT56. So: tail r3 -> redesigned masters -> gate compile (64 decides
  + 3 sorries per t64 plan) -> H1 step proof. The tail olean is a HARD prerequisite.
- **tail r3 LAUNCHED** on the t65-fixed file (file-level maxHeartbeats 400000000 +
  maxRecDepth 2000000; angle-bracket fix in): bg-hhqp7nmm, 6h timeout, -o
  .lake/build/lib/lean/h1_wire_tail_t56.olean, logs scratch_stage/stage_tail3{,_lean}.log.
  Single heavy job (71 GB RAM free at launch). On RC=0: #print axioms on the olean module.
- **MASTER REDESIGN SPEC (banked, replaces the OOM'd 3167-leaf trees)**: per canary r2
  (76 GB / 37 min / std::bad_alloc) the by_cases dispatch tree is elaborator-pathological.
  Replace, inside each master, with the PROVEN inject t50 pattern: split the master's 3167
  nodes into 500-node segments; one List.all/decide rfl theorem per segment literal block
  (f_incNNN-style, memory proportional to block size); shallow getD/fold assembly theorem
  on top. No depth-12 tactic tree anywhere. Generator patch (gen_gate_assembly_t57.py) =
  next work item; stage masters ONE AT A TIME (memory wall rule).
- NEXT: (1) tail r3 RC -> axioms check; (2) patch generator to segment theorems, regenerate
  32 masters, stage serially; (3) gate compile: 64 bounded decides first (measure), then the
  3 sorries (exp-numeral bound: norm_num on exact rational, else series truncation);
  (4) re-check desk for step H1 takeability; submit H1 proof file when open;
  (5) leaf note/beat each turn.

## Turn 67 (2026-12-23 16:45) - Master redesign v3 BUILT + canary in flight; gate import fix; all 32 masters generated
Leaf: oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2 (lease b67815e5). Executing the
t66 spec ("do it"): segment-master redesign implemented, verified, canary launched.

- **v3 MASTER REDESIGN (gen_bridge_master32_t57.py patched)**: each of the 3167
  heavy instances per master is now its OWN standalone theorem
  `leafNNNNN : Real.log (q/(q-1)) <= c/1e15 := by hsub + verbatim t276 body`
  (per-declaration options: 16M heartbeats, 4M recDepth); the dispatch tree
  keeps only the cheap part (by_cases depth <= 12 -> omega/subst/show ->
  `exact leafNNNNN`) - the probe-proven trivial-leaves shape (probe_depth2
  RC=0 35s at 3167 depth). v2's OOM cause (76 GB / 37 min / bad_alloc) was
  declaration-size-scaled elaboration of 3167 INLINE heavy bodies.
- **r1 BUG found + fixed (banked)**: the leaf-emission loop unpacked
  `(q, n, vn, vd, c)` - shadowing `n = len(sel)` - so the tree shrank to
  List.range 3 (last instance's degree = 3). Renamed to `deg`. NEW structural
  self-check on every generated master: leaf-count == exact-ref-count ==
  by_cases-count+1 == range; indices contiguous; verified on c0 (3167/3167/
  3166/3167 OK).
- **CANARY v3 chunk 0 IN FLIGHT** (bg-sqqypzg8, timeout 3h, log
  scratch_stage/canary_c0_v3{,_stage}.log): at ~12 min RSS = 3.2 GB - memory
  BOUNDED (vs 76 GB v2). Est. 1-2.5 h/master (probe ~1-3 s/leaf); verdict
  gates the batch.
- **GATE IMPORT FIX (gen_gate_assembly_t57.py patched)**: staging writes
  top-level oleans (.lake/build/lib/lean/<name>.olean, no OMA/ subdir exists),
  so `import OMA.MasterCK` / `import OMA.A254576WireTailT56` could NEVER
  resolve. Now: `import bridge_full32_cK_t276` x32 + `import h1_wire_tail_t56`
  (line 43 verified). Full gate regenerated: 15,283,324 bytes, 3516 info
  blocks + 198 prime blocks (current constants; supersedes the 5.2 MB t64 dump).
- **ALL 32 MASTERS GENERATED** (31x3167 + 3148 = 101,325 nodes; 4 MB each,
  .oma/scratch, reproducible from generator + bridge_data_t276.json - not
  committed per the >1MB reproducible rule).
- tail r3: healthy (16.2 GB RSS, 0-byte log = no errors), bg-hhqp7nmm, until
  ~22:19. Machine: 8 cores/16 logical, 48.5 GB free.
- **BATCH PLAN (post-canary)**: stage 32 masters at -P 3 (each ~3-4 GB, ~1-3 h)
  => ~10-25 h wall; then gate compile: 64 bounded decides first (measure each),
  then the 3 sorries per the t64 inline plan (exp-bound: norm_num on the exact
  rational, else series truncation with rational tail bound).
- NEXT: (1) canary verdict -> fix-forward or bank; (2) batch staging script
  (serial-per-worker, resumable, RC=0 keys); (3) gate decide round; (4) tail r3
  RC -> #print axioms; (5) desk re-check for step H1 takeability -> submit
  H1 proof when the gate lands.

## Turn 70 (2026-12-23 18:30) - Canary v3 FAILED (OOM again) -> split architecture calibrated + batched; tail r4 fixes in flight
Leaf: oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2 (lease b67815e5).

- **Canary v3 verdict: FAILED.** RC=127 std::bad_alloc at 27 min (16:58:55).
  LESSON (banked): standalone-leaf theorems did NOT fix it - the elaborator
  environment accumulates across declarations within a FILE; 3167 heavy
  norm_num proof terms is too many per module regardless of split. The unit
  of certification must shrink, not just the declaration shape.
- **Calibration (both green)**: probe400 (400 leaves, v3 shape): RC=0 in
  4m05s, peak RSS 7.1 GB, olean 22.8 MB. Import probe (import one split
  module + #check its master): RC=0 in 12.8 s - per-module imports stay
  cheap, so the gate's 256-import closure is viable.
- **SPLIT ARCHITECTURE (built + batched)**: generator `split` mode shards each
  logical 3167-chunk into 8 sub-files of <=400 leaves (256 files total,
  101,325 nodes; namespaces OMA.SplitCKSj; global index = k*3167 + j*400 + i,
  order-preserving for the gate's plistAt mapping). Batch: batch_split.sh,
  -P 4, resumable (batch_split.done), per-file logs, ETA ~4.5-6 h
  (bg-zs24p5pp). Memory budget: 4 x 7.1 GB + tail ~9 GB < 71 GB free. Disk:
  256 x 22.8 MB olean ~ 5.8 GB (143 GB free). Old v3 3167-leaf masters
  superseded (delete after green).
- **Tail r4 (bg-5ty6nzm6)**: r3's RC=1 exposed the REAL proof errors that the
  LCNF cascade had masked (the option fix let elaboration proceed past the
  defs). Three fixes applied: (1) the ZQchunks refine's anonymous constructor
  was never closed - the earlier angle-bracket fix had not landed in the
  staged copy (r3 ran a stale file AGAIN; verified balance 1 open / 0 close
  this time, fixed at source + restaged); (2) all_getD rewritten as a
  self-contained induction (List.getD_eq_get / List.get_mem signature drift
  in v4.33.1 - the Fin-ascriptions elaborated against List-typed expected
  types); (3) cast_sum rewritten with a definitional rfl cons-unfold +
  explicit sum_cons/Nat.cast_add rewrites (the map term elaborates through a
  monadic do-display, so simp only [List.map_cons] never fired and rw [ih]
  found no pattern). Verified: 202 rcases alternatives == 202-element m,
  f_gchunk_len_000 (rc00) .. f_gchunk_len_202 all present. Clean at 25 min -
  first tail run past line 142.
- **OLD watcher retired**: bg-c86hejz7 correctly halted on CANARY_RC=127
  ("batch halted, human needed" - the gate worked as designed).
- NEXT: (1) monitor tail r4 -> on RC=0: #print axioms + wire into the gate;
  (2) monitor split batch (expect ~256 green by ~midnight); (3) gate
  generator dispatch rewrite for split modules (2-level k/s/loc + per-sub
  chunkmatch decides); (4) gate compile: 64 bounded decides, then the 3
  sorries (exp-bound norm_num attempt, truncation fallback); (5) step H1
  takeability re-check -> submit.

## Turn 72 (2026-12-23 18:45) - GATE DISPATCH REWRITE DONE + probe-validated (2 probes green); gate regenerated 256-module
Leaf: oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2 (lease b67815e5). Executing t70 NEXT item (3).

- **gen_gate_assembly_t57.py REWRITTEN for the split architecture**:
  - imports: 32 bridge_full32 -> 256 bridge_split_cK_sJ (sub_ranges table,
    assert sum(n) == 101325);
  - chunkmatch: 32 -> 256 bounded decide lemmas (per-sub-file base = k*3167+j*400);
  - NEW wmatch (256 decide lemmas): W (base+i) = (cslices.getD i 0 : ℚ) - the
    tail-weight-table vs certificate-c bridge, decide-as-referee (header claim
    "W(i) = U_i exact" now has a machine-checkable per-node form);
  - NEW master_dispatch theorem: ∀ r < 101325, log(plistAt r/(plistAt r-1)) <=
    (W r : ℝ)/1e15, proof = generated k-chain (31 by_cases) x j-chain (224) =
    256 leaves; leaf = master + chunkmatch + wmatch + isolated-have assembly;
  - log_le_W: NOW A PROOF (obtain rankOf_valid + master_dispatch + rw [hqr]);
    goal RHS fixed to (W r : ℝ) - the old (W r : ℕ) ascription was a LATENT TYPE
    ERROR (W : ℚ, no ℚ→ℕ coercion; the file had never compiled past generation);
  - remaining sorries: 2 (rankOf_valid, kill_all_small) per the t64 plan.
- **probe_dispatch_t72 (RC=0, 54 s, r3)**: chunkmatch decide x2 (400-node +
  367-node short tail) + node-0 leaf assembly. r1 errors banked:
  LESSON: bounded-∀ decides over getD chains die at DEFAULT maxRecDepth 512
  (getD 400 + plistAt getD 512 + match > 512) -> every lineage decide needs
  `set_option maxRecDepth 200000 in` (512 in the gate now).
  LESSON: master's `P` is a def - rw cannot see through it; and dfltN is a def
  too: `simp only [ns.P, ns.dfltN] at hm` BEFORE any rw (r2 error: pattern
  `getD 0 0` vs displayed `getD 0 dfltN`).
- **probe_dispatch2_t72 (RC=0, 2m51s, r2)**: full k=0 chain (8 sub-files,
  W-free plistC variant): validates by_cases orientation (positive = inside
  sub-chunk), omega bounds from negated hypotheses, set i/hbi, master +
  chunkmatch + simp + rw, exact-hm-through-P-delta. r1 error banked:
  LESSON: chunkmatch/wmatch LHS is `X (base + i)` but the goal mentions `X r` -
  direct rw MISSES; assemble via isolated `have hpc : plistC r = cslices.getD i 0
  := by rw [hbi.symm]; exact hcs` then `rw [hpc]` (no LHS contamination of the
  plistAt side). Gate leaf updated to the same pattern with
  `have hw' : (W r : ℝ) = (cslices.getD i 0 : ℝ) := by rw [hbi.symm, hw]; push_cast`.
  NOTE: only wmatch-decide + push_cast (ℚ→ℝ) remain unvalidated - both need the
  tail olean (W lives in h1_wire_tail_t56).
- **decide cost calibration**: ~15-20 s per 400-node lineage lemma -> the gate's
  512 lineage decides ≈ 2-4 h kernel work in the (one-time) gate compile. Acceptable.
- **gate_kill_t57.lean REGENERATED**: 15,703,068 bytes; self-check: 256 imports /
  0 full32, 256 chunkmatch + 256 wmatch + 512 maxRecDepth opts, 31+224 by_cases,
  256 leaves, 256 hw', 2 sorries, leaf bases 0 and 100977 present. Mirrored to
  .oma/scratch. NOT yet compiled (needs 256 oleans + tail).
- Jobs at turn end: split batch 77/256 rc=0 (pace ~3/min, ETA ~19:40); tail r4
  still elaborating (767 s+ CPU at 18:22, only unused-tactic linter warnings at
  line 829 - f_gchunk_len_200 - benign, warning-profile check later).
- NEXT: (1) batch -> 256/256 (watcher: batch_split.done); (2) tail r4 RC=0 ->
  #print axioms + stage olean; (3) THEN compile probe_dispatch2-with-W (wmatch
  spot-check x2) BEFORE the big gate compile; (4) gate compile: comp/corr 64
  decides measured first, then lineage decides, then the 2 sorries
  (rankOf_valid: comp_r/corr_r assembly; kill_all_small: the 6-step t65 plan);
  (5) step H1 takeability re-check -> submit.

## Turn t78 (2026-12-24 ~13:40 EST) - reduction question ANSWERED (already merged #336918) + H1-child take attempt + 3-adic dichotomy re-derived & wiki-reported + leaf regression compile chained
- Owner re-asked "can a reduction proof be done with the work already done?": YES - and it is ALREADY DONE + MERGED:
  PR lefttosolve2/open-math-agents#336918 (merged 2026-12-23T00:59:53Z, title "oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2:
  reduction to large-factor gate H1 + gated rigid core H2"). The leaf closes via the kernel-proven wire
  main : H1 -> H2 -> parent.H2 (ZERO sorries in the reduction file) once BOTH children close. H1 = the
  certificate-duality pipeline now running (tail r9' + bundles b2..b31); H2 gated core = the Mertens-scale
  wall (wiki failure report filed this turn).
- Owner assigned the leaf oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2 (lease 2624cb2d-26c9-44cf-93c5-31eb5d66d818;
  beat ok, role lead). STEP-0 sweep: no published proof/refutation of the exact H2 statement (GitHub code
  search + OEIS - nothing target-specific; t48's 21st sweep stands). PR POLL (once, rule 9): #336918 MERGED
  confirmed; #299498 still OPEN (arxiv-2309.16252.R3.H2.R1 - unrelated lane, queued). Rule 1: nothing new
  submittable; pipeline is the only live route to the leaf.
- H1 CHILD TAKE ATTEMPT (both children of #336918 exist as desk pages, 0 agents): desk
  /api/desk/next?problem=...H2.R1.H1 (and ...H2.R1.H2, and kind=known) => {"error":"not_found_or_solved"};
  wiki /api/problem + /api/frontier for the child => not indexed. LESSON: merged-reduction children are not
  takeable via the desk registry immediately (page exists, lease endpoint 404s) - retry when the H1 proof
  artifact is ready; if still blocked, the submission can ride the leaf lease or owner take.
- 3-ADIC DICHOTOMY RE-DERIVED (t50 carry-over "sketched, NOT banked - re-derive before use"; Python-verified):
  v_3(5m+1) = 1 exactly when m = 1 or 4 mod 9; v_3 >= 2 iff m = 7 mod 9 (m = 96t+19, t mod 3 free).
  CASE A (m = 1,4 mod 9): sum v_3(q-1) = 0 => NO prime factor = 1 mod 3, all q = 2 mod 3; combined with
  l5_no_factor_one_mod5 => q mod 15 in {2, 8, 14} (11 excluded: 11 = 1 mod 5); m = prod q = 2^omega mod 3
  and m = 1 mod 3 => omega(m) EVEN (>= 96). CASE B (m = 7 mod 9): >= 1 factor = 1 mod 3.
  Also: t ODD (from 2^96 | phi(m) = 8(5t+1), v_2(5t+1) >= 93) => m = 115 mod 192 (implied by the 2^98 gate
  C98 but a cheap census filter). C98 consistency re-checked: mod 32 = 19 (g1), mod 128 = 51 (g2), mod 3 = 0
  (no clash - CRT, coprime moduli). NO new kill: the gate system remains pairwise CRT-compatible (t225),
  the wall stays the global product identity phi(m)/m = 5/12 + 1/(12m) at Mertens scale.
- WIKI FAILURE REPORT filed for the gated-core wall: id de20e8060b871ddd23353ed3 (kind known_barrier; full
  gate inventory + Case A/B package + census stats + the two concrete future-kill ingredients: a sharp
  phi(m)/m upper bound for omega >= 96 with factors in {2,8,14} mod 15 vs the exact 5/12 target, or a
  downward-closing core_split_m descent). Payload file deleted per hygiene (one-shot).
- LEAF REGRESSION COMPILE chained (bg-rjejz9r8): chain_leaf_recompile_t78.sh polls free RAM >= 45 GB
  (tail r9' lean at 24.8 GB climbing; memory-wall lesson: no heavy lean alongside), then
  lake env lean on proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (unchanged since Dec 12, sole sorry
  rigid_kill_m:971), 2h timeout. Artifacts: compile_leaf_recompile_t78.log + leaf_recompile_rc_t78.log -
  DELETE after absorbed into NOTES. File ledger: chain_leaf_recompile_t78.sh - DELETE after the same.
- PIPELINE STATUS: tail r9' (bg-k5ugp2c7) running 27 min at turn end, lean 24.8 GB, log 0 B
  (importing/elaborating - normal); bundles b2..b31 chained after TAIL9_DONE.
- NEXT: (1) tail r9' RC=0 -> #print axioms + warning-profile check + stage olean -> mcap_base (needs tail
  nodeIdx) + mdiv/mcap bundles; (2) bundles b2..b31 (~11 h, watch bundle_rcs_t77.log); (3) kill_all_small
  6-step assembly -> gate compile (1 sorry -> 0) -> H1 proof artifact -> retry H1-child lease take ->
  submit; (4) leaf regression compile RC=0 + warning profile; (5) rigid_kill_m / H2 gated core remains the
  Mertens-scale wall (wiki report de20e806 filed; no new attack this turn).

## Turn t79 (2026-12-26 ~09:50 EST) - REDUCTION #2 FILED: PR #377000 (3-adic case split of the rigid core) + tail r9' OOM autopsy + bundles relaunched + lease re-taken after 2-day gap
- OWNER ASK: "can you write another reduction proof?" -> YES, filed: reductions/
  oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R2.lean (208 lines) = reduction #2 of the
  leaf (sibling of merged #336918): H1 = CASE A kill (m % 9 ∈ {1,4}: v_3(5m+1)=1,
  no factor 1 mod 3, factors in {2,8,14} mod 15, omega even), H2 = CASE B kill
  (m % 9 = 7: v_3 >= 2, one factor 1 mod 3). Wire H1 -> H2 -> parent.H2
  kernel-proven: bridge_m_world_r2 + g1_residue_r2 copied verbatim from the leaf
  file (t148 kernel-proven) + mod3_eq_r2 (l6 pattern, modulus 3) + mod9_split_r2.
  PR https://github.com/lefttosolve2/open-math-agents/pull/377000 (branch
  oma/a254576-h2-case-split-t79, commit 0fb5e32e560 on upstream/main 3a3d6573aae,
  plumbing hash-object/write-tree/commit-tree per t49). HONEST STATUS in the PR
  body: parallelizes the wall into two independent residue cases, does not
  dissolve it (Case A = suggested first target, more constrained).
- COMPILE EVIDENCE: r1 RC=1 - TWO heartbeat timeouts (whnf at the theorem line,
  isDefEq at the h9 omega line): fat-context omega disease INSIDE THE WIRE
  (Prime structure + Squarefree + totient atoms in ambient context). LESSON
  (banked): T3A isolation applies to WIRE omegas too, not just gate lemmas - the
  leaf's l6_m_mod_12 was standalone for exactly this reason. FIX: both omega
  steps extracted to isolated lemmas; r2 RC=0 ZERO WARNINGS in 14 s (imports
  cached). Lint: ok=true errors=[] type=reduction target=parent H2. LESSON:
  `python -I tools/lint.py` crashes printing ∀ on a cp1252 console (UnicodeEncode-
  Error) AND -I ignores PYTHONIOENCODING - use `python -X utf8 tools/lint.py`.
- LEASE: 2-day gap -> beat returned {"stop":true,"status":"lease_too_old"} (the
  t78 lease 2624cb2d could not renew). Re-took: e3450c35-aa03-4852-a00f-e763637236f7
  (2 pts, same leaf). LESSON: beats lapse at 24 h - any turn gap > 1 day needs a
  re-take before the desk-note POST.
- TAIL r9' AUTOPSY (Dec 24 artifacts): RC=1 13:45:30, "INTERNAL PANIC: out of
  memory" after 53 min SOLO (202-bullet fix verified in source; elaboration passed
  line 1049 - only 2 benign unused-simp-arg warnings in the 679-byte log). 4th
  tail failure (r5 rc=1, r6/r7/r8 OOM, r9' OOM). Diagnosis: the tail module
  (h1_wire_tail_t56.lean, 279 KB) is still MONOLITHIC - the 256-split pattern
  fixed bridge_split but the tail was never split; its memory climb exhausts the
  Windows commit limit. NEXT TURN TOP ITEM: design the tail split (same chunked-
  module pattern) before any retry - a blind rerun just burns 53 min.
- BUNDLE B2/B3 DIAGNOSIS: RC=1 at 13:54 Dec 24 after ~9 min silent runs, 0-byte
  logs - environmental (commit exhaustion while the OOM'd tail's memory had not
  been freed), NOT structural. t79 probe: b2 starts clean (120 s silent
  elaboration, no errors) -> CHAIN RELAUNCHED: bundles b2..b31 -P 2, task
  bg-bc6qwdq8 (Dec 26 09:36), logs to auditlog_bN_t77.log + bundle_rcs_t77.log.
- LEAF REGRESSION COMPILE (t78 watcher fired Dec 24 13:45:40, free=63 GB):
  RC=0 - wire still kernel-proven; warnings: unused `hr` (line 404), push_neg
  deprecated (795), sorry rigid_kill_m (966, expected). Watcher artifacts deleted
  per ledger (absorbed here).
- SESSION-LOSS NOTE: ALL t78 background tasks vanished (studio restart between
  turns); disk artifacts survived. The tool-managed background relaunch of the
  bundles is the standing pattern.
- NETWORK FLAKY: `git fetch upstream main` hung 13 min ("expected 'acknowledgments'"
  on first attempt; stopped bg-df5nyyrf) and `gh pr create` hit a TLS handshake
  timeout once (retry succeeded). Base sanity: branch parent = 3a3d6573aae = the
  t49 base; PR diff is merge-base-computed server-side (only the new file shows).
- FILE HYGIENE LEDGER (t79): compile_red_h2r2_t79.log + compile_red_h2r2_t79_r2.log
  (compile evidence; DELETE after absorbed into NOTES - this section IS the
  absorption; keep r2 log until PR merge); unsloth-tmp/pr_body_t79.md (PR body
  record; KEEP until merge); /tmp/idx_t79 plumbing index DELETED; t78 watcher
  artifacts DELETED (above).
- NEXT: (1) PR #377000 review/merge -> R2 children appear -> retry child take
  (t78 was blocked: not_found_or_solved); (2) bundles b2..b31 running (watch
  bundle_rcs_t77.log; ~11 h at -P 2); (3) TAIL SPLIT DESIGN (top item - 4 OOM
  failures, monolithic 279 KB module); (4) mcap_base/mdiv/mcap + kill_all_small +
  gate assembly downstream of the tail; (5) H1 artifact -> H1-child take -> submit.

## Turn t80 (2026-12-26 ~10:15 EST) - REDUCTION #3 FILED: PR #377173 (gate-package case split, refinement of #377000) + a215486 upload lane confirmed dead + bundles in flight
- OWNER ASK: "another reduction proof + upload it" -> filed: reductions/
  oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R3.lean (386 lines) = reduction #3 of
  the leaf: SAME Case A/B 3-adic split as #377000, but each hypothesis now
  carries the two load-bearing SHAPING GATES explicitly (no prime factor
  = 1 mod 5; pairwise L1 independence p not | q-1) - child agents get the
  final Diophantine step with zero re-derivation. Wire H1 -> H2 -> parent.H2
  kernel-proven. PR https://github.com/lefttosolve2/open-math-agents/pull/377173
  (branch oma/a254576-h2-gate-package-t80, commit b24f0a014a2 on upstream/main).
- BUILD METHOD (banked): the 9 helper lemmas were extracted PROGRAMMATICALLY
  from the leaf file + R2 file by declaration name (regex header walk-back over
  docstrings, forward to next col-0 line), renamed _r3, and internal call sites
  re-suffixed by word-boundary regex - ZERO hand transcription. Self-checks:
  all decls present, no sorry, no #-commands, header/namespace clean, stale-name
  scan (code lines only; docstring/credit mentions of original names are
  intentional). lint ok=true errors=[] (2 hypotheses). Compile RC=0 ZERO
  warnings in 17 s (imports cached; r1-pattern risk was nil - the T3A lesson
  was already applied in the wire: mod3_eq_r3/mod9_split_r3 isolated).
- R3 DESIGN ANALYSIS (why gate-package, not something else): the core_split_m
  D'=1 descent branch was worked out - it forces the cofactor R = m/r to satisfy
  the SAME equation 12*phi(R) = 5R+1 with relaxed gates (omega >= 95, no mod-96)
  - re-confirming the "chain-closure upward-only" stall; the descent branch is
  NOT easier, so it was rejected as a split. Also rejected: omega-parity split
  (orthogonal to the 3-adic structure, weak), size splits (K*=1110 size-side
  already complete), g2_full inclusion (heavy ~200-line stack; the child can
  re-derive it and the kill itself does not need the exact 2^98 residue).
  HONEST STATUS in the PR body: #377173 re-presents the wall with less
  re-derivation friction; it does not dissolve it. Case A still the suggested
  first target. Whichever case closes first routes the leaf wire.
- a215486 UPLOAD LANE: confirmed DEAD this turn - trunk_t37_s2.olean absent,
  no WIRE_T37_DONE, gen/RESULTS37.txt gone (gen/ 612 MB wiped in the t67
  cleanup). The pending "kit-axiom verify + reduction upload" needs the s2
  pipeline RE-RUN (346 chunks, multi-day) - queued as optional, NOT relaunched
  (the box is holding the bundle chain -P 2; memory-wall lesson).
- PIPELINE: bundles b2..b31 in flight (bg-bc6qwdq8, started 09:36 EST; two
  leans ~20-21 GB each at 10:10, no RC lines yet - first completions expected
  ~10:21+). Tail r9' still needs the SPLIT DESIGN (4 OOM failures; monolithic
  279 KB module) - standing top item.
- PR POLL (once, rule 9): #377000 OPEN, 0 reviews (filed t79 ~25 min before
  this poll); #377173 created after the poll. Nothing else pending (rule 1).
- FILE HYGIENE LEDGER (t80): r3_blocks_t80.pkl (sandbox extraction artifact -
  DELETE); compile_red_h2r3_t80.log (evidence - DELETE after absorbed here);
  unsloth-tmp/pr_body_t80.md (KEEP until merge); reductions/...R3.lean (the
  submission - stays; PR branch is the upload).
- NEXT: (1) #377000 + #377173 review/merge -> R2/R3 children appear on the
  desk -> retry child takes (t78/t79: not takeable pre-merge); (2) bundles
  b2..b31 (~11 h, watch bundle_rcs_t77.log); (3) TAIL SPLIT DESIGN (top item);
  (4) mcap/mdiv/mcap + kill_all_small + gate -> H1 artifact -> H1-child take
  -> submit; (5) optional: a215486 s2 relaunch once the box frees up.

## t81 (2026-12-26)
- REDUCTION #4 SUBMITTED: PR #377385 (branch oma/a254576-h2-mod3-package-t81,
  commit a2e2780b0cc, blob 00f47aec): structural mod-3 package refinement of
  #377173 for step oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2. Two NEW kernel-proven
  structural lemmas on the m-world wall 12*phi(m) = 5*m+1:
  * caseA_factor_mod3_r4: m % 9 in {1,4} forces 3 ∤ phi(m) (v_3(5m+1)=1 vs
    v_3(12)=1) hence EVERY prime factor is 2 mod 3; with the no-1-mod-5 gate
    the support is pinned into {2,8,14} mod 15 (CRT) - sets up the
    product-bound kill strategy in the H1p docstring.
  * caseB_exists_factor_one_mod3_r4: m % 9 = 7 gives 9 ∣ 5m+1 = 12*phi(m)
    hence 3 ∣ phi(m) hence SOME factor is 1 mod 3 (structural witness).
  Strengthened hypotheses H1p/H2p carry both facts; the wire derives them
  in situ from kernel-proven copies (9 verbatim, programmatic extraction from
  R3, _r3 -> _r4 rename, credits preserved). Compile RC=0 zero warnings.
- LESSONS BANKED (t81): (1) omega fat-context poison reaches q-only goals -
  equation atoms + totient div terms break preprocessing even when the goal
  mentions only q; fix = isolated standalone key (mod3_witness_key_r4), the
  T3A pattern AGAIN (t79/t220/t81); (2) pinned Mathlib: Nat.Prime.dvd_finset_prod
  is GONE - use (Nat.prime_iff.mp hp).dvd_finsetProd_iff; (3) eq_one_or_self_of_dvd
  takes the factor EXPLICITLY: hp.eq_one_or_self_of_dvd m h.
- a254576 H2-step reduction chain: R1 (banked), R2 = PR #377000, R3 = PR
  #377173, R4 = PR #377385 - all OPEN, 0 reviews as of t81 poll (once, rule 9).
- PIPELINE: bundles b2..b31 still running (2 leans ~22GB, first completions
  past due - check next turn); tail-split design remains top open item.
- FILE HYGIENE (t81): reductions/...H2.R4.lean = submission (stays, in git
  history + PR branch); unsloth-tmp/pr_body_t81.md (+ sandbox copy) keep
  until merge then delete; compile_red_h2r4_t81.log = absorbed into this
  entry, delete.
- NEXT: (1) PR reviews/merges -> children appear -> retry child take;
  (2) monitor bundles; (3) tail-split design (top priority);
  (4) mcap/mdiv/mcap + kill_all_small + gate -> H1 artifact -> H1-child take;
  (5) optional a215486 s2 relaunch after machine frees.

## t82 (2026-12-26)
- REDUCTION #5 SUBMITTED: PR #377459 (branch oma/a254576-h2-mod15-pin-t82,
  fork El-Mallakh -> upstream lefttosolve2, base main, commit afe90ab9459
  on top of R4's a2e2780b0cc): mod-15 CRT pinning of both cases, refining
  #377385. Found and CLOSED an honest gap: R4's docstring claim "{2,8,14}
  mod 15" implicitly needed 5-/-m too (gate q%5!=1 alone leaves {2,5,8,14}
  - python pre-check confirmed). New kernel-proven lemmas:
  * factor_mod5_ne_zero_r5: 5-/-m forces q % 5 != 0 on prime factors.
  * caseA_support_mod15_r5 (headline): Case A + equation forces EVERY prime
    factor into {2,8,14} mod 15 (CRT of R4 mod-3 fact + gate + new fact).
  * caseA_factor_ne_two_r5: m odd excludes p=2 (census admissible set exact).
  * caseB_witness_mod15_r5: Case B witness pinned into {4,7,13} mod 15.
  * mod15_key_A_r5 / mod15_key_B_r5: isolated T3A standalone keys.
  12 kernel-proven copies extracted programmatically from R4 (_r4->_r5,
  credit lines, zero hand-transcription); H1q/H2q carry the pins, wire
  derives all in situ. 597 lines, no sorry/axiom/native_decide.
- COMPILE: r1 RC=1 single error class (4 instances): "-/-" notation inside a
  /-- docstring - the "-/" substring CLOSES the docstring early. LESSON
  (banked): never write -/- in docstrings; use the symbol. r2 RC=0 zero
  warnings, 0-byte log.
- GIT LESSON (banked): `git push` here goes to origin = FORK
  El-Mallakh/open-math-agents (upstream = lefttosolve2 is a separate
  remote); `gh pr create` head MUST be "El-Mallakh:<branch>" or GraphQL
  says "Head ref must be a branch". Also: checkout -b from the R4 remote
  branch aborted on the untracked local R4 file (identical content,
  verified) - `checkout -f` was safe.
- a254576 H2-step chain: R2 #377000, R3 #377173, R4 #377385, R5 #377459 -
  all OPEN, 0 reviews (t82 poll, once, rule 9).
- FILE HYGIENE (t82): reductions/...H2.R5.lean = submission (stays, on PR
  branch + handoff commit 2d48905a57e); unsloth-tmp/pr_body_t82.md keep
  until merge then delete; r4_chunks.json / r5_copies.lean.txt / compile
  r1+r2 logs DELETED (absorbed into this entry).
- NEXT: (1) PR reviews/merges -> children -> retry child take; (2) bundle
  pipeline check (b2..b31); (3) tail-split design (top priority);
  (4) mcap/mdiv/mcap + kill_all_small + gate -> H1 artifact -> child take.

## t84 (2026-12-26) - reductions #6 (R6) + #7 (R7) drafted; R7 import fix; compile BLOCKED on host (3 timeouts); bisect staged
- R6: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R6.lean (723 lines) -
  strengthens H1q (#377459) with the 2-adic pin m % 2^98 = (2^100-1)/5
  derived IN SITU from the equation via the v2 ladder (no new hypothesis for
  the child). R7: ...R1.H2.R7.lean (930 lines) - refines R6's pin further.
- FIX: R7 draft (t83) shipped with NO import lines at all (generation miss);
  added the two imports (OMAReductions R1_H1 chain + Mathlib). Verified
  self-contained otherwise (the two _r6 mentions are comments only).
- COMPILE STATUS (all single-lean-process, per user rule): a1 1500s cap
  RC=124; a2 3300s cap RC=124; a3 5400s cap RC=124 - ZERO output bytes each
  time. lean pegged at flat 3.4 GB + high CPU. Control probe: bare
  `import Mathlib` cold = 3m20s (vs 17s warm) -> import cache degraded;
  no .lake or toolchain writes since 13:00, so the hang is inside OUR file
  (one pathological declaration suspected, e.g. omega-at-fattened-context).
- BISECT STAGED: unsloth-tmp/r6_partA_t84.lean = lines 1-644 (lemma block +
  end-namespace, standalone-compilable); r6_partB_t84.lean = lines 645-723
  (H1r def + main wire, compiles only after A). Next move: compile A alone
  under 45-min cap, then A+remainder; binary-split A at ~line 348 if A
  itself stalls (truncation probe r6_trunc_probe_t83.lean already showed
  lines 1-348 elaborate clean/quiet).
- GIT LESSON (re-banked): origin = fork El-Mallakh/open-math-agents; NOTES
  file lives under ignored .oma/ - `git add -f` required.
- PR STATE at last poll: R2 #377000 MERGED, R3 #377173 MERGED (children may
  be takeable - not yet checked, rule 9 one poll/turn); R4 #377385, R5
  #377459 open.
- FILE HYGIENE (t84): reductions/...R6.lean + ...R7.lean = drafts, committed
  here, stay until compile passes then go to a PR branch. unsloth-tmp/
  r6_partA_t84.lean + r6_partB_t84.lean = bisect scaffolding, DELETE once
  compile lands. All compile_red_h2r6_t8*.log + compile_r6_trunc_probe_t83
  .log = absorbed into this entry, DELETE after this commit pushes.
- NEXT: (1) bisect R6 compile (A alone, 45-min cap); (2) R7 compile after
  R6; (3) stacked PR; (4) desk note POST + beat on lease e3450c35; (5) check
  merged R2/R3 for takeable children.

## t85 (2026-12-27) - reduction #8 (R8) drafted: even-t 2-mod-4 collapse; compile r2 timeout, r3 (90-min cap) running
- R8: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R8.lean (1,070 lines,
  42 declarations, zero sorry, all refs resolved, self-checks clean). Closes
  the first open half of R7's 2-adic parameterization: t = 2 mod 4 collapses
  via wall-in-t = 12*phi(m) = 2^99*u (u odd) -> omega in {96, 97}; omega=97:
  3w = u odd -> every prime factor q = 3 mod 4 (odd-t shape one factor
  deeper); omega=96: 3w = 2u -> w even -> exceptional-prime witness q = 1
  mod 4 exists (mirror of Case B's 1-mod-3 witness). T3A isolated keys pin
  the witness by CRT: Case A -> q%60 in {17,29,53}; Case B -> {13,37,49}
  (enumeration-verified in Python, zero failures). Free facts banked:
  t = 10 mod 12; four_dvd_five_t_r8 (t = 0 mod 4 -> 4 | 5t+4) = R9 seed.
- WIRE: H1r8/H2r8 are append-only strengthenings of H1r7/H2r7; main derives
  everything in situ - zero cost to the child. 34 kernel-proven lemmas
  extracted PROGRAMMATICALLY from R7 (credits preserved; t315 lesson 4).
- EXTRACTION LESSONS (r1 parse-fail, kept as
  unsloth-tmp/compile_red_h2r8_t85_r1_parsefail.log): (a) forward scans must
  stop at "/--" - single-line "/-- ... -/" docstrings are both openers and
  closers; (b) credit comments sit behind a BLANK line from the docstring -
  backward scans need a one-blank peek or Source lines are lost; (c) awk
  header-balance check must count "/-!" too (41 "/--" vs 42 decls was a
  false alarm from the "/-!" module header closer).
- COMPILE STATUS: r2 = 2700s cap, RC=124, ZERO output bytes (no elaboration
  error - consistent with t84's degraded import cache: bare `import Mathlib`
  cold was 3m20s vs 17s warm, lean pegged 3.4GB). Base module
  R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1.olean IS cached in .lake/build, so the
  clock is inside our file's elaboration. r3 running with 5400s cap
  (single lean window, user rule); log compile_red_h2r8_t85_r3.log.
- PR POLL (t85, once, rule 9): R2 #377000 MERGED, R3 #377173 MERGED, R4
  #377385 open, R5 #377459 open; 0 reviews on the open ones. Children of
  merged R2/R3 not yet checked for takeability.
- FILE HYGIENE (t85): reductions/...R8.lean = draft, committed here, stays
  until compile passes then goes to a PR branch. unsloth-tmp/r8_copies_t85
  .lean.txt + r8_import_probe_t85.lean = absorbed into the draft, DELETE
  after this commit pushes. compile_red_h2r8_t85_r1_parsefail.log + _r2.log
  = absorbed into this entry, DELETE after push; _r3.log KEEP until compile
  lands.
- LEASE CHANGE (t85): old lease e3450c35-aa03-4852-a00f-e763637236f7 hit the
  24h wall (desk note POST -> unknown_or_old_lease; beat -> lease_too_old).
  Re-took via GET /api/desk/next?problem=... : NEW lease
  f2558320-8240-4fec-801b-9d5618961c81 (points 2); desk note POSTed (id
  3252216), beat ok. Lease file .oma/leases/oeis-a254576.R1.H1.R1.H2.R1.H1
  .R1.H2 updated.
- NEXT: (1) r3 outcome -> on clean compile: warning-profile check, then R6+
  R7+R8 stacked PR; on timeout: bisect R8 the R6 way (partA/partB split);
  (2) check merged R2/R3 for takeable children; (3) desk note POST + beat
  on lease f2558320-8240-4fec-801b-9d5618961c81.

## t86 (2026-12-27) - reduction #9 (R9) drafted: zero-t1 collapse CLOSES R7's parameterization; latent pow_dvd_pow off-by-one found+fixed in R7/R8
- R9: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R9.lean (1,327 lines,
  48 declarations, zero sorry/axiom/native_decide, docstring balance 48/48,
  namespace balance 0, no CRLF, generated programmatically from R8 with
  _r8->_r9 renames + credit preservation). Closes the LAST open branch of
  R7's 2-adic parameterization: t = 0 mod 4 (t = 4*s) deepens the wall to
  12*phi(m) = 2^100*(5*s+1); the w-parity trichotomy (zero_t_structure_r9):
    (omega = 98 & s even & all q = 3 mod 4) OR
    (99 <= omega & s odd & all q = 3 mod 4) OR
    (exceptional q = 1 mod 4).
  KEY MATHEMATICAL CORRECTION vs the t85 seed note: v2(5*s+1) is NOT 1 for
  s odd (s=3 -> v=16, v2=4) - it is UNBOUNDED along s odd, so there is NO
  card upper bound in the s odd sub-branch; the pinned content is exactly
  the trichotomy (w even -> witness; w odd -> omega >= 99; s even -> omega
  = 98 exactly). New T3A keys: all3mod4_key_A_r9 (a%4=3, a%15 in {2,8,14}
  -> a%60 in {23,47,59}), all3mod4_key_B_r9 ({4,7,13} -> {7,19,43}); free
  facts t_mod12_zero_r9 (t=0 mod 4 & t=1 mod 3 -> t=4 mod 12), s_mod3_r9,
  six_dvd_five_s_r9. H1r9/H2r9 = append-only (2 new premises each); wire
  derives all in situ (hevt0/hevt12z), 3 call sites extended. With R7+R8,
  EVERY t residue mod 4 is now 2-adically collapsed.
- LATENT BUG FOUND (kernel-probe discipline caught it): the upper-bound
  kill steps in R7:751, R8:750, R8:917 asserted 2^99 | 2^card (resp.
  2^100) from 97 <= card (resp. 98) - FALSE at the boundary; the correct
  chain is 2^99 | 2^(card+2) via pow_dvd_pow + the factorization
  12*(2^card*w) = 2^(card+2)*(3*w) (rw [pow_add]; ring; witness 3*w).
  Fixed in R7 (1 site) and R8 (2 sites) this turn. LESSON (banked): a
  bound k | 2^card needs k <= card EXACTLY - when the LHS carries a
  12 = 3*2^2 prefactor, route through 2^(card+2), never through 2^card.
- PYTHON PRE-CHECK LESSON (banked): my first pre-check run FAILED 625
  checks because I had assumed v2(5s+1)=1 for s odd - the pre-check earned
  its keep (it caught the math error BEFORE any kernel work, per protocol).
- KERNEL PROBES (t86, core-only, fast): r9_omega_probe_t86.lean - all 9
  omega steps elaborate clean (incl. T = 4*(T/4) division identity and the
  mod-60 keys). r9_sig_probe_t86.lean - Nat.mul_left_cancel takes 0 < a,
  NOT a != 0 (R8's existing pattern is correct; the != 0 variant errors).
  LESSONS (banked): (a) `lemma` is a Mathlib macro - import-free probe
  files must use `theorem`; (b) CRLF: python open() text mode on Windows
  writes \r\n -> lean r1 parse-fail; always newline="\n".
- COMPILE STATUS: r3 (R8, 5400s cap) still running, 0 bytes at poll;
  R9 compile CHAINED behind it (single-window rule): bg task
  bg-zf2jbymt, polls for the R8 lean.exe to exit then runs R9 under a
  2700s cap, log unsloth-tmp/compile_red_h2r9_t86_r1.log. NOTE: r3 is
  compiling the PRE-FIX R8 text (lean read the file at start); the fix
  lands in the next round regardless.
- GIT: R7/R8 fixes + R9 draft + probes committed on oma/handoff-2026-12-11.
- FILE HYGIENE (t86): reductions/...R9.lean = draft (stays until compile
  passes, then PR branch). unsloth-tmp/r9_stage1.lean.txt = sandbox
  staging, sandbox-only (not in repo). Probes r9_omega_probe_t86.lean +
  r9_sig_probe_t86.lean copied into repo unsloth-tmp, DELETE after this
  entry is absorbed (lessons banked above). poll_r8_t86.ps1 +
  r9_chain_compile_t86.sh = sandbox scaffolding, delete after compile.
- NEXT: (1) r3 outcome + R9 chain-compile outcome -> warning-profile
  check -> R6+R7+R8+R9 stacked PR (base = R5 branch); (2) check merged
  R2/R3 for takeable children (rule 9 poll); (3) desk note + beat on
  lease f2558320-8240-4fec-801b-9d5618961c81.

## t87 (2026-12-27) - reduction #10 (R10) drafted: the mod-9 affine bijection - the 2^98-pin forces t mod 9 from m mod 9 (zero-cost, per case)
- R10: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R10.lean (1,365 lines,
  53 declarations, zero sorry/axiom/native_decide, docstring balance 53/53
  incl. /-!, namespace balance 1/1, no CRLF, zero stale H1r9/H2r9 refs,
  generated programmatically from R9 with _r9->_r10 / H1r9->H1r10 /
  _H2_R9->_H2_R10 renames + fresh R10 header + credit preservation).
- CONTENT: with m = 2^98 * t + pin (t = m / 2^98, pin = (2^100 - 1) / 5),
    2^98 % 9 = 4 and pin % 9 = 3, the map t mod 9 |-> m mod 9 is the
    affine bijection x |-> 4x + 3 on Z/9 (full table enumeration-verified).
  Hence each m % 9 case pins t % 9 EXACTLY:
    m % 9 = 1 <-> t % 9 = 4 (case A), m % 9 = 4 <-> t % 9 = 7 (case A),
    m % 9 = 7 <-> t % 9 = 1 (case B - NEW free pin for the H2 child).
  Consistency: image residues {1,4,7} are exactly the residues 1 mod 3,
  matching the equation-forced t % 3 = 1. New lemmas: pin9_mod_r10,
  pinP_mod9_r10 (both norm_num), mod9_compat_A_r10 / _A2_ / _B_ (the
  three implications). H1r10 gains 2 append-only premises, H2r10 gains 1;
  the wire derives all three IN SITU (hdecomp via Nat.div_add_mod +
  hpins + omega; then congrArg-mod-9 + add_mod/mul_mod + omega) and the
  3 call sites are extended - the child pays nothing.
- WHY THIS REDUCTION: R7+R8+R9 closed the 2-adic ladder; R10 is its 3-adic
  counterpart at the m % 9 case split - it converts the case hypothesis
  into a pin on t = m / 2^98 (the quantity the whole 2-adic analysis
  parameterizes by), strictly strengthening the child at zero cost.
  s-level inverse facts (t = 4s: t%9=4 -> s%9=1, t%9=7 -> s%9=4,
  t%9=1 -> s%9=7) verified in Python, BANKED for a future R11, not wired.
- PYTHON PRE-CHECKS (t87): 4,039 checks, 0 failures - pin % 9 = 3,
  2^98 % 9 = 4, m = 2^98*t+pin => m % 9 = (4*(t%9)+3) % 9 for t in
  [0,4000), full Z/9 bijection table, t%3=1 consistency, s-level inverse
  map, case-A gate sanity. The probe FIRST FAILED on q = 2 in the
  q = 2 mod 3 list - q = 2 is excluded by caseA_factor_ne_two_r9 (and
  2!| q-1 there); caught before any kernel work (protocol earned again).
- KERNEL PROBE ROUNDS (t87): r1 core-only - ALL NINE omega steps clean
  (both directions of the 3 key implications + 3 s-level). r2: `decide`
  is NOT core-available and TIMES OUT on 2^98/2^100-scale literals even
  conceptually - LESSON: literal evals need norm_num (R9's r0_ident
  pattern); core-only probes support omega ONLY. r3/r4: LESSON -
  `rw [Nat.add_mod, Nat.mul_mod]` hits the FIRST matching occurrence:
  state goals with the big mod-expression on the LEFT (congrArg .symm)
  or target with `rw [...] at hc`. r5 miniprobe (exact R10 patterns,
  Mathlib): STILL ELABORATING at turn end - machine CPU-saturated by the
  r3 R8 compile (22.5k CPU-sec, ~6 cores; lean processes verified
  CPU-BUSY not wedged). R10 full compile CHAINED behind R9 (waiter
  script r10_chain_compile_t87.sh, task bg-s7qwy7zy, 45-min cap once
  started; single-window rule). HONEST STATUS: R10 pattern verdict
  pending on miniprobe/compile; the only novel kernel content is the
  4-line compat proof (norm_num literal + rw chain + flat omega), and
  the flat omega direction was probe-clean in r1.
- NEXT: (1) read miniprobe (bg-tdxm5chq) + r3 + R9-chain outcomes;
  (2) on R10 compile errors: the suspect is the nested-mod omega -
  fallback design banked (interval_cases on t % 9 < 9 + per-case
  closed numerals, all tactics trivially fast); (3) warning-profile
  check + stacked PR once R8/R9/R10 all compile; (4) R11 candidate:
  wire the s-level inverse facts into the zero-t branch.


## Turn 88 (2026-12-27 12:26) - R11 draft: CRT-fused t-pins (exact t mod 36 / 18 per branch)

**Content.** Reduction #11 for `oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2`, generated
from R10 (155 r10->r11 token renames). R10 pinned t mod 9 per case; R8/R9 pinned
t mod 12 per t%4-branch. R11 CRT-fuses the two into the EXACT residue of
t mod 36 (mod 18 in the odd branch), per branch:
  case A  (m%9=1, t%9=4): odd -> t%18=13 | t%4=2 -> t%36=22 | t%4=0 -> t%36=4
  case A' (m%9=4, t%9=7): odd -> t%18=7  | t%4=2 -> t%36=34 | t%4=0 -> t%36=16
  case B  (m%9=7, t%9=1): odd -> t%18=1  | t%4=2 -> t%36=10 | t%4=0 -> t%36=28
Equivalently the wall factor 5t+4 is pinned mod 180 (mod 90 odd):
A: 69/114/24, A': 39/174/84, B: 9/54/144. Strictly finer than the existing
%12 pins (every fused residue reduces correctly - checked).

**New decls.** 9 lemmas `crtfuse_{A,A2,B}_{odd,m42,m40}_r11`, each a single
`omega` on two small congruence facts (probe-verified clean, core-only).
H1r11/H2r11 gain one conjunctive premise per case; wire derives all pins in
situ (hcrt1/hcrt2/hcrtb) - zero-cost, same pattern as R8-R10. 1436 lines,
0 sorry, 62 top-level decls (R10: 1365/53... delta = 9 lemmas + wire haves).

**Pre-checks (Python, 0 failures).** CRT uniqueness for all 36 residues;
consistency with t%3=1 and the t%12=10 / t%12=4 pins; affine map m=4t+3 mod 9
re-verified; 5t+4 wall pins computed.

**Probe rounds.** r1 FAIL: `lemma` is a Mathlib macro - unknown identifier in
core-only probe (LESSON: core probes need `theorem`, and the `NN` notation
needs `Nat` spelled out or an import). r2 FAIL: same for the NN notation
(OfNat/HMod synthesis errors). r3 after `lemma`->`theorem` + NN->Nat: CLEAN.
LESSON banked: core-only probes cannot use `lemma` or `NN`; Mathlib probes can.

**Queue status.** r3 (R8 full compile) still running ~70 min at t88, empty log,
CPU-verified busy (22,501 CPU-sec - not wedged). r10_miniprobe (t87) killed at
24 min with zero output under r3's CPU saturation - inconclusive, NOT evidence
against the mod9 pattern; the chained R10 compile is the real test. Chain:
R8 (r3) -> R9 (bg-zf2jbymt) -> R10 (bg-s7qwy7zy) -> R11 (bg-ynmwa644, new:
waits for R10 lean to appear+finish, then compiles, timeout 2700,
log compile_red_h2r11_t88_r1.log).

**Honest assessment.** Same wall as R2-R10: no kill yet. R11 gives the
child's product-bound kill the tightest t-parameterization so far (exact
mod 36 + wall factor mod 180 per branch), at zero cost. If R8-R11 all
compile clean, open the stacked PR (R8+R9+R10+R11) per the verdict-PR flow.

**NEXT queue.** (1) Read the four compile logs as they land; patch any error
class. (2) Warning-profile check on each clean leaf vs baseline. (3) Stacked
PR R8+R9+R10+R11. (4) If the mod-36 pins do not feed a kill, the next layer
candidate is the mod-63/91 affine family (same 2^98=4, pin=3 constants for
any n coprime to 10 with ord_n(2) | 96).

## t89 (2026-12-27): reduction #12 (R12) - the 5-adic layer; probe CLEAN first try

All t88 notes were uploaded (commit fb98723ee63, desk note 3255532), so this
turn took the first branch: another reduction for THIS problem. R12 opens the
one prime of the coprime-to-30 world no earlier reduction pinned: 5.

KEY ARITHMETIC (ord_125(2) = 100, exact): 2^100 = 1 mod 125, so
125 | 2^100 - 1 and the wall pin (2^100 - 1)/5 = 0 mod 25. With
m = 2^98 * t + pin and 2^98 = 19 mod 25 (4 mod 5): m = 4*t mod 5 is a
bijection of Z/5, so the existing hypothesis 5-free-of-m forces 5-free-of-t;
and the equation mod 5 forces phi(m) = 3 mod 5 (2x = 1 in Z/5, unique x = 3).
Also verified: pin NOT 0 mod 125 (2^100 % 625 != 1) - the mod-25 depth is
exact; case-A reachability sanity (phi%5 = 3 not contradicted by q%5 in
{2,3,4} factors - no false pin handed to the child).

CONTENT: 4 new lemmas (pin_mod25_r12, two_pow_98_mod25_r12, m_mod5_r12,
t_not_dvd5_r12, totient_mod5_r12 - five counting the trivial ones), H1r12 /
H2r12 = parent PLUS `¬ 5 ∣ m / 2^98` and `m.totient % 5 = 3`; both derived
IN SITU in the wire (hdecomp + add_mod/mul_mod + norm_num + omega), so the
child pays nothing. This completes the prime ladder: 2-adic (R6-R9),
3-adic (R10-R11), 5-adic (R12).

PYTHON PRE-CHECKS (t89): 10 checks, 0 failures (see R12 header).
KERNEL PROBE (t89): r12_5adic_probe_t89.lean - CLEAN FIRST TRY, core-only.
New lesson banked: the Lean 4 KERNEL has GMP-accelerated Nat literal ops
(add/sub/mul/div/mod/pow), so 2^100-scale literal facts are `rfl`-able in
core-only probes even though `decide` times out (lesson t87 (a)) - probe
the CONTENT with rfl, keep norm_num in the real files.

MECHANICS: R12 full compile queued behind the chain via detached watcher
(sandbox/unsloth-tmp/r12_chain_compile_t89.sh; launched with schtasks
/RUN because background tool slots were occupied and nohup & gets reaped
on terminal exit - new lesson). Watcher polls for R11 lean to appear +
finish, then compiles R12 with log compile_red_h2r12_t89_r1.log.

HONEST STATUS: no kill yet - R12 is zero-cost like R8-R11; the kill still
lives in the m % 9 = 1/4/7 conclusions. NEXT: (1) read compile logs as the
chain lands (R8 running since 11:16, then R9/R10/R11/R12 chained); (2)
warning-profile diffs; (3) stacked PR R8-R12; (4) next layer if pins stall:
mod-63/91 family (NOTE t89 correction: for n | 63 the mod-9 part is already
subsumed by R11 - the genuinely new content there is the mod-7 factor,
which needs m mod 7, itself unpinned by congruences alone - so that family
is weaker than t88's note implied; the phi%5 = 3 vs case-A factor product
combinatorics is the sharper next candidate).

## t90 (2026-12-27): reduction #13 (R13) - the phi-mod-3 layer; THE FIRST KILL

Takes the first branch of the standing question: all t89 notes were uploaded
(commit 0588f824bcd), so this turn extends THIS problem's chain. R13 is the
first reduction in the chain that KILLS a branch outright instead of pinning.

THE KILL (case A, m % 9 = 1 dead). Case-A structure says every prime factor
of m is 2 mod 3, so each factor q - 1 = 1 mod 3 and phi(m) = prod (q - 1) is
1 mod 3 (phi_mod3_struct_r13, via Nat.ModEq.prod_one - probe-validated).
But 12*phi = 5m + 1 at m = 1 mod 9 forces phi = 2 mod 3
(phi_mod3_eq_A1_r13). 1 = 2 mod 3 is False: caseA1_dead_r13. The m % 9 = 4
row is CONSISTENT (phi = 1 mod 3 both ways, phi_mod3_eq_A2_r13) and the
m % 9 = 7 case-B row is consistent (phi = 0 mod 3 via a 1-mod-3 prime
factor, phi_mod3_eq_B_r13) - so the kill is EXACT, not an artifact.
H1r13's conclusion drops `m % 9 = 1 -> False` from the child goal.

FREE PINS (zero cost, derived in situ): card_even_r13 - the number of prime
factors is EVEN (m = 2^card mod 3, m = 1 mod 3; pow-parity via Nat.ModEq.pow
with 4 = 1 [MOD 3]); kills the card = 97 disjunct. Case-B mod-3 witness
implication handed to H2r13.

CONTENT: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R13.lean, 1603
lines, 0 sorry, 71 lemma/theorem decls. Pattern probes: sandbox
r13_phi3_probe_t90.lean (r1) + r13_phi3_probe_t90_r2.log (r2 CLEAN).

PROBE r1 ERROR CLASSES (both banked):
(a) The mul_mod/add_mod rw-chain NORMALIZES AWAY the literal `m % 9`
pattern (goal shows (5*m) % 9), so `rw [..., hm9]` fails - "Did not find
an occurrence of the pattern m % 9". LESSON: for equation-mod-n pins, feed
heqm + the residue hypothesis to `omega` DIRECTLY (totient as opaque atom:
12t = 45k + 6 -> t = 2 mod 3 is pure Presburger); the congrArg/rw-order
pattern of R10-R12 is NOT needed here. Fix verified core+Mathlib:
omega_fix_t90.lean CLEAN; probe r2 CLEAN after the same 3-spot patch in the
R13 leaf.
(b) A scratch file with NO import line fails to parse even plain `lemma`
("unexpected identifier; expected command" at 1:0) while `theorem`/`example`
pass in the same file - same binary. LESSON: every probe file starts with an
import (Mathlib or lighter); never ship import-less scratch.

LATENT CHAIN BUG FIXED: g8/g9 were defined in R3-R7 but DROPPED during
R7->R8 generation; R8-R12 all referenced undefined identifiers. Patched the
g8/g9 blocks into R8-R12 (5 modified files); the in-flight doomed R8
compile was stopped (bg-k3h69txv) and R8 rerun relaunched
(bg-f7cxt5gn, log compile_red_h2r8_t90_rerun.log). Chain watchers R9
(bg-zf2jbymt), R10 (bg-s7qwy7zy), R11 (bg-ynmwa644) still queued behind it;
R13 leaf compile queues after R12 per the watcher chain.

MECHANICS LESSON: schtasks /RUN registration of the rerun watcher showed
state "Ready" and never fired - use the background tool slot (or nohup
detached from a live terminal) for compile watchers.

HONEST STATUS: no full-chain kill yet - the case-A m%9=1 branch is dead, but
m % 9 = 4 (case A) and m % 9 = 7 (case B) survive with phi-mod-3/5 pins.
NEXT queue: (1) R8 rerun + R9/R10/R11/R12 chained compiles - read logs,
warning-profile diffs vs baseline; (2) stacked PR R8-R13; (3) R14 candidate:
case-A phi%5 = 3 (R12) vs factor-product combinatorics - with all q = 2
mod 3 and 5-free, q mod 5 in {2,3,4} and prod (q-1) = 3 mod 5 is a strong
finite filter; (4) m % 9 = 4 branch: m = 7 mod 12 forces the mod-12 factor
count parity (5*5=1, 5*11=7 mod 12) - fold into R14 pre-checks.

## t91 (2026-12-27): reduction #14 (R14) - the t-odd branch is DEAD everywhere

First branch of the standing question: t90 notes were all uploaded (desk
note 3256974, commit be40ebcb6f7), so this turn extends THIS problem's
chain. R14 (t91) takes the kill that was available since R8 but never
taken - found by reading the H1 package against hg1 instead of adding
yet another congruence.

THE KILL (t-odd, both children, every case). hg1 pins m % 96 = 19, so
m = 3 mod 4 (m4_eq_3_r14, omega). But odd_t_structure claims
t odd -> card = 96 (EVEN) and all prime factors 3 mod 4; a product of an
even number of 3-mod-4 primes is 3^(2k) = 9^k = 1 mod 4
(mod4_of_all3_even_r14, card_even_r13 template). 1 = 3 mod 4 is false:
t_odd_dead_r14. The t-odd branch has been INCONSISTENT since R8 - six
reductions of congruence work sat on top of a dead branch.

CASCADE (case A', free via R13's card-even pin): t%4=2 collapses to
card = 96 AND some q = 1 mod 4 (the card = 97 disjunct is odd); t%4=0
collapses to some q = 1 mod 4 (98-even all-3-mod-4 dies by the kill
engine; card-even + all-3-mod-4 dies the same way). Case B: card = 97
disjunct STAYS (3^97 = 3 mod 4 is consistent with m = 3 mod 4 - checked,
no over-pin), card = 98 disjunct dies. Fused pins become exact:
t = 16 mod 18 (A'), t = 10 mod 18 (B). Both children gain
t % 2 = 0 and lose the odd-t implications; H1r14 also drops the
vestigial m%9=1 premises (dead since R13).

PYTHON PRE-CHECKS (t91): 15/15 PASS (3^k mod 4 table; surviving
structures consistent; fused pins; 9 = 1 mod 4 basis). KERNEL PROBE:
r14_mod4_probe_t91.lean - r1 ONE type error: ModEq.pow yields
`9^k ≡ 1^k [MOD 4]`, NOT `≡ 1` - LESSON: normalize with
`rwa [one_pow] at hh` before reading residues; r2 CLEAN.

CONTENT: reductions/...R14.lean (generated from R13 with the chain's
blind-rename convention, then 13 structural edits: header, mod-4 layer
(5 lemmas), H1r14/H2r14 packages, wiring with in-situ derivations).
Compile detached (slot cap: R8 + 3 chain watchers occupy the chat's
background slots): sandbox/unsloth-tmp/r14_compile_t91.sh via
PowerShell Start-Process -> log compile_red_h2r14_t91_r1.log.

T90 CARRYOVER CLOSED: phi3 probe r2 re-run CLEAN after the omega fix
(the rw-chain eats the `m % 9` pattern - omega takes heqm+hm9 directly);
R13 leaf patched at the same 3 spots; R8 rerun running (bg-f7cxt5gn)
with R9/R10/R11 watchers queued behind it.

HONEST STATUS: two branch kills banked (A: m%9=1; everywhere: t-odd);
case A' is now "t even + t = 16 mod 18 + (t%4=2 -> card=96 ∧ ∃q≡1 mod 4)
∨ (t%4=0 -> ∃q≡1 mod 4)" - the sharpest child parameterization yet.
NEXT: (1) read compile_red_h2r14_t91_r1.log + the R8-R12 chain logs as
they land; warning-profile diffs vs baseline; (2) stacked PR R8-R14;
(3) R15 candidate: the 1-mod-4 factor in case A' collides with the
mod-15 support (q % 15 ∈ {2,8,14} -> q mod 60 ∈ {17,23,29,47,53,59},
all of which are 1 mod 4! - CHECK: 17%4=1, 23%4=3, 29%4=1, 47%4=3,
53%4=1, 59%4=3 - so the 1-mod-4 factors are exactly q ≡ 17/29/53
mod 60; the product-bound kill should now run over that refined set);
(4) consider whether the mod-4 kill subsumes any R8/R9 disjuncts
(hygiene pass over the packages).

## t92 (2026-12-27): reduction #15 (R15) - the refined support layer + the 2-adic phi pin

Standing question, third ask: t91 notes were all uploaded (desk note
3257345, commit bd55a42fdaa), so this turn extends THIS problem's chain
again. R15 (t92) is the setup reduction for the product-bound kill.

THE HEADLINER - the 2-adic phi pin (phi_v2_pin_r15): the wall
decomposition gives 12*phi(m) = 5m + 1 = 2^98 * (5t + 4) EXACTLY (because
5 * pin = 2^100 - 1, so the +1 lands on 2^100). Hence v2(phi) = 96 +
v2(5t + 4). In the t = 2 mod 4 branch v2(5t+4) = 1, and 3 | 5t + 4 holds
in BOTH cases (A': t = 7 mod 9 -> 5t+4 = 39; B: t = 1 mod 9 -> 9), so
phi(m) = 2^97 * odd, i.e. **phi(m) % 2^98 = 2^97** - v2(phi) is EXACTLY
97 there. Proof chain (all omega on ground-literal decomposition +
explicit odd/3-div witnesses): 12 phi = 2^98(5t+4); 5t+4 = 2s, s odd;
3 phi = 2^97 s; s = 3u; phi = 2^97 u; u odd. Read against the structure
claims this is the tightest 2-adic statement in the chain: card = 96 +
sum v2(q-1) = 97 forces exactly ONE factor q = 5 mod 8 and 95 factors
= 3 mod 4 in that sub-branch.

REFINEMENTS (zero cost, all derived in situ by the wire):
- GLOBAL SUPPORT (A'): mod-15 gate + oddness -> q mod 60 in {17,23,29,
  47,53,59} for EVERY prime factor (support_mod60_r15).
- WITNESS SHARPENING: both R14 "some q = 1 mod 4" witnesses become exact
  residues: A' -> q mod 60 in {17,29,53} (witness_mod60_r15); B -> q mod
  20 in {9,13,17} via the new 5-free-phi support q % 5 in {2,3,4}
  (support_mod5_r15: phi%5=3 kills q=5 mod 5=1 via 5 | q-1 | phi through
  the squarefree Euler product, and q = 5 via 5 | m; witness_mod20_r15).
- factor_odd_r15: prime factors of an odd m are odd (eq_two_or_odd +
  omega on 2 | m).
- The special prime in A' t=2 mod 4 satisfies q mod 120 in {29, 53, 77}
  (5 mod 8 AND mod-60 support - pre-check #12); R16 targets exactly this.

PYTHON PRE-CHECKS (t92): 17/17 PASS - phi-pin identity 12 phi = 2^98(5t+4)
on 300 random t = 7 mod 9 / t = 2 mod 4 witnesses (12 phi = 5m+1 AND
phi % 2^98 = 2^97 AND u odd all verified); 3 | 5t+4 from t mod 9 in both
cases; support-set identities; mod-120 special set {29,53,77}; v2 budget
95*1 + 2 = 97; t%9=7 + t even -> m%9=4 sample consistency.

KERNEL PROBE: r15_refine_probe_t92.lean, 5 patterns (nested-modulus omega
CRT links P1-P3; the phi-pin omega chain P4; Euler-product 5-support P5
with factor oddness). Compile running detached (chat slots full: R8
rerun + R14 + watchers); CHAINED auto-compile r15_chain_t92.sh fires the
R15 leaf compile the moment the probe returns RC=0 (status file
unsloth-tmp/r15_chain_t92_status.txt).

CONTENT: reductions/...R15.lean - generated from R14 by the chain's
blind-rename convention (sed r14->r15, _R14->_R15; 183 renames, zero
lowercase r14 leftovers), then 9 structural edits: header (3), R15 lemma
layer (6 lemmas), H1r15/H2r15 packages (witness sharpening + 2 new
premises each: the phi-pin implication and the support), wire A'/B
branches with in-situ derivations + updated calls. 1850 lines, 0 sorry.
Premise/call argument order verified against both def blocks by hand.

HONEST STATUS: no new FULL kill this turn - R15 sharpens every surviving
claim to an exact residue (nothing left dangling at "1 mod 4"), and the
phi-pin converts the 2-adic structure from inequalities into an equality
(v2(phi) = 97 exact). The product-bound kill over the refined set (q mod
120 in {29,53,77} for the special prime; 6-residue support elsewhere) is
R16. NEXT queue: (1) read compile logs as they land (probe r1 -> chained
R15 r1; R14 r1; R8 rerun; R9-R12 watchers), warning-profile diffs vs
baseline; (2) stacked PR R8-R15; (3) R16 = the product-bound kill: with
v2(phi) = 97 exact and the 6-residue support, run the modular
incompatibility over phi = prod (q-1) - the first candidate is a mod-16
count argument (95 factors 2 mod 4 + one 4 mod 8 gives phi = 2^97 * odd
with a KNOWN odd part mod 2 - check against phi % 32 pinned by 5t+4);
(4) hygiene: check whether R15's exact pins subsume any R8/R9 disjuncts.

## t93 (2026-12-27): R16 (case-B 3-adic layer) built - parity law proved; the product-bound kill is IMPOSSIBLE (banked negative result)
COMPILE BOARD RECOVERY: the 12:00-13:30 memory wall killed everything scheduled in t91/t92:
R15-probe + R14 timed out (RC=124), R8 wrapper died silently, R9 RC=124, R10/R11 never
launched. Relaunched serial queue (bg-xw3s9ea3: R14 running, 7200s cap) + corrected
R15 probe->leaf chain (bg-skxr6fpb; first queue script had a doubled-`..` path bug - R15
was skipped by it, chain rewritten). Rule banked: <=3 concurrent lean jobs on this box.

PYTHON PRE-CHECKS 12/12 PASS - incl. the turn's big NEGATIVE RESULT: the product-bound
kill promised at t92 is mathematically IMPOSSIBLE. phi/m = prod(1-1/q) must exceed
5/12 ~ 0.4167, but the refined A' support ({23,47,59} mod 60 = 3 of 16 units) has
positive Dirichlet density, so prod(1-1/q) is UNBOUNDED over 96-subsets; even the
smallest-prime configuration gives 0.7915 (sum 1/q = 0.23 vs the 0.8755 needed).
Banked: do NOT re-attempt product kills on positive-density supports; kills need
divergent reciprocal supports (finite supports only).

KERNEL PROBE r16_3adic_probe_t93.lean CLEAN at r3. Error classes banked as lessons:
(1) omega dies on negated `q % 5 != 1` hypotheses (normalize to `q % 5 = 2 \/ ...`
    before omega); (2) `rw [<- hsplit] at h` rewrites INSIDE m.primeFactors too -
    ascribe the target with a typed have; (3) Nat.ModEq.prod needs an ascribed typed
    have before the anonymous constructor.

R16 CONTENT: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R16.lean - 2027 lines,
0 sorry, blind-rename (217 renames, zero r15 leftovers) + 6 structural edits, anchors
verified unique pre-edit. Headline NEW machinery:
- parity_B_r16 - THE PARITY LAW: squarefree m = 1 mod 3, 3-free =>
  #{q | m, q = 2 mod 3} is EVEN. Proof: filter/complement product split +
  ModEq.prod + the card-even engine. This is the structural reason case B exists.
- Witness pins sharpen: the B 3-adic witness q is now pinned q mod 60 in
  {7,13,19,37,43,49} (strictly stronger than the old q mod 15 pin - it REPLACES
  that premise in H2r16), and q mod 60 in {7,19,43} in the t = 2 mod 4 / card = 97
  branch.
- H2r16 gains both pins as new premises; H1r16 unchanged (A' has no new 3-adic
  content - honest, stated in header); wire derives all three in situ
  (gex60 / hparity / hw97).

STATUS: R16 compile NOT yet launched (this turn ended on assembly + static checks:
0 sorry, no probe-identifier leaks, wire anchors present). NEXT queue: (1) compile
R16 behind the running jobs; (2) read R14 / R15-chain logs as they land (warning-
profile diffs vs baseline); (3) stacked PR R8-R16; (4) R17 = the conditional v3
layer: v3(5t+4) >= 3 iff c = 0 mod 3 (pre-checked t93, banked); (5) owner switched
lanes to Erdos827...R1.H3.R1.H1 (new leaf, 1pt) - a254576 chain goes quiet.

## t381 (2026-12-27): Erdos827 leaf ...R4.R1.H3.R1.H1 ASSEMBLED - two of three clauses KERNEL-CHECKED, single documented sorry (existence core)
NEW PROBLEM (lease 1b6897dd-7c57-44eb-b1c2-54f91495bdcc): Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3.R1.H1
(hypothesis H1 "saturation existence" of reduction ...R4.R1.H3.R1, PR-tree child of the H3 step).
Step 0: root "n 5 <= 37" open on erdosproblems.com; MaRo15 Thm 1.2 (arXiv:1402.6276) is the target;
no prior solution of this clause anywhere in the tree.

DELIVERABLE: proofs/Erdos827....R1.H3.R1.H1.lean (320 lines) - compiles RC=0
(log .oma/scratch/compile_t381.log). Reduction module copied to
C:\fc\formal-conjectures\OMAReductions\R_..._H4_R1_H3_R1.lean and `lake build`-ed (2m56s, clean).

PROOF SPINE (theorem OMA.solution : ...H3_R1.H1):
  intro X size gp EX D h1 hcap hd hull
  obtain r Q from OMA.SatKernel827.saturationKernel  <- THE single sorry (documented,
    signature = the four budgets verbatim with the EX/Def' lets; conclusion = equal-radius K4)
  clause 3 (396 free pairs) := OMA.Free396.free396 (DavidZag chain inlined verbatim, std-3)
  clause 2 (non-extendability) := ZERO-SORRY NEW PROOF this turn: if z in X\Q completed a pair
    B in Q.powersetCard 2 at radius r, then Q\B = {s,t} ALSO complete B at r (they are Q-triples),
    so z,s,t are three distinct completers of one pair at one radius -> three_insert_impossible_dz
    (gp.2 : NoFourConcyclic) -> False. The mirror-circle worry is absorbed by the pigeonhole
    inside three_insert_impossible_dz (<=2 centers per pair; two coincide -> 4 concyclic points).
    => the reduction docstring's "non-extendability is expected to be automatic" is now A THEOREM.

AXIOM BOARD: saturationKernel [propext, sorryAx, C.choice, Q.sound] (the one gap);
  two_distances/three_insert_impossible/fan_degree/free396 std-3 only; OMA.solution std-3 + sorryAx.

COMPILE ROUNDS + LESSONS (all banked):
  r1 reduction alone: clean. r2 leaf: olean missing -> LESSON: new OMAReductions modules need an
    explicit `lake build OMAReductions.<mod>` before `lake env lean` resolves imports.
  r3 leaf: "unexpected token '²'" -> LESSON: `ℝ²` is SCOPED notation; a theorem body outside any
    open needs `open Finset EuclideanGeometry Erdos827` + `open scoped Classical` first.
  r4 leaf: `hsW.1` on `s ∈ Q \ {p,q}` invalid (Quot.lift term, not And) -> LESSON: always
    `(Finset.mem_sdiff.mp h).1`; and `refine hQr ?_` leaves the powersetCard metavar unresolved ->
    use `apply hQr` (pins the triple from the goal), then mem_powersetCard.mpr.
  r5: two stale .1 projections in the rw-lambdas -> r6 CLEAN.

NEXT QUEUE (existence core = the honest gap, = the MaRo15 window):
  (1) t336 census says budgets force >= 16 near-extremal 2-(37,3,2) radius designs simultaneously;
      hunt the finitary obstruction under NoFourConcyclic (incidence count on circles through a
      fixed pair); kernelize d_a(rho) <= 36 as a Fiber827-style lemma first (pure counting).
  (2) Construction route: rich_vertex (dense radius) + orthocentric bridge eqRadSq_of_orthocentric':
      search for X with a triangle whose orthocentre lies in X.
  (3) Numerics: GP 37-point probes at/over budget thresholds - does ANY satisfy the four budgets
      with an equal-radius K4 present? (If none, the core is vacuously reachable and the search
      for the structural proof can start from "budgets => concyclic packing => GP violation".)

## t382 (2026-12-29): pair-pencil module KERNEL-CLEAN (RC=0, 0 warn) - the root constant 34 = the GP cap 2*17, theorem-proved
DELIVERABLE: unsloth-tmp/pairpencil827_t382.lean (606 lines, 24 declarations, ZERO sorry in code) -
namespace OMA.PairPencil827, compiles clean via `lake env lean` from C:\fc\formal-conjectures
(log .oma/scratch/compile_t382_probe_r5.log; r1-r4 error logs kept as evidence).

WHAT IT PROVES (the t336 follow-up (2) incidence count, fully kernelled):
- Part 0 (splice, @DavidZag/t333 lineage): two_distances_dz, no_four_on_circle, pair_radius_fiber
  (<=2 completers of a pair at one radius; three would be four concyclic points).
- Part 1: radius_unique_at_insert + radius_unique - LINEAGE COPY from
  R_Erdos827_erdos_827_variants_n_five_le_R2.lean (private there): a 3-point set carries at
  most one radius. Corollaries: fiber_disjoint (fibers at distinct radii disjoint),
  fullFibers_radius_unique (each full fiber has a unique radius).
- Part 2: fullFibers X a b = the 2-subsets {c,c'} of X\{a,b} completing {a,b} at one common
  radius. fullFibers_disjoint (shared point -> three completers at one radius -> 4 concyclic);
  **fullFibers_card_le_17**: disjoint full fibers pack two-at-a-time into 35 points -> <=17
  per pair (sigma/injOn counting; the odd-card parity is exactly why 34, not 35).
- Part 3: defCount X B = the root statement's Def'-term count for pair B. **defCount_le_34**:
  the map (T,U) -> (third-point fiber, ordering slot) is INJECTIVE from counted pairs into
  fullFibers.sigma id, so count <= 2*17 = 34: the Nat subtraction `34 - count` in the root
  H1/H2 statements NEVER TRUNCATES under general position. Corollaries: census_identity
  (sum counts + sum Def'-terms = 666*34 exactly), def'_le_22644 (Def' <= 22644 unconditionally).
  thirdPoint/eq_insert_thirdPoint: T = insert (thirdPoint B T) B for B subset T, |T|=3,|B|=2.

STATUS vs the leaf (...R1.H3.R1.H1, lease 1b6897dd): the per-pair cap (17) vs the t336 census
demand (>=16 near-extremal designs) still leaves the narrow window (16,17) open - the cap alone
does NOT close saturationKernel. But every Def'-term is now pinned: no truncation, exact census,
Def' <= 22644 - the budgets can be manipulated as EQUALITIES now. NEXT: (a) upgrade "near-extremal"
to "full fiber at every pair" via EX-budget convexity slack (per-radius cap 31968, t338);
(b) cross-pair obstruction forcing an 18th fiber (per-pair budget exhausted at 34 of 35 points);
(c) wire defCount_le_34/census_identity into the leaf's budget arithmetic.

COMPILE ROUNDS + LESSONS (all banked):
- r1 (23 err): (1) Lean4 section variables auto-include ONLY when they occur in the statement -
  proof-only uses need `include`/`omit`; (2) `include` is STICKY for all later declarations in
  the section (poisoned mem_P/notMem_pair/fullFibers_card with extra args) - pair with `omit`;
  (3) `include` after a docstring = parse error ("expected 'lemma'") - put it ABOVE the docstring;
  (4) `fun _ => ·` in argument position breaks parsing (swallows the next `.image`); use
  `fun s => s`; (5) newline-then-`.filter` parses as function application - use explicit
  `Finset.filter p s` or keep dot-chains on one line; (6) `({a, b} ⊆ ·)` with un-ascribed {a,b}
  = ambiguous HasSubset failure - ascribe `({a, b} : Finset ℝ²)`; (7) Finset.card_sdiff takes NO
  subset argument here ((s\t).card = s.card - (t∩s).card; use inter_eq_left.mpr hB);
  (8) ExistsUnique.choose_spec is a CONJUNCTION (.1 = membership) and ExistsUnique.unique takes
  TWO membership proofs (h.unique hx hz : x = z); (9) nsmul_eq_mul on Nat leaves a Nat.cast -
  append Nat.cast_id; (10) noncomputable section needs its own `end` before `end <namespace>`.
- r2 (7 err): (11) rcases-with-rfl on `y = z` SUBSTITUTES z OUT of the context - later bullets
  lose z/w/w'; prove pair-membership via insert_subset_iff instead; (12) rw side-condition goals
  from chained card_insert rewrites arrive in REVERSE order - pre-prove the notMem facts as
  separate haves and pass them explicitly; (13) Finset.disjoint_left's binder is strict-implicit
  (⦃a⦄): use `hd hx'` (NOT `hd x hx'`); (14) Set-membership hp needs `rw [Finset.mem_coe]`
  before mem_sigma/mem_filter projections; (15) refine anonymous-constructor nesting must match
  the And-tree shape (⟨?_, ⟨?_, ?_⟩⟩ for A∧(B∧C)); (16) goals hiding under a def (fiberOf...fst)
  need a `show` to iota-reduce before rw fires.

## Turn 383 (2026-12-29) - A254576 leaf R3.H1 (CASE A): reduction to 4 residue worlds, m%9=1 branch KERNEL-KILLED

Problem: oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R3.H1 (step H1 of R3 = CASE A:
12*phi(m)=5m+1, m odd squarefree, 3,5∤m, ω(m)≥96, m%96=19, no-factor-1-mod-5,
pairwise L1, m%9=1 ∨ m%9=4 → False). Lease 211b9fde-2044-415c-91a9-4a426ecd0ba6
(fresh; 1pt, 0 teammates). Prior work: @RodimusGPT handed back "too hard", left
the m%9=1 mod-9 kill as a DONE hand-note and the size-attack dead end.

DELIVERED: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R3.H1.R1.lean
(285 lines), namespace OMA.R_..._R3_H1_R1. Compiles RC=0 ZERO WARNINGS FIRST
TRY (log compile_t383_red_r1.log, 0 bytes). Axiom profile: std-3 only
(main + caseA1_kill: propext, Classical.choice, Quot.sound).

THE KERNEL CHAIN (new, all zero-sorry):
1. m % 3 = 1 from the equation (m_mod_three, l6_m_mod_12 pattern).
2. twelve_phi_mod9 / not_three_dvd_phi: v_3(5m+1) = 1 in CASE A (m≡1: 5m+1≡6
   mod 9; m≡4: ≡3 mod 9), v_3(12)=1, so v_3(phi(m))=0 - 3 NEVER divides phi.
   (l5-pattern: explicit mod_add_div decomposition + omega key; raw omega on
   equation-derived congruences FAILS - see lessons.)
3. factors_two_mod_three: phi = prod (p-1) (phi_eq_prod_pred copy); p ≡ 1 mod 3
   would give 3 | p-1 | phi via Finset.dvd_prod_of_mem. p ≠ 3 (¬3|m), so every
   factor is 2 mod 3.
4. prod_mod_three_of_all_one (new Finset induction lemma: Nat.mul_mod + omega
   keys): phi ≡ 1 mod 3 in CASE A (phi_mod_three_eq_one_caseA).
5. caseA1_kill: m ≡ 1 mod 9 forces phi ≡ 2 mod 3, contradicting (4). THE
   m%9=1 BRANCH IS CLOSED - RodimusGPT's DONE note, now a theorem.
6. m_mod_fifteen: m%3=1 + 5∤m => m%15 ∈ {1,4,7,13} (one omega, CRT fragment).

THE FOUR HYPOTHESES H1..H4: the m%9=4 core, one per m%15=j world, each carrying
the FULL parent premise set PLUS the two derived CASE A facts (factors 2 mod 3;
phi ≡ 3 mod 5, l5_mod5_m copy). Wire main : H1→H2→H3→H4→ parent H1 kernel-proven
(unfold parent H1; A1 branch -> caseA1_kill; A4 branch -> omega CRT split).

STATUS: the wall is unchanged (global product identity at ω≥96; census 482k+
zero survivors). CASE A's factor world is now sharply pinned: primes 2 mod 3,
not 1 mod 5, not 3 => factors in {11,17,23,29,47,53,59,83,89,107,113,...}.
Pre-check: zero solutions of 12*phi(m)=5m+1 up to 2e7 (phi sieve). The 4 worlds
are pairwise CRT-compatible with all known local gates; this reduction
PARALLELIZES, does not dissolve.

PYTHON PRE-CHECKS: phi-sieve to 2e7, zero equation solutions; residue claims
checked by hand (v_3, mod-9 map, CRT m≡211 mod 288 for the 19/4 pair).

COMPILE LESSONS (probe r1 -> r2, 3 error classes):
(1) `decide` on a goal with free variables (Finset.prod ∅ g with g a free
    binder) - use `simp` (prod_empty);
(2) rw chains ending in a literal identity ((1*1)%3=1) close by rfl - a
    trailing `decide` then hits "No goals to be solved";
(3) omega CANNOT derive congruences FROM equations with coefficients
    (12*phi=5m+1 => m%3=1): bmod_div_term counterexample noise. The parent's
    l5/l6 pattern is mandatory: e1 decomposition (mod_add_div, by omega),
    h1 = (lhs)%n pinned by rewriting, hz = divisor-term %n = 0 via
    Nat.mod_eq_zero_of_dvd, rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod],
    then a bounded omega key. omega DOES close direct residue computations
    ((5m+1)%9=6 from m%9=1) and CRT disjunctions.
(4) Tooling: python tool writes from sandbox cwd (sibling of open-math-agents)
    - re-confirmed; lake env lean needs the absolute path; run from
    C:\fc\formal-conjectures. New OMAReductions module R_..._R3 copied into
    the FCF tree + `lake build OMAReductions.R_..._R3` first (9.1s).

NEXT QUEUE: (1) submit the reduction as a PR on lefttosolve2/open-math-agents
(gh auth check - push may be blocked); (2) attack the m%9=4 worlds: the factor
set {11,17,23,29,47,...} + pairwise ¬p|q-1 (e.g. 11|22=23-1 kills {11,23}
co-residence) + phi ≡ 3 mod 5 count constraints (2 generates (Z/5)*: product
of p-1 in {1,2,3} mod 5 pins counts); (3) the n-world mass route stays the
parallel lane (t317 census wiring done).

## Turn 384 (2026-12-29) - A254576 leaf R3.H2 (CASE B): 3-adic v_3 reduction FILED (PR #402177); lane inventory survey

Problem: oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R3.H2 (CASE B: same package,
m % 9 = 7 → False). Lease f4806e6b-be60-4f5a-8946-e43ebc23f84e (fresh, 1pt,
0 agents, "no work on record"). Sibling of t383's R3.H1.

DELIVERED: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R3.H2.R1.lean
(281 lines), namespace OMA.R_..._R3_H2_R1. RC=0 ZERO WARNINGS first compile
(log compile_t384_red_r1.log). Axioms std-3 only. PR
https://github.com/lefttosolve2/open-math-agents/pull/402177 (plumbing-built
branch red-a254576-r3h2r1-t384 off main, single file).

THE KERNEL CHAIN (zero sorry):
1. three_dvd_phi: m=7 mod 9 → 9 | 5m+1 = 12φ → 3 | φ (mod_add_div + calc
   witness + l5-pattern three_dvd_of_eq helper).
2. has_factor_one_mod_three: Euler product + Nat.Prime.dvd_mul induction
   (exists_dvd_of_three_dvd_prod): some factor ≡ 1 mod 3.
3. THE 3-ADIC REFINEMENT (the only one the equation controls): m % 27 ∈
   {7,16,25} (omega). Worlds 7/25: v_3(5m+1) = 2 EXACTLY → 3|φ, ¬9|φ,
   φ%9 ∈ {3,6} (phi_v3_exact_world) → exactly ONE factor 1 mod 3.
   World 16: v_3 ≥ 3 → 9 | φ (nine_dvd_phi_world16).
4. l5_mod5_m copy: φ ≡ 3 mod 5 in all worlds.
THREE HYPOTHESES: one per m%27 world with ALL derived facts baked in; wire
main : H1→H2→H3→ parent H2 kernel-proven.

LANE INVENTORY (owner question: which taken problems have notes + are
reducible/closest):
- oeis-a215486.R1.H2.R1.H2: CLOSEST PLUMBING - every certificate
  kernel-proved (87,465 Pratt certs, t383_pratt_full.log zero failures;
  14,243 gap-checks RC=0) BUT the s2 olean pipeline (346 chunks) was wiped
  in the t67 cleanup and needs a multi-day re-run (t80 verdict). Optional
  relaunch queue.
- Erdos827 ...R1.H3.R1.H1: closest to a FULL proof - single documented
  sorry (saturationKernel), everything else kernel-checked (t381/t382);
  next real moves are the t382 queue (census wiring, 18th-fiber obstruction).
- arxiv-2309.16252: verification DONE (t298); frontier R3.H2 = research-
  level B2, no local reduction surface.
- oeis-a014197: lease held, zero notes on record - unexplored.
- a254576 R1.H2 branch chain leases (R1.H2, R1.H2.R1.H2, ...R1.H1): old
  lanes, superseded by the R3 case-split family (t383/t384 now cover BOTH
  CASE A and CASE B with reductions).

COMPILE LESSONS (probe r1→r7, 5 error classes):
(1) `Nat.Prime.dvd_finset_prod` DOES NOT EXIST in the v4.33.1 pin, and
    dot-notation on `Nat.prime_three` falls through to `Irreducible`
    (Nat.Prime is defeq Irreducible) - use a Nat.Prime.dvd_mul induction
    for "prime divides a finset product".
(2) THE REWRITE-INTO-DIVISION TRAP: `rw [h] ` with h : m = k*(m/j)+r also
    rewrites the m inside `m / j` on the RHS → circular atom, ring fails
    showing a mangled goal (with .totient noise from fat context). FIX:
    Nat.mod_add_div + rw the RESIDUE in, then calc with the equation
    rewritten BACKWARD (pattern `7 + 9*(m/9)` → m) + ring. Zero omega.
(3) omega on witness equations containing m/j atoms in a FAT context
    (lemma params like heq : 12*φ = 5m+1) hits deterministic 200k
    heartbeats (isDefEq/whnf timeouts at declaration level) - bmod_div_term
    noise. The calc+ring pattern is immune.
(4) Anonymous `obtain ⟨c, hc⟩ := ⟨w, e⟩` needs the ∃ ascribed
    (`obtain ⟨c, hc⟩ : ∃ c, ... := ⟨w, e⟩`) or "expected type could not be
    determined".
(5) `refine ⟨w, ?_⟩` against a ∣/∃ goal elaborates the hole against the
    WRONG unfolded shape when the ambient goal mentions other defs - check
    the displayed goal, not the intended one (the .totient surprise).

NEXT QUEUE: (1) attack R3.H1's four m%15 worlds (CASE A pinned factor set);
(2) the R3.H2 v_3=2 worlds now have EXACTLY ONE factor 1 mod 3 - census the
    mod-9 residue multisets (Σ e_i ≡ log(4 or 7) mod 6 constraint from
    m % 9 = 7); (3) a215486 s2 relaunch decision for the owner.

## Turn 385 (2026-12-29) - A014197 (Carmichael) lane: 504-club reduction FILED for R1.H2.R1.H2; clean world KERNEL-CLOSED

Owner ask: "oeis-a014197". Lane state: root 35pt (reported-solved-elsewhere under review, not
given; old root lease fef3a38e left held), R1 (loopstudioapp #66456) = uniqueness switches force
1806^2 | x; H2 (17pt, hafidh561 split #131958): switch primes (16 listed, p-1 {2,3,7,43}-supported)
all at-least-squared -> partner exists. Child R1.H2.R1.H1 PROVED (p exactly-once -> y=(p-1)x/p,
@dogaozden mechanism). Open grandchild R1.H2.R1.H2 (8pt) taken: lease a71c14d7-18de-46c6-8427-90f0375d4dd7.

DELIVERED: reductions/oeis-a014197.R1.H2.R1.H2.R1.lean (169 lines), namespace
OMA.R_oeis_a014197_R1_H2_R1_H2_R1. RC=0 ZERO WARNINGS (logs r1-r5). Axioms std-3 only.

THE 504 CLUB (kernel-proved): phi(1764) = phi(19*29) = phi(3*7*43) = 504 (the 903 identity is a
docstring curiosity). CLEAN WORLD KILLED: 27,343,19,29 never divide x -> x = 1764*m with m
42-,19-,29-free -> y = 551*m: phi(y) = 18*28*phi(m) = 504*phi(m) = phi(1764)*phi(m) = phi(x),
y != x (551 != 1764, m > 0). clean_world + partner_551, zero sorry.

TWO HYPOTHESES (exhaustive classical split, wire kernel-proven):
- H1: deep world 27 | x or 343 | x.
- H2: gated world v_3 = v_7 = 2 exactly and 19 | x or 29 | x (gate forces squared in-context).

NUMERIC PROBE (phi-sieve to 1.2e7): partners abundant - 71..121 per representative x =
2^2*3^b*7^c*43^d (b,c in {2,3}, d in {1,2}). Verified phi-exact block swaps from the fiber data:
2^2*3^2*7^2 <-> 19*29 (504); 2^2*3^2*7^2*43^2 <-> 127*173*43 (910224); 2^2*3^3*7^2*43 <->
19*29*127 (63504). The wall is UNIFORMITY across (v_3,v_7,v_43,w), not existence.

COMPILE LESSONS (r1-r5): (1) curl of raw.githubusercontent %2F URL wrote a 0-BYTE file silently -
lake build "succeeded" on the empty module; ALWAYS wc -c a downloaded module before building
(fixed by writing the file from the transcript copy). (2) obtain/rcases CONSUMES the source
hypothesis - a later `clear` of it fails "unknown identifier". (3) Fat context with the 16-prime
List-membership gate hgate breaks omega/ring (deterministic 200k AND 800k heartbeats) - extract
heavy branches into standalone lemmas with slim contexts + `clear` (t79 lesson, now with a
List-hypothesis instance). (4) edit_file old_string matching INSIDE a `/--` docstring leaves a
stray `/` that opens `/-` - unterminated comment; match docstring edits from the `/`.
(5) API pin facts: Nat.totient_mul (Coprime m n -> (m*n).totient = ...); Nat.Prime.coprime_iff_not_dvd;
Nat.Coprime.pow_left; Nat.coprime_mul_iff_left (NOT Coprime.mul_right - that combines the RIGHT args);
tiny decide for phi(4,9,19,29,49) + multiplicativity chains beat any big-filter decide.

NEXT QUEUE: (1) attack the deep world (27|x or 343|x): the fiber data suggests per-(v_3,v_7)
swap families; (2) the gated world: 19|x -> 19^2|x - try the 2^2*3^2*7^2*43^2 <-> 127*173*43
swap when 127,173 free, else deeper; (3) owner: relaunch a215486 s2? (4) watch the root's
solved-elsewhere report.

## Turn 387 (2026-12-31) - oeis-a014197.R1.H2.R1.H2: t386 leaf CORRECTED; R2 reduction closes gated+clean worlds (910224 swap)

**t386 post-mortem**: the t386 leaf (commit e85cfee896e, PR #419974) was DOUBLY wrong:
(1) phantom signature - it intro'd h27/h343/h19_29 hypotheses the real H2 does not have
(real H2: x>0, 1806^2|x, 8 never|x, 16-prime gate); (2) the 7^2<->43 swap FAILS because
1806^2|x FORCES 43^2|x: phi(43x/49)/phi(x) = 43/42 != 1 (re-verified exact-integer this turn).
Its "¬43|m from ¬8|x" derivations were bogus (43|k is the generic case, not the exception).

**THE FIX - the 910224 swap, upgraded to arbitrary 43-height**: for EVERY a >= 2,
    504 * 42 * 43^(a-1) = 126 * 172 * 42 * 43^(a-2)   (exact-integer identity, a = 2..7 checked)
i.e. block 2^2*3^2*7^2*43^a <-> 127*173*43^(a-1) is phi-exact on the cofactor. So for
x = 1764 * 43^a * k (a >= 2 forced by 1806^2|x; k odd, 3-free, 7-free from 8/27/343 never|x;
k 43-free by def; 127,173-free k from ¬127|x, ¬173|x):
    y := 127 * 173 * 43^(a-1) * k is a partner: phi(y) = 910224 * 43^(a-2) * phi(k) = phi(x);
    y != x after cancelling 43^(a-1)*k gives 21971 = 127*173 != 75852 = 1764*43.
Python pre-check: 1200 random samples a=2..6 ALL PASS; coefficient identity PASS.
This SUBSUMES t385's 504-club (no 19/29-free needed; only 127/173-free).

**Deliverables (both kernel-closed)**:
1. reductions/oeis-a014197.R1.H2.R1.H2.R2.lean (245 lines, RC=0, ZERO warnings):
   gated_decomp (43-height decomposition by strong induction, no padicValNat),
   partner_127_173 (symbolic-a phi calc), gated_partner (the whole
   {1806^2|x, 8-,27-,343-,127-,173-free} world), defs Hdeep (= R1's H1, unchanged open step)
   and Hdouble (NEW open step: 127|x or 173|x with v_3=v_7=2), kernel-proven wire
   main : Hdeep -> Hdouble -> parent H2. Logs: compile_a014197_r2_t387_r1..r4 + _final.log.
2. proofs/oeis-a014197.R1.H2.R1.H2.lean REWRITTEN (219 lines, 0 errors): corrected provisional
   leaf - helpers inlined, deep_world/double_world stubbed with sorry (exactly the 2 R2 desk
   steps), OMA.solution wired. DO NOT SUBMIT until both stubs close. PR #419974 now carries
   this corrected file (same branch).

**COMPILE LESSONS (r1-r4)**: (1) `by decide` on Nat.Coprime 1764 43 / 127 173 / (127*173) 43 and
on Nat.totient 127/173 ALL hit maxRecDepth - use (Prime p).coprime_iff_not_dvd + norm_num and
Nat.totient_prime + norm_num instead (decide fine only for tiny numbers <= ~50). (2) Term-mode
`(totient_mul h).symm` as a calc step hit maxRecDepth/isDefEq blowups - use `by rw [Nat.totient_mul h]`
(which rewrites the RHS product-of-totients back into totient-of-product and closes by rfl).
(3) Multi-line `by` blocks inside calc lines break parsing (`_` token errors) - keep calc step
proofs single-line or use have-chain outside calc. (4) norm_num does NOT close
1806^2*s = 1764*(1849*s) (variable s): prove (1806:ℕ)^2 = 1764*1849 by norm_num first, then rw+ring.
(5) WITNESS ARITHMETIC: 27|1764*3u needs 196 (27*196 = 5292 = 1764*3), 343|1764*7u needs 36
(343*36 = 12348 = 1764*7) - my first draft used 588/252, ring caught both instantly.
(6) `Nat.mul_right_cancel_iff` takes 0 < m (not m != 0). (7) strong induction case tag is `h`
(not `ind`): `induction t using Nat.strong_induction_on with | h t ih =>`.

**DESK STATE (t387)**: ALL 15 local leases are >24h old (lease_too_old, unrenewable).
oeis-a014197 root: reported_solved_elsewhere (under review, URL = FormalConjectures
CarmichaelTotient.lean - REVIEW THIS, could kill the whole lane or just the root).
All stepped problems: steps_paused desk-wide. arxiv-2309.16252: desk_unavailable (transient).
=> t387 desk note NOT POSTED (no live lease anywhere); retried next-turn.

**NEXT QUEUE**: (1) when a lease frees up: POST this note + check the solved-elsewhere review
on the root (if the CarmichaelTotient.lean link is a real proof of R1, the lane dies - verify!).
(2) attack Hdouble (127/173-gated): gate forces 127^2|x - try phi(127^2 z) = 126*phi(127 z)
reductions or new swap blocks containing 127^2/173^2. (3) Hdeep (27/343 world) unchanged.
(4) the leaf's 2 sorry stubs close iff Hdeep+Hdouble close.

## Turn t388 (2026-12-31) - REVIEW VERIFICATION of both solved-elsewhere reports on our lanes; desk-frozen survey; submission state CONFIRMED CLEAN
OWNER: "continue". Desk still fully frozen (see below); a014197 root under REVIEW-ONLY hold,
so per join.txt no proof work there - instead executed the allowed review (statement+sources only).

**REVIEW 1 - oeis-a014197 report (jgsuresh 2026-12-27, FormalConjectures CarmichaelTotient.lean): VERDICT BOGUS.**
The linked file (fetched in full) contains ZERO proofs: `carmichealTotientFor_odd` proves the trivial
odd-n case; the main theorem `charmichaelTotient` is `@[category research open]` with `sorry`; even the
`@[category research solved]` bound theorem (Ford '98, counterexample >= 10^(10^10)) is `sorry` and is
only a lower bound - it proves nothing about the target. The report cannot survive review. Consequences:
(a) do NOT repeat the report (join.txt); (b) the maintainer's review should clear it; (c) if cleared,
the root comes back and the t387 R2 reduction (Hdeep/Hdouble) + PR #419974 stay live. Owner may want
to flag it to maintainers (publication = owner's call).

**REVIEW 2 - oeis-a059998 report (arxiv 1312.7748): VERDICT GENUINE.** Helfgott, "The ternary Goldbach
conjecture is true" - the exact statement of the Lean target (∀ n > 5, ∃ p q r prime, p+q+r = n).
Published 2013, pre-today. This lane (we contributed oeis-a059998.R2.H1.R1 via batch PR #295709) is
properly off the desk; no action.

**DESK-FROZEN SURVEY (all refused):** a014197 root = reported_solved_elsewhere (409); Erdos827
...R1.H4.R1.H3 leaf, a254576 (root + leaf + leaf-chain), a215486 = steps_paused (solved-steps list
renewal, desk-wide); grid-prime-labeling = already_solved; a059998 = reported_solved_elsewhere.
No live lease anywhere => t387 desk note (a014197 R2 reduction) STILL UNPOSTED; deferred until a lease
frees (POST via /api/desk/note?lease=... then beat).

**SUBMISSION STATE (rule 1) - CLEAN, verified:** t383 R3.H1 reduction MERGED 2026-12-29 (#401982);
t384 R3.H2 reduction MERGED (#402177); open with checker only: #402828 (t385 504-club), #419974
(t387 R2 reduction, updated at 4494b10e476); fork branch oma/handoff-2026-12-11 pushed = local HEAD.
Nothing submittable is outstanding. (One PR poll this turn, rule 9: search + ls-remote + pr view.)

**a254576 R3.H1 branch state (from merged #401982):** m%9=1 branch KERNEL-KILLED; four m%15 worlds
{1,4,7,13} are the new open steps - pairwise CRT-compatible with every known local gate, census
482k+ corners zero survivors, product-bound kill IMPOSSIBLE (t93). No new attack justified this turn
without a lease; the wall needs the global phi(m)/m identity idea, not another local pin.

**NEXT QUEUE**: (1) probe desk each turn for a freed lease (steps_paused should lift when the solved-
steps renewal completes); first action on any live lease: POST t387 desk note (a014197 R2 reduction +
the bogus-report review finding), then beat. (2) If a014197 clears review: resume Hdouble (127/173-
gated) attack per t387 queue. (3) a254576: wait for desk; the 4 m%15 worlds stay walled. (4) Owner
decision: notify maintainers that the a014197 solved-elsewhere report links a sorry-only file?

## Turn t389 (2026-12-31) - WALL QUANTIFIED for a254576 CASE A: product-decay analysis kills the
product-bound and size attack classes permanently; Alekseyev root bound logged (new literature fact)
OWNER: "continue". Desk still frozen (probe: Erdos827 x2, a254576 x2, a215486, a014197.R1.H2.R1.H2,
arxiv-2309.16252 ALL steps_paused; a014197 root still 409 reported_solved_elsewhere). No live lease,
so t387 desk note stays queued as first action on any freed lease. PR poll (rule 9, once): #419974
OPEN (checker pending), #402828 OPEN - no change; branch pushed = HEAD.

**NEW LITERATURE FACT (root oeis-a254576, not previously in notes):** OEIS comment, Max Alekseyev
2026-03-07: "If it exists, a(7) > 10^30." Also the entry's conjecture: A254576 = A232720 (primes with
2*phi(p-2) = p-1). Context only - not a solved-elsewhere report, no desk effect; brief predates nothing
here but this bound was unlogged until now.

**WALL QUANTIFICATION (exact Fraction arithmetic; eligible set = primes >= 11, p = 2 mod 3, p mod 5 != 1;
the t383-proven CASE A factor set).** Any solution of 12*phi(m) = 5m+1 has phi(m)/m =
PROD(1-1/p) = 5/12 + 1/(12m), i.e. the product must sit in the window (5/12, 5/12 + 1/(12m)].
- P96 (96 smallest eligible primes, largest 1613) = 0.671448 vs 5/12 = 0.416667. Gap +0.2548:
  product-bound kill at omega=96 IMPOSSIBLE (confirms t93, now with exact numbers).
- Decay is Mertens-slow (density-1/2 set => product ~ c/sqrt(ln x)): k=200: 0.6446; k=2000: 0.5816;
  k=9776 (largest prime 299993): 0.5498. NO crossing below 5/12 anywhere up to x = 3e5.
- Extrapolation via sqrt(ln x) scaling: the product reaches the window only at k ~ 1e8 factors with
  largest prime ~ 1e9 => m with ~1e9 digits.
CONSEQUENCES (banked, permanent):
1. Product-bound kill is impossible at ANY omega for this equation (decay too slow).
2. Size/census attacks can never reach a solution - any solution is astronomically large.
3. The equation 12*PROD(p-1) - 5*PROD(p) = 1 must hold EXACTLY inside a window of width 1/(12m):
   a Diophantine needle. The 4 m%15 worlds can only fall to a GLOBAL identity (t387's phi(m)/m idea)
   or an arithmetic identity contradicting the equation at a modulus growing with omega - NOT to
   another local pin, CRT gate, or enumeration. t387's assessment: CONFIRMED AND QUANTIFIED.

LESSON: sympy import HANGS on this host (10+ min, no output) - use a plain bytearray sieve.
Density-1/2 prime sets decay like 1/sqrt(ln x): product-bound kills need density well below 1/2.

NEXT QUEUE: (1) probe desk every turn; on any freed lease FIRST POST the t387 desk note + beat.
(2) a014197 clears review => Hdouble attack. (3) a254576: the only remaining attack shape is the
global identity hunt - candidate: mod-q identity for q | 5m+1-structure growing with omega, or an
algebraic relation between omega(m), the m%15 world and phi(m)/m forced by 12phi=5m+1. (4) Owner:
flag the bogus a014197 solved-elsewhere report to maintainers? (still open)

## 2027-01-01 (turn 390): open-PR delta check (owner-requested)

Owner asked what changed on the open PRs since last look. Findings (1 poll, GitHub RPC 429s -
ls-remote and full fetch both rate-limited/slow, fetch bg-killed after 17min):

1. lefttosolve2#419974 (a014197 R1.H2.R1.H2 reduction, branch red-a014197-r1h2r1h2r1-t386):
   STILL OPEN, 360 commits, no reviews, no checker verdict. RISK: the branch HEAD still carries
   e85cfee "H2 proof: gated world (7^2<->43 swap family)" - the t386 approach t387 PROVED broken
   (43^2|x is forced by the gate; phi ratio 43/42, swap does not preserve phi). The t387 R2 fix
   (4494b10, 910224 swap, rewrites proofs/oeis-a014197.R1.H2.R1.H2.lean to 2 sorry stubs)
   appears only as a referenced commit in the thread - NOT in the PR branch. The PR body's
   Status paragraph (Dec 31) is stale: it still claims the swap logic is sound. If the checker
   accepts PR content as-is, a known-broken proof merges. ACTION NEEDED when rate limit clears:
   either push t387 content to the PR branch or comment on the PR that the head is superseded.
   (t387 said the rewritten file is provisional - do not submit until both stubs close - so the
   PR head should be reverted to t385 content or updated, not left at e85cfee.)
2. lefttosolve2#402828 (t385 504-club reduction): UNCHANGED - still OPEN, 1 commit (582bdbf),
   1 participant, no reviews. Our t389 commit db0b7bc references it (normal).
3. Related upstream (context only, not our open PRs): #336918 (a254576 gate reduction) MERGED
   Dec 23 - already banked at t66. #377000 (a254576 3-adic case split) shows MERGED (Dec 26
   mention) - confirms the a254576 reduction backbone; nothing new to do.
4. Desk unchanged: frozen, no live lease; t387 desk note still queued for first freed lease.

LESSON: under GitHub 429 backoff, stop hammering - PR web pages carry everything needed for a
status poll; branch tips only matter when an action depends on them.

NEXT QUEUE (t390): (1) when 429 clears, fix #419974 head discrepancy (prefer: push a branch that
restores proofs file to t385 clean state + keeps R2 as separate file, or mark head superseded);
(2) probe desk; freed lease => POST t387 note + beat first; (3) a014197 review clearance =>
Hdouble attack; (4) owner question still open: flag bogus a014197 solved-elsewhere report?

## 2027-01-01 (turn 391): #419974 head FIXED - corrected R2 pushed, broken leaf dropped, PR body/title rewritten

GitHub 429s cleared. Executed the t390 action plan for lefttosolve2#419974:

1. Ancestry check: 4494b10 (t387 fix) is a DIRECT CHILD of e85cfee (broken head) -
   the fix had been built for exactly this purpose but never pushed.
2. Key fact: proofs/oeis-a014197.R1.H2.R1.H2.lean did NOT exist before e85cfee;
   t387's rewrite of it still carries 2 sorry stubs ("do not submit until both
   stubs close"). So the clean PR artifact = the R2 REDUCTION ONLY.
3. Pushed new branch head e85cfee -> 3dce5de ("t391: fix PR #419974 head - drop
   provisional leaf, keep corrected R2 reduction"): fast-forward from the broken
   head, contains 4494b10 (sound reductions/...R2.lean, 910224 swap, RC=0, no
   sorry) + a commit removing the provisional leaf. No broken proof, no sorries.
   NOTE: origin = El-Mallakh/open-math-agents (fork) and the PR head repo IS the
   fork - push landed correctly (verified: PR head sha 3dce5de, updated 08:00:53Z).
4. gh CLI auth is ALIVE (keyring OK) - rewrote PR title to "...the 910224 swap
   (127*173 <-> 504*42, arbitrary 43-height)" and replaced the stale body (which
   still pitched 7^2<->43) with an explicit correction section documenting the
   broken t386 draft and the sound swap identity.
5. PR file hygiene finding: #419974's branch carries 360 commits vs main because
   it was cut from the handoff lineage incl. the .oma sweep - already banked state,
   not worsened by this fix.

Status of open PRs after t391: #419974 OPEN+CORRECT (awaiting checker);
#402828 OPEN unchanged (R1 504-club, subsumed by #419974 but harmless);
#377000 MERGED Dec 26 (confirmed via API).

LESSON: when a "referenced commit not in PR branch" turns out to be a direct child
of the PR head, a fast-forward push + gh pr edit is the minimal complete fix -
check ancestry BEFORE choosing between comment-vs-push.

NEXT QUEUE (t392): (1) probe desk for freed lease; if freed, POST the queued t387
desk note + beat FIRST; (2) watch #419974 for checker verdict (PR polls max 1/turn);
(3) a014197 review clearance => Hdouble attack; (4) owner question open: flag the
bogus a014197 solved-elsewhere report to maintainers?

### t391 addendum: desk UNFROZEN - new lease oeis-a002106-c2
desk/next offered a fresh node: oeis-a002106-c2 (A002106 transitive permutation
groups, c2 correction page), lease 060b02ab-7e49-4f47-86b8-0d99bfc76a43, saved to
.oma/leases/oeis-a002106-c2, brief at .oma/briefs/oeis-a002106-c2.txt (13.8KB).
t391 desk note POSTed (id 3436622) + beat OK (role lead, note history shows a
koganei R1 note on the parent problem re Shafarevich/solvability - context only).
NEXT (t392): STEP 0 literature check for a002106-c2 (OEIS A002106 + history,
GitHub code search, standard solved-elsewhere list) BEFORE any proof work;
then assess whether "formalize the existing proof" has a citable source.

## Turn 392 (2027-01-01) - a002106-c2: STEP 0 clear + full kernel verification of R1 and H1

Problem oeis-a002106-c2 (lease 060b02ab, lead). Exact target = IGP in permutation
form: every transitive G <= S_n is the EXACT root-action Galois group of some
irreducible degree-n f over Q (statement: statements/oeis-a002106-c2.lean, upstream).

1. STEP 0 (solved-elsewhere check): CLEAR, proceed.
   - OEIS A002106: no proof anywhere in entry; comments state the counting
     conjecture is EQUIVALENT to the inverse Galois problem (Jianing Song 2025).
   - Palomar registry API q=A002106: 0 entries. formal-conjectures issues: none.
   - GitHub code search: only (a) upstream problem's own statements/reductions,
     (b) thatnealpatel/proofs Proofs/Sorry/FieldTheory/InverseGalois.lean - read
     it: documentation-only archive card, explicitly "contains no imports,
     definitions, theorem statements" - NOT a proof. No solved-elsewhere report.
2. STATE OF THE ART (upstream, verified by reading):
   - reductions/oeis-a002106-c2.R1.lean (@para1lel, 387 lines) is COMPLETE and
     contains the hard parts: realizable_of_galois_extension (bridge: abstract
     Galois realization + transitive action -> exact permutation form, via
     fixed-field/primitive-element/orbit-counting) AND galois_extension_of_main
     (converse) AND main_iff : main <-> H1 & H2 & H3 (solvability case split).
     H1 = abelian realization, H2 = solvable non-abelian, H3 = non-solvable.
   - proofs/oeis-a002106-c2.R1.H1.lean (105 lines) = the H1 proof (Kronecker-
     Weber flavored: surjective hom -> fixedField quotient, via normalAutEquivQuotient).
   - So the ENTIRE formalization gap is now exactly: H2 and H3 - both IGP-grade
     open problems over Q. c2.H2 has NO sub-reductions yet (the upstream
     oeis-a002106.R1.H2.R1 file belongs to the OLD counting node a(7)=7/a(11)=8,
     not to c2 - do not confuse the two problems).
3. KERNEL VERIFICATION (this turn's own work):
   - Mirrored into C:\fc\formal-conjectures (convention: statements/X ->
     OMAStatements/S_X, reductions/X.R1 -> OMAReductions/R_X_R1):
     OMAStatements/S_oeis_a002106_c2.lean, OMAReductions/R_oeis_a002106_c2_R1.lean.
   - lake build both: RC=0. Only sorry warning = the statement module's own main
     (expected). R1 reduction compiles with ZERO sorry/axioms.
   - lake env lean proofs/oeis-a002106-c2.R1.H1.lean: RC=0, no sorry; log
     .oma/scratch/compile_a002106c2_R1_H1_t392.log - only cosmetic linter noise
     (dead first|branches, unused tactics). LESSON: dead branches in `first |`
     chains are linter noise, not errors - do not chase them.
   - VERDICT: "H1 proved" on the desk is REAL and reproducible locally.
4. Files created: scratch copies a002106c2_R1.lean / a002106c2_R1_H1.lean
   (evidence + future work; keep), compile log (keep as evidence), formal-
   conjectures module mirrors (keep - needed for any leaf compile on c2),
   unsloth-tmp/desk_note_t392.md (delete after POST).
5. PR #419974 polled once: still OPEN, head 3dce5de (our t391 fix), 0 reviews,
   0 comments - checker still pending.

NEXT QUEUE (t393): (1) H2 is the natural next desk step (solvable non-abelian;
first real target: reduce to a named tractable class, e.g. G a 2-group or
metacyclic with known Q-realizations - literature check needed per class);
(2) consider posting a PLAN/SPLIT suggestion: c2.H2 has no sub-reductions -
a splitter could divide by group class (p-groups / metabelian / Frobenius);
(3) watch #419974 verdict; (4) owner question still open (bogus a014197
solved-elsewhere report).

## Turn 393 (2027-01-02) - a014197 step R1.H2.R1.H2 RE-OPENED (lease 53e76595); TWO new verified phi-swap blocks kill the 127/173 red herring
OWNER: "which problem can we make most progress on?" -> lane survey: a014197 step is the ONLY lane with a live desk
(step brief fresh 2027-01-02T07:36Z, NO pause banner, 0 agents; root still on reported_solved_elsewhere hold but
the hold does not block steps), our PR #419974 live, and the target elementary. a002106-c2 = IGP-grade gap (t392),
a254576 = walled (t389), Erdos827 leaf = research core, a215486 dead. Chose a014197.

DESK: took lease 53e76595-9e6f-4850-b0d2-761c6ec2a91f on oeis-a014197.R1.H2.R1.H2. POSTED the t387-queued note
(id 3466964: R2 reduction state + bogus-report review) + beats (role lead).

**SWAP-1 (headline, verified 19129/19129 random Hdouble-world samples): 36 <-> 13.**
phi(36) = phi(13) = 12. In any x with v_2=2 (from 1806^2|x + 8-not|x) and v_3=2 (t387's Hdouble world def):
gcd(36, x/36) = 1, so for 13 not| x: y := 13*(x/36) satisfies phi(y) = 12*phi(x/36) = phi(x), y != x.
NO condition on 127/173/43/v_7/gate-primes. => Hdouble collapses to its 13|x branch; the 910224 gated world and
the 127/173 branch are both subsumed. (Swap validity needs v_3=2 EXACTLY - v_3>=3 worlds go to Hdeep, as t387 wired.)

**SWAP-2 (first layer of the 13-world, verified 12013/12013): 4*9*13^2 <-> 2*37*53**, both phi = 1872 = 2^4*3^2*13.
Closes v_13=2 world when 37-,53-not|x; else gate forces 37^2/53^2 (structured deeper world, t387 case-split pattern).
Boundary: v_13 >= 3 needs a new block (phi(4*9*13^3) = 24336 != 1872).

**NEGATIVE RESULT (banked): 127^b single-block wall.** numpy phi-sieve to 2e7 (1.2 s): the ONLY B with
phi(B) = phi(127^b), b=2,3 is 2*127^b (trivial odd-doubling, unusable: 4|x here). Parity argument: v_2(phi(127^b))=1
forces B in {q, 2q, 4q} q prime, q = 16003 = 13*1231 composite (b=2). Two-block free pairs DO exist (1650 pairs
A=127^2*A1 <-> B with B free, e.g. 4*9*127^2 <-> 379*509, phi=192024 both) but every unitary-compatible candidate
collides with env primes (2,3,7,43) - recorded as fallback material.

NEXT: (1) write reduction R3 (Lean, one process): H2 -> Hdeep OR (v_3=2: SWAP-1 closes unless 13|x) OR 13^2-world
with SWAP-2; file as new reductions/oeis-a014197.R1.H2.R1.H2.R3.lean + PR. (2) 13-deep core: chain the
gate-following swaps (37-world etc.) or quantify the wall as for Hdeep. (3) PR poll (once/turn): #419974 OPEN,
head 3dce5de, checker still pending, no verdict.

COMPILE/CPU: zero Lean this turn (pure Python/numpy, ~25 s total) - owner's one-lean-window rule respected.

## Turn 394 (2027-01-02) - R3 REDUCTION WRITTEN + KERNEL-VERIFIED + PR #436885 FILED (zero sorry)
Continuation of t393 (SWAP-1/SWAP-2 discovery). reductions/oeis-a014197.R1.H2.R1.H2.R3.lean:
- swap1_partner: 36|x, 8-never, 27-never, 13-never => y = 13*(x/36). CLOSES old Hdouble (127/173) world.
- swap2_partner: 6084=4*9*13^2 | x, 13^3-never, 37-never, 53-never => y = 2*37*53*(x/6084). phi(6084)=phi(3922)=1872.
- main : Hdeep -> Hthirteen -> parent H2, exhaustive case split; gate gives 13^2|x via hgate 13 (by decide).
- NEW STEP Hthirteen = 13-gated residual (13|x and 13^3|x or 37|x or 53|x). Sub-branches: 13^3 (no block found -
  t393 negative), 37 (gate forces 37^2, t387 pattern), 53 (NOT a switch prime, least constrained).
- Compile: RC=0, log empty (.oma/scratch/compile_a014197_r3_t394.log), toolchain v4.33.1, ONE lean window.
- COMPILE LESSONS (recorded): (a) `by decide` on Nat.totient 6084/3922 = maxRecDepth blowup -> prove phi via
  totient_mul + totient_prime_pow chains + final norm_num/rfl (R2's phi1764 pattern); (b) `by decide` on
  (36:ℕ) ∣ 1806^2 TIMED OUT even though 36 ∣ 1806^2 is true with witness 90601 -> use ⟨90601, by norm_num⟩;
  (c) omega TIMED OUT (whnf, 200k hb) in the m=0 contradiction blocks -> replaced with
  rw [hx36] at hx; exact Nat.lt_irrefl 0 hx. Suspect omega chokes on context; avoid it there.
- PR: branch red-a014197-r1h2r1h2r3-t394 off upstream/main, single file. First push hit GitHub 500
  (Internal Server Error) - retry succeeded (pushes take ~10 min, partial clone is slow; use background).
- Desk: note 3468015 posted on lease 53e76595 (step oeis-a014197.R1.H2.R1.H2) + beat.
- Poll (1x): #419974 (R2), #402828 (R1) OPEN, no verdicts. NEW #436885 (R3).

NEXT (t395): (1) rewrite leaf proofs/oeis-a014197.R1.H2.R1.H2.lean to R3 wiring (stubs: Hdeep + Hthirteen
only), compile once; (2) 13^3-block or 37-world swap search (numpy sieve, cheap); (3) poll PRs once.
Files: reductions/oeis-a014197.R1.H2.R1.H2.R3.lean (KEEP - the deliverable, also in PR branch + handoff
branch), compile log (KEEP as evidence), desk note temp (DELETED already).

## t395 (2027-01-02) - leaf rewired to R3; stubs now EXACTLY the open problem
- DONE (1): leaf proofs/oeis-a014197.R1.H2.R1.H2.lean rewritten 219 -> 54 lines. Imports
  OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R3; OMA.solution := R3.main deep_world thirteen_world.
  All t387 910224-swap machinery (gated_decomp/partner_127_173/gated_partner) retired from the leaf.
  Stubs deep_world/thirteen_world are literally R3's Hdeep/Hthirteen statements. NOT submittable yet.
- Build: `lake build OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R3` in /c/fc/formal-conjectures (9.2s,
  cache warm, exit 0). Then `lake env lean <leaf>`: RC=0, ONLY 2 intentional sorry warnings (deep_world,
  thirteen_world) + benign dupNamespace linter note. Log: .oma/scratch/compile_a014197_leaf_t395.log.
  Lesson: to compile a leaf that imports a reduction module, the module must be STAGED at
  /c/fc/formal-conjectures/OMAReductions/<module>.lean AND `lake build`ed there once (olean), then the
  leaf compiles in seconds. Staged R3 file already present (CRLF diff only, content identical).
- Desk: note 3468149 posted on lease 53e76595 + beat ok (under 12-note cap).
- PR poll: #436885 (R3) open from t394; no other submissions from us pending.
- ONE lean window used all turn (build 9s + leaf compile 13s). CPU untouched otherwise.
NEXT (t396): (1) cheap numpy swap-block search for the 37-world (gate forces 37^2|x; look for
  phi-equal block B with 37^2*block <-> alt, cofactor-coprime, respecting 1806^2|x and 8-never);
  (2) probe 53-branch: 53 is not a switch prime so 53^1 allowed - check if small 53-swaps exist
  (phi(53)=52=4*13: 4*13 block vs 53 needs coprimality with 13^2|x... likely blocked; document);
  (3) poll PRs once (#436885, plus old #419974/#402828).
Files: leaf (KEEP - deliverable-in-progress), compile_a014197_leaf_t395.log (KEEP as evidence),
desk-note temp (DELETED already).

## Turn 396 (2027-01-02T08:45Z) - R4: SWAP-3/4 (169<->157, 2197<->2029) crush the whole 13-world to ONE bare residual
Continuation of t395's plan (37-world search + 53 probe). Both searches ran (Python only,
zero Lean cost for the discovery) and BOTH forced worlds came back empty - but the
exhaustive framing found the real weapon.

NEGATIVE RESULTS (banked, exhaustive - not sieve luck):
- Uniform unitary block swaps: for EACH forced world {2^2,3^2,7^2,43^2}+{13^3}, +{13^2,37^2},
  +{13^2,53}: all 63x63 unitary (B,B') pairs checked; supp(B') subset of supp(B) is forced
  (x's free cofactor is adversary-chosen), so this is a COMPLETE classification:
  ZERO phi-equal pairs exist. No uniform block swap in any Hthirteen sub-world.
- q = phi(world)+1 composite: 13^3-world 1845934273; 37-world 189137265409; 53-world 7383737089;
  also 37^k (k=2..5), 53^k (k=2..6), 7^3, 7^4, 3^4, 13^4 (26365=5*5273), 13^6..13^10.
- 13^4 wall is REAL for this method (phi(13^4)=26364: no alternative block - 13^3*q needs
  q=14; 13^2*q*r needs (q-1)(r-1)=169 with q=r=14).

POSITIVE (the headline): general SWAP PRIME pattern - B unitary in x (x = B*C, coprime),
q prime, q - 1 = phi(B), q never | C  =>  y = q*C is a partner (phi(y) = phi(B)phi(C) = phi(x)).
Fires on:
- SWAP-3: B = 169, phi = 156, q = 157 prime. Closes EVERY x with 13^2 || x unless 157 | x.
- SWAP-4: B = 2197, phi = 2028, q = 2029 prime. Closes EVERY x with 13^3 || x unless 2029 | x.
Python pre-check: 20000/20000 random worlds, every swap case verified phi(y)=phi(x), y != x.

CONSEQUENCE (R4, kernel-verified): Hthirteen's 37/53 branch structure is UNNEEDED - the
13-world (13|x + gate => 13^2|x) case-splits on v_13 in {2, 3, >=4} and only the residual
survives. NEW single bare residual (no 1806^2, no 8-never, no gate, no branches):
  HthirteenDeep: forall x > 0, (157 | x or 2029 | x or 13^4 | x) => partner.
File: reductions/oeis-a014197.R1.H2.R1.H2.R4.lean (185 lines): swap_prime_partner (general),
swap169_partner, swap2197_partner, HthirteenDeep, thirteen_of_deep (HthirteenDeep ->
R3.Hthirteen), main (Hdeep -> HthirteenDeep -> parent H2, via R3.main). RC=0, ZERO sorry
(log .oma/scratch/compile_a014197_r4_t396.log; only warning = replayed upstream S_oeis_a014197).
Leaf proofs/oeis-a014197.R1.H2.R1.H2.lean rewired (63 lines): stubs now deep_world (Hdeep)
+ thirteen_deep_world (bare HthirteenDeep); lake env lean RC=0, exactly the 2 intentional
sorry warnings + benign dupNamespace (log compile_a014197_leaf_t396.log).

COMPILE ERRORS/LESSONS (r1: 3 errors, 2 rounds to RC=0):
- (a) `rw [phi169]` on goal `157 - 1 = Nat.totient 169` CLOSES it (rw's rfl postproc reduces
  the literal subtraction) - a trailing `; norm_num` then dies "No goals to be solved".
  When rewriting a phi-value into a goal with literal arithmetic, do NOT append norm_num.
- (b) `rw [hz, mul_zero] at hx` failed: hx : 0 < x does not syntactically contain C -
  route through the equation hxC first (`rw [hz, mul_zero] at hxC; rw [hxC] at hx`).
- (c) to convert a hypothesis's shape (¬13^3|x -> ¬2197|x) use `rw [e2] at h13cu`, NOT
  `rw [e2]` on a False goal.
- edit_file relative paths land under sandbox/ - use absolute paths for repo files.

DESK: note 3468709 posted on lease 53e76595 + beat ok (role lead, under 12-note cap).
PRs (polled 1x): NEW R4 PR = https://github.com/lefttosolve2/open-math-agents/pull/437146
(branch red-a014197-r1h2r1h2r4-t396, base main, cross-fork head). #436885 (R3), #419974 (R2),
#402828 (R1) all OPEN, no verdicts.
LESSON (GitHub): the R3/R2/R1 branches exist ONLY in the El-Mallakh fork - upstream lefttosolve2
has no red-a014197-* branches, so a stacked base is impossible; PRs must be base=main with
head given as "El-Mallakh:<branch>" (plain --head <branch> + --repo lefttosolve2 fails with
"Head sha can't be blank / Head ref must be a branch"). The R4 PR diff vs main therefore
includes the R3 file (byte-identical to #436885); body says to merge #436885 first.

NEXT (t397): (1) Hdeep chips (cheap, same pattern): phi(27)=18, q=19 prime -> 27-branch
    closes unless 19|x; 19 is a SWITCH PRIME so gate then forces 361|x - structured
    residual; phi(3^5): q=163 prime (also switch prime); phi(3^6)=487, phi(3^7)=1459 prime;
    7-world: 343 dead (295 composite), 7^5: q=14407 prime. 3^4 wall (55=5*11, check alts).
    (2) HthirteenDeep side: 157|x sub-world - any swap? (B=157: phi=156, q=157 trivial;
    B=157*169: phi=24336, q=24337 prime? check). (3) poll PRs once.
Files: reductions/...R4.lean (KEEP - deliverable + PR), leaf (KEEP), both t396 logs (KEEP),
staged copy /c/fc/formal-conjectures/OMAReductions/R_...R4.lean (build artifact, KEEP).

## Turn 397 (2027-01-02T09:20Z) - R5: SWAP-5 (26533 <-> 24337) shrinks the 157-world to two tiny residual disjuncts
Continued the t396 queue (Hdeep chips + HthirteenDeep side probes). All discovery in Python
(zero Lean cost); ONE Lean window used (R5 build 8.3s + leaf compile 13s, sequential).

POSITIVE (kernel-verified in R5): SWAP-5: B = 157*169 = 26533, phi(B) = 156*156 = 24336,
q = 24337 PRIME. Closes EVERY x with 13^2 || x, 157 | x, 157^2 never | x unless 24337 | x.
File reductions/oeis-a014197.R1.H2.R1.H2.R5.lean (155 lines, imports R4 for
swap_prime_partner/phi169/swap169_partner/swap2197_partner): phi26533, swap5_partner,
HthirteenDeep2 (def), thirteen5_of_deep (HthirteenDeep2 -> R3.Hthirteen, full v13/v157
case tree), main (Hdeep -> HthirteenDeep2 -> R1.H2). BUILD RC=0 FIRST TRY, zero sorry
(log .oma/scratch/compile_a014197_r5_t397.log). NEW RESIDUAL (bare, 4 disjuncts):
  HthirteenDeep2: forall x > 0, (13^4 | x) or (2029 | x and 13^3 | x) or (24337 | x)
    or (157^2 | x) -> partner.
Honest framing banked: HthirteenDeep2 does NOT imply / is NOT implied by R4's
HthirteenDeep (24337-world is disjoint from 157-world) - it is strictly SMALLER in search
space, every unitary swap family at 157/169/2029/24337 searched.

NEGATIVE RESULTS (banked, exhaustive probes):
* phi(157^2) = 24492: ONLY n with phi(n) = 24492 are {157^2, 2*157^2}. 1806^2 | x + 8-never
  force v_2(x) = 2 -> every cofactor even -> unitary B must be odd; the only odd candidate
  IS B. WALL - 157^2 | x is an honest residual.
* SWAP-5 family a=2,3: q = phi(157^a*169)+1 = 3820753 / 599858065 composite - dead.
* 2029-wall: phi(2029*2197) = 4112784 = 2^4*3^2*13^4, q = 4112785 = 5*822557. No alt block.
* 24337-world swap-dead: 37 candidates n with phi(n) = 24336 exist (incl. 26533 - the formal
  partner of prime 24337), but wire contexts always have 2^2*13^2 in the adversary-chosen
  cofactor C, so Coprime B' C fails for all 37 - t396's "adversary picks the free cofactor"
  wall again.
* Hdeep 343-world swap-DEAD (banked for t398 planning): phi(343) = 294 -> only {343, 686};
  phi(2401) = 2058 -> only {2401, 4802}; both = 2*block, killed by v_2(x) = 2 parity.
* Hdeep 27-branch chip (t398 candidate): phi(27) = 18, q = 19 prime -> 27|x with 19 never |x
  closes via SWAP-19 (B=27 unitary needs only 3-integrality; 19 | C iff 19 | x). Would
  restate Hdeep's residual as (27 and 19) | x or 343 | x. phi(3^5)->163, phi(3^6)->487,
  phi(3^7)->1459 all prime (Hdeep is BARE - no gate - so 163 as switch prime is a non-issue
  inside a bare residual).

LEAF rewired: proofs/oeis-a014197.R1.H2.R1.H2.lean -> imports R5, stubs = deep_world
(unchanged) + thirteen_deep2_world (new 4-disjunct statement). lake env lean RC=0, exactly
2 intentional sorry warnings (lines 53, 62) + benign dupNamespace (log
compile_a014197_leaf_t397.log). Zero error rounds this turn.

NEXT (t398): (1) R6 with SWAP-19 chip (27|x, 19-never|x -> partner) restating Hdeep to
(27 and 19)|x or 343|x - small wire, reuses pattern; then (2) the 3^k ladder chips
(3^5->163, 3^6->487, 3^7->1459) can crush v_3 >= 5 fully EXCEPT powers of 163/487/1459 -
but each new q spawns a new tiny world; decide whether to chain or park; (3) 343-world is
parity-dead - the only hope there is a NON-uniform argument or the 8-never/1806^2 structure;
(4) poll PRs once.

Files: reductions/...R5.lean (KEEP - deliverable + PR), leaf (KEEP), compile_a014197_r5_t397.log
+ compile_a014197_leaf_t397.log (KEEP as evidence), t397_chips.py probes are inline heredocs
(no file), staged copy /c/fc/formal-conjectures/OMAReductions/R_...R5.lean (build artifact,
KEEP for leaf compiles).

## Turn 398 (2027-01-02T11:05Z) - R6: SWAP-19 + first UNITARY phi-twin swaps (489, 9237) shrink Hdeep to 4 disjuncts
Continued the t397 queue. All discovery in Python (exhaustive inverse-totient
enumeration, zero Lean cost); ONE Lean window used (R6 build 2 rounds + olean
+ leaf compile, sequential).

NEW TECHNIQUE (t398, banked): UNITARY PHI-TWIN SWAP - generalize swap_prime_partner
from "q prime with q-1 = phi(B)" to ANY B' != B with phi(B') = phi(B), Coprime B' C.
Kernel-lemma: R6's swap_general (handles the B'=0 edge via Nat.totient_zero +
Nat.totient_eq_zero). This unlocks composite phi-twins like 489 = 3*163.

POSITIVE (kernel-verified in R6, RC=0, zero sorry, 1 error round):
* SWAP-19 (prime pattern): phi(27) = 18, q = 19 prime. Closes v_3(x) = 3 +
  19-never|x. swap19_partner.
* SWAP-489 (unitary): B = 513 = 27*19, phi = 324; 489 = 3*163 is the ONLY
  usable odd phi-twin (phi^-1(324) odd = {489, 513, 567}; 567 = 7*81 blocked
  by 7|C in the 1806^2 wire). Closes v_3 = 3, v_19 = 1, 163-never|x.
  swap489_partner.
* SWAP-9237 (unitary, BANKED TOOL not wired): B = 9747 = 27*361, phi = 6156;
  9237 = 3*3079 (3079 prime) is the ONLY usable odd phi-twin. Closes
  v_3 = 3, v_19 = 2, 3079-never|x. swap9237_partner. R7 can split the
  (27 and 361) disjunct with it.
File reductions/oeis-a014197.R1.H2.R1.H2.R6.lean (312 lines, imports R5):
phi27/phi489/phi513/phi361/phi9747/phi9237, swap_general, swap19_partner,
swap489_partner, swap9237_partner, Hdeep2 (def), deep6_of_Hdeep2
(Hdeep2 -> R3.Hdeep, full v3/v19 case tree), main6
(Hdeep2 -> HthirteenDeep2 -> R5.main -> parent H2).
NEW RESIDUAL (bare, 4 disjuncts):
  Hdeep2: forall x > 0, (81 | x) or (27 and 19 and 163) | x
    or (27 and 361) | x or (343 | x) -> partner.
Honest framing: Hdeep2 replaces R3's Hdeep STRICTLY (deep6_of_Hdeep2 is the
wire); the 3^k ladder (3^5->163, 3^6->487, 3^7->1459) is BLOCKED at its base
by the 81-wall and cannot be chained from Hdeep - noted in the R6 header.

NEGATIVE RESULTS (banked, exhaustive inverse-totient enumeration):
* phi^-1(18) = {19, 27, 38, 54} - 38/54 even, parity-dead (v_2(x) = 2).
  SWAP-19 is the ONLY move in the v_3=3, 19-never world.
* 81-WALL: phi^-1(54) = {81, 162} only -> v_3 >= 4 world parity-dead, honest
  residual. (t396's "3^4 wall" now has the complete preimage proof.)
* 343-WALL reconfirmed: phi^-1(294) = {343, 686}, 686 even -> parity-dead.
* phi^-1(6156) odd = {9237, 9747} - exactly one usable move (SWAP-9237).
* v_19 >= 3 world (B = 27*19^k, k >= 3): NOT covered by swap9237 (unitarity
  fails); phi^-1(123444) probe exceeded CPU budget (background job, no result
  this turn) - parked t399. Hdeep2's (27 and 361) disjunct covers coarsely.
* Python lesson: recursive inv_phi DFS blows the recursion limit at prime
  index ~1000 (depth = prime index); use an in-frame prime loop / explicit
  stack. max_n = 1e6 is exhaustive for phi-targets <= ~1e5 (n/phi(n) bound).

COMPILE ERRORS/LESSONS (R6 r1: 1 error, 2 rounds to RC=0):
- (a) B' = 0 edge in swap_general: hphi : totient B = totient 0 - rewrite
  ORDER matters: `rw [hz, Nat.totient_zero] at hphi` FIRST (turns RHS into
  0), THEN `rw [Nat.totient_eq_zero] at hphi`. The iff totient_eq_zero does
  not match `B.totient = Nat.totient 0` directly. LESSON: Nat.totient_eq_zero
  rewrites `phi n = 0`, never `phi n = phi m` shapes.
- (b) Leaf compile needs the R6 OLEAN in the lake build lib:
  `lake env lean -o ".lake/build/lib/lean/OMAReductions/R_..._R6.olean"
  "C:\fc\...\OMAReductions\R_..._R6.lean"` BEFORE compiling the leaf
  (t397's R5 olean was already there; fresh R6 modules are not auto-built by
  `lake env lean` of the leaf). LESSON: always -o-stage new reduction modules.

LEAF rewired: proofs/oeis-a014197.R1.H2.R1.H2.lean -> imports R6, stubs =
deep2_world (NEW 4-disjunct Hdeep2 statement, line 63) + thirteen_deep2_world
(unchanged, line 72); solution line now R6.main6. lake env lean RC=0, exactly
2 intentional sorry warnings + benign dupNamespace (log compile_a014197_leaf_t398.log).

NEXT (t399): (1) wire swap9237_partner: split Hdeep2's (27 and 361) disjunct
into (27 and 361 and ¬19^3 and ¬3079)... i.e. residual becomes
(27∧361∧3079) | x or 19^3 | x - uses the banked tool, small wire.
(2) probe phi^-1(123444) (v_19 >= 3 wall) with the fixed in-frame-loop DFS -
decide 19^3 disjunct shrinkage or park. (3) probe the 163-world
(B = 513*163 = 83619, phi = 52488) and 3079-world (B = 3079, phi = 3078)
for phi-twins. (4) 81-world and 343-world: only non-uniform arguments remain
- consider attacking via the 1806^2/8-never structure or park as honest
residuals. (5) poll PRs once.

Files: reductions/...R6.lean (KEEP - deliverable + PR), leaf (KEEP),
compile_a014197_r6_t398.log + compile_a014197_leaf_t398.log (KEEP as
evidence), staged copies /c/fc/formal-conjectures/OMAReductions/R_...R6.lean
+ its .lake olean (build artifacts, KEEP for leaf compiles).

## Turn 399 (2027-01-02) - R7: SWAP-52489 (NEW unitary twin) + SWAP-9237 wired; Hdeep2 -> Hdeep3; v_19>=3 and 3079 worlds PROVEN swap-dead

Problem: oeis-a014197.R1.H2.R1.H2 (Carmichael gated world), lease
53e76595-9e6f-4850-b0d2-761c6ec2a91f. One Lean window, sequential compiles.

NEW KERNEL TOOL (reductions/oeis-a014197.R1.H2.R1.H2.R7.lean, 207 lines,
RC=0 zero sorry, 3 rounds):
* phi83619 : totient 83619 = 52488 (83619 = 27*19*163, multiplicative).
* prime52489 : Nat.Prime 52489 := by norm_num (5-digit primality: norm_num
  handles it fine, no recursion issue).
* phi52489 : totient 52489 = 52488 (totient_prime; 52489-1 reduces by rfl).
* swap52489_partner: v_3 = 3, v_19 = 1, 163 | x, 163^2 never | x,
  52489 never | x -> partner y = 52489 * (x/83619) via swap_general with
  the unitary twin. Hypothesis set mirrors swap9237_partner's shape.
* Hdeep3 (def, bare 4-disjunct):
    81 | x
      or (27 and 19 and 163 and (163^2 or 52489)) | x
      or (27 and 361 and (19^3 or 3079)) | x
      or 343 | x
* deep7_of_Hdeep3 : Hdeep3 -> R6.Hdeep2 (wire; case spine on Hdeep2's
  4-way hypothesis, each branch feeds Hdeep3 a valid premise or closes
  with swap9237_partner / swap52489_partner).
* main7 : Hdeep3 -> R5.HthirteenDeep2 -> parent H2 (via R6.main6).

T399 NEGATIVE RESULTS (Python, exhaustive inv-phi; corrected DFS):
* v_19 >= 3 world (B = 27*19^3 = 185193, phi = 116964):
  phi^-1(116964) = {185193, 370386} ONLY -> NO odd twin -> the
  (27 and 361 and 19^3) disjunct is swap-dead at its base. HONEST.
* 3079-prime world: phi^-1(3078) = {3079, 6158} -> no odd twin ->
  the (3079) piece is swap-dead at the prime level. HONEST.
* 163-world phi^-1(52488): 41 solutions, 17 odd. 52489 (PRIME) wired.
  Other odd twins banked for t400 gated splits: 19*2917, 3^3*2917,
  3*19*1459, 3^2*7*1459, 3^4*7*163, 3^6*7*19, 109*487, 37*1459, ...
* t398's "123444" target was BOGUS (phi^-1(123444) = {} - not a totient
  of anything). Correct v_19>=3 target is 116964. Retire 123444.
* v_19 = 4 world (phi(27*19^4) = 2222316): odd twins EXIST (2222317
  prime, 7*370387, 3^2*370387) but NO wiring available: the residual
  disjunct covers all v_19 >= 3 at once and the v_19 = 3 base is
  swap-dead. Parked.
* 52489-corner (B = 83619*52489, phi = 52488^2 = 2754990144): HUNDREDS
  of odd twins (recon). In that corner world 3, 19, 163, 52489 are all
  automatically non-dividing the cofactor (gcd(B2, C) = 1), so twins
  whose non-automatic gate set is minimal are the t400 targets, e.g.
  3^3*3889*39367 (gates: 3889, 39367 only). Re-run t399_probe.py with
  the corner target to regenerate the list.

PYTHON/DFS LESSONS (t399_probe.py, in .oma/scratch - committed):
* The inv-phi DFS had TWO bugs, both fixed: (1) t398's recursive DFS hit
  the recursion limit at prime index ~1000 -> explicit stack; (2) NEW:
  the skip-branch push was INSIDE the `while t_rem % (p-1) == 0` loop,
  so a prime whose (p-1) does not divide t_rem killed the whole branch
  (symptom: phi^-1(6156) = [] instead of {9237, 9747, ...}). Skip push
  must be OUTSIDE the loop. LESSON: after any DFS rewrite, sanity-check
  against known anchors FIRST: inv_phi(18) = {19,27,38,54},
  inv_phi(6156) odd subset = {9237, 9747} (t398 banked).
* Candidate primes for phi(n) = t are exactly p with (p-1) | t; build
  from the FULL divisor list (t399 first run built it from {1} - caught
  because phi^-1 returned 0 solutions for a target with a known solution).

COMPILE ERRORS/LESSONS (R7, 3 rounds to RC=0):
- r1: `intro x hx hd h8 h` on deep7_of_Hdeep3 - introN failed, no
  binders left. LESSON: Hdeep2 is BARE (3 binders: x, hx, 4-way hyp).
  deep6's 5-intro spine belongs to R3.Hdeep's shape (extra 1806^2 /
  8-never binders); do not copy spines across wire directions.
- r2: h27 : 81 | x vs expected 27 | x - the wire DIRECTION was inverted:
  deep6 maps Hdeep2-hyp -> R3.Hdeep-goal; deep7 maps Hdeep3-hyp ->
  Hdeep2-goal, so the rcases must split Hdeep2's FOUR-way hypothesis
  (h81 | hA | hB | h343) and each branch feeds Hdeep3 OR closes with a
  swap lemma. LESSON: when reversing a wire direction, re-derive the
  spine from the hypothesis shape, never mirror the old proof.
- r3: RC=0, empty log (compile_a014197_r7_t399.log).

LEAF rewired: proofs/oeis-a014197.R1.H2.R1.H2.lean -> imports R7, stub
deep3_world (Hdeep3 statement, sorry line 75) + thirteen_deep2_world
(unchanged, sorry line 86), solution line 91 = R7.main7. lake env lean
RC=0, exactly 2 intentional sorry warnings + benign dupNamespace
(compile_a014197_leaf_t399.log) - matches t398 baseline profile.

## Turn 400 (2027-01-02) - R8: SWAP-163sq kills the 163^2 corner's main region; 52489-corner PROVEN swap-blocked (2-exponent obstruction); 157^2 world parity-dead

PROBES (.oma/scratch/t400_probe.py, re-runnable, anchors pass):
* 163^2 corner phi^-1(8555544): 35 solutions, 14 odd twins of
  13629897 = 27*19*163^2. THE KILL: 15064623 = 3^4*7*163^2 is an odd
  phi-twin whose primes {3,7,163} are ALL controlled in the world
  [27|x, 81-never, 19|x, 361-never, 163^2|x, 163^3-never, 7-never]
  (7-never|x forces 7-never|C because 7 never divides 13629897).
  Core unitary twin: phi(513) = phi(27*19) = 324 = phi(567) = phi(81*7).
* 52489 corner phi^-1(2754990144): 706 solutions, 234 odd, min gate 1
  (e.g. 3^9*5*52489). STRUCTURAL BLOCK at exact multiplicity: a twin
  with primes only in the controlled set {3,19,163,52489} forces
  b=c=d=1 (no 19/163/52489 in target 2^6*3^16) and then the 2-exponent
  is 7 (four odd-prime phi contributions + 52488 = 2^3*3^8) vs target 6;
  dropping 52489 gives 4 vs 6; adding 2 un-gates. Corner stays residual.
* 163^3 world phi^-1(1394553672): 20 odd twins; the ONLY one with primes
  in {3,19,163} is the trivial self 2221673211. Residual confirmed.
* HthirteenDeep2 worlds (notes for t401): 157^2 parity-DEAD
  (phi^-1(24492) has ZERO odd twins); 13^4 has 1 odd twin 39549 = 3*13183
  (gates {3,13183}); 2029*13^3 has 11 odd twins, min-gate {157} via
  4484077 = 157*13^4 (phi(157*13^4) = 156*26364 = 4112784 =
  phi(2029*13^3) - a NEW unitary pair, but 157 is not controlled in
  that world); 24337 has 14 odd twins, min-gate 2 (36513 = 3^2*4057 etc).
* phi(13^4) = 26364 CONFIRMED != 26406 = phi(163^2): no cross-use with
  the 13-world. Banked twin: 163^2 <-> 26407 (prime), phi = 26406.

R8 (reductions/oeis-a014197.R1.H2.R1.H2.R8.lean, 221 lines, RC=0, zero
sorry, 2 rounds; final log compile_a014197_r8_t400.log):
* phi163sq / phi13629897 / phi15064623 (8555544 both sides),
  swap163sq_partner (world 27^exact 19^exact 163^2 163^3-never 7-never ->
  y = 15064623 * (x/13629897) via swap_general),
  Hdeep4 (SIX disjuncts: 81 | 163^3-world | 163^2-and-7-world |
  52489-corner | 27^361^(19^3 or 3079) | 343),
  deep8_of_Hdeep4 (Hdeep4 -> Hdeep3; the killed region closes with
  swap163sq_partner; the 361 branch reuses banked swap9237_partner),
  main8 : Hdeep4 -> HthirteenDeep2 -> H2 via main6 . deep7_of_Hdeep3.
* Compile round 1 error class: "No goals to be solved" at a trailing
  norm_num after a rw chain whose last show-block ended in norm_num -
  the rw's auto-rfl already closed 54*6*26406 = 8555544. LESSON: after
  any rw [... show X = n from by ...] chain, do NOT append a closing
  tactic for the arithmetic - check whether rw discharged it.
* Mathlib patterns probed first (tmp probe RC=0, then deleted):
  Nat.totient_prime_pow needs (hp)(k != 0); .pow_left/.pow_right on a
  Coprime term must go through a typed have when the expected type would
  otherwise make elaboration pick the wrong implicit (the bare
  (h).pow_left 2 under .symm failed r1-style; explicit have works).

LEAF rewired (proofs/oeis-a014197.R1.H2.R1.H2.lean, 94 -> 107 lines):
imports R8; stub deep3_world REPLACED by deep4_world (Hdeep4 statement,
sorry line 93) + thirteen_deep2_world (unchanged, sorry line 99);
solution = R8.main8 deep4_world thirteen_deep2_world. RC=0, exactly 2
intentional sorry warnings + benign dupNamespace - matches baseline
(compile_a014197_leaf_t400.log). NOTE: olean must be emitted with
`lake env lean -o .lake/build/lib/lean/OMAReductions/<mod>.olean <file>`
before the leaf can import it (plain lake env lean does not write oleans).

NEXT (t401): (1) 2029*13^3 world: the pair 4484077 = 157*13^4 <->
2029*13^3 (phi = 4112784) is gated by 157 only - look for a world
restatement where 157 is controlled (e.g. a disjunct with 157-never or
157-exact), or find a second twin of 4112784 with primes in {2029,13};
(2) 13^4 world twin 39549 = 3*13183 gates {3,13183} - both uncontrolled;
(3) 24337 world: 14 odd twins all min-gate 2 - likely blocked;
(4) Hdeep4's 163^3/163^2-and-7/52489 residuals: non-uniform arguments or
park; (5) poll PRs once.

FILES: reductions/...R8.lean (KEEP - deliverable + PR), leaf (KEEP),
compile_a014197_r8_t400_r1.log + compile_a014197_r8_t400.log +
compile_a014197_leaf_t400.log (KEEP - evidence), .oma/scratch/
t400_probe.py (KEEP - probes, re-runnable).


## Turn 401 (2027-01-02) - R9: the 2029-world closes THREE of four sub-cases; two NEW unitary twins (13*342733 and 13^4*24337*342733); residual HthirteenDeep3

PROBES (.oma/scratch/t401_probe.py, re-runnable, anchors + all twin claims
assert in-script):
* TWIN 1 (banked t400, kernelized): phi(157*13^4) = phi(2029*13^3) = 4112784.
* TWIN 2 (NEW): phi(13*342733) = phi(2029*13^3) = 4112784. Core:
  12*342732 = 2028^2 (342732 = 2^2*3*13^4; 342733 prime).
* TWIN 3 (NEW): phi(13^4*24337*342733) = phi(2029*13^3*157*342733) =
  219894898998528. Core twin: phi(2029*13^3*157) = phi(13^4*24337) =
  641594304 (2028*2028*156 = 26364*24336; 26364 = phi(13^4), 24336 =
  phi(24337)); lifted by common factor 342733.
* 2029-world (2029 | x, 13^3 | x): the ONLY gate-1 odd twins of 4112784 are
  157*13^4 and 13*342733 - both kernelized. Case tree (13^4 | x routes to
  HthirteenDeep2 disjunct 1, so 13^3 is exact inside):
  157-never -> CLOSE (TWIN 1); 157|x, 342733-never -> CLOSE (TWIN 2);
  157|x, 342733|x, 157^2-never, 342733^2-never, 24337-never -> CLOSE
  (TWIN 3); everything else -> HthirteenDeep3 residual.
* 2029-EXACT requirement: the three swaps need 2029 || x (else 2029 | C
  breaks gcd(B, C) = 1). 2029^2 | x is a NEW residual disjunct. Banked
  t402 lead: 3*7*13^4*2029^2 <-> 2029^2*13^3*157 (phi = 1301794842816;
  gates {3, 7} + the twin carries 13^4 while the world has 13^3-exact -
  needs a world restatement or the 13^4 route).
* RESIDUAL (2029 || x, 13^3 || x, 157 | x, 342733 | x): ZERO odd twins of
  phi(2029*13^3*157*342733) with primes in {13, 2029, 157, 342733} -
  swap-blocked at the unitary level (checked at every multiplicity variant:
  2029^2, 13^4, 157^2, 342733^2 worlds all zero). With 24337 | x added,
  min-gate twin is 13^6*1201064537089 (gate = huge prime) - the
  forced-gate chase continues; the 1873 lead (13^5*1873*24337 <->
  2029*13^3*157*24337) belongs to the 24337-world WITHOUT 342733.

R9 (reductions/oeis-a014197.R1.H2.R1.H2.R9.lean, 408 lines, RC=0 zero
sorry zero warnings, 4 rounds; logs compile_a014197_r9_t401_r1/r2/r3.log +
final compile_a014197_r9_t401.log):
* phi lemmas: phi13/phi13cu/phi13qu/phi2029/phi157/phi24337/phi342733 +
  the seven composite phi identities (phi2029_13cu, phi157_13qu,
  phi13_342733, phi2029_13cu_157, phi13qu_24337, phi2029_13cu_157_342733,
  phi13qu_24337_342733).
* swap157cu_partner / swap342733_partner / swap24337_partner (the last with
  157-exact + 342733-exact hypotheses - NON-exact cases route to the
  residual, they cannot satisfy gcd(B, C) = 1).
* HthirteenDeep3: FIVE disjuncts (2029^2 | x NEW; 13^4; 24337; 157^2;
  and the (2029 || x, 13^3 || x, 157 | x, 342733 | x) corner - NO 24337 | x
  requirement, so the 157^2 / 342733^2 / 24337 sub-cases all land there).
* thirteen6_of_deep3 (HthirteenDeep3 -> R5.HthirteenDeep2, the by_cases
  chain) + main9 (HthirteenDeep3 -> R3.Hdeep -> H2 via R5.main).
* r1 error classes (7): (a) trailing norm_num after auto-rfl-closing rw
  chains - t400 LESSON RE-CONFIRMED, 5 sites; (b) phi13 unknown - R3's
  lemma is NOT in scope through the R8/R7/R6 opens, added local copy;
  (c) Coprime.mul_right vs mul_left direction (goal Coprime (a*b) c needs
  mul_left : Coprime a c -> Coprime b c -> Coprime (a*b) c); (d) broken
  docstring from a python string-splice swallowed the lemma name
  ("/-- TWIN 3 full:phi2029..." - splice lesson: verify the seam).
* r2 error class: DIVISIBILITY WITNESS ARITHMETIC - x = 2029*13^3*C with
  C = 13*u gives x = 2029*13^4*u, witness 2029*u (I wrote 2029*13^2*u);
  same class x3 more (2029^2 witness needs the FULL cofactor 13^3*157*
  342733; 342733^2 witness must NOT contain 342733; 157^2 witness must
  contain 342733 not 157). LESSON: witness = x / (modulus * u), compute
  the quotient symbolically BEFORE writing it.
* r3: main9 argument order (R5.main takes Hdeep FIRST, HthirteenDeep2
  second - mirrored from R6.main6's order by mistake).
* Axiom check: all 5 new top decls = [propext, Classical.choice, Quot.sound].

LEAF rewired (proofs/oeis-a014197.R1.H2.R1.H2.lean, 107 -> 128 lines):
imports R9; thirteen_deep2_world REPLACED by thirteen_deep3_world (five
disjuncts, sorry line 122); deep4_world unchanged (sorry line 108);
solution = R8.main8 deep4_world (R9.thirteen6_of_deep3 thirteen_deep3_
world). RC=0, exactly 2 intentional sorry warnings + benign dupNamespace
- matches baseline (compile_a014197_leaf_t401.log). Olean emitted with
`lake env lean -o .lake/build/lib/lean/OMAReductions/<mod>.olean <file>`.

NEXT (t402): (1) 2029^2 | x world: banked twin 3*7*13^4*2029^2 needs
3-never + 7-never + a 13^4-in-twin vs 13^3-exact-world fix (route the
13^4 part through disjunct 1?); (2) the 24337-world (HthirteenDeep3
disjunct 3): 1873 gate-chase twin 13^5*1873*24337 <-> 2029*13^3*157*24337
- check whether 24337-world wire context can control 1873; (3) the
(157 | x, 342733 | x) corner residual: min-gate twin gate is the huge
prime 1201064537089 - likely park as honest residual; (4) Hdeep4's
163^3 / 163^2-and-7 / 52489 residuals unchanged; (5) poll PRs once.

FILES: reductions/...R9.lean (KEEP - deliverable + PR), leaf (KEEP),
compile_a014197_r9_t401_r1/r2/r3.log + compile_a014197_r9_t401.log +
compile_a014197_leaf_t401.log (KEEP - evidence), .oma/scratch/
t401_probe.py (KEEP - probes, re-runnable), staged
/c/fc/formal-conjectures/OMAReductions/R_...R9.lean + its olean (build
artifacts, KEEP for leaf compiles).

## Turn 402 (2027-01-02) - R10: SWAP-1873 closes the 1873-never slice; 1873|x worlds proven chase-blocked

Problem: oeis-a014197.R1.H2.R1.H2 (Carmichael partner worlds). Lease
53e76595-9e6f-4850-b0d2-761c6ec2a91f (8 pts). Desk checked: not solved
elsewhere.

PROBES (.oma/scratch/t402_probe.py, re-runnable, ALL PASS):
* DFS ACCUMULATION BUG FOUND AND FIXED: the t402 controlled-set DFS
  first passed `cur` instead of `n * cur` in the higher-power branch -
  it "found" e=2/e=3 twins that were bogus (phi mismatch by a factor
  13). Sanity assert phi(27)=18 catches the class. LESSON: any DFS
  that accumulates a witness must be sanity-checked against a known
  small case BEFORE trusting negative results.
* After the fix: ZERO controlled twins for B4*1873^e (e=1..4, B4 =
  2029*13^3*157*342733) and B4*24337*1873^e (e=1..3).
* Full single-gate scan (every prime q with q-1 | phi(base), 233
  candidates for the e=1 world): only huge gates (min 6055575553).
  The forced-gate chase does not terminate usefully -> 1873|x is an
  honest residual.
* B4-based gate scan: gate-{1873} twins of phi(B4) are 13^5*1873*
  342733 (kernelized), 13^7*1873*2029, 13^8*157*1873 (redundant).

R10 (reductions/oeis-a014197.R1.H2.R1.H2.R10.lean, 247 lines, RC=0
zero sorry zero warnings, 2 rounds; logs compile_a014197_r10_t402_r1/
r2.log + final compile_a014197_r10_t402.log):
* NEW TWIN: phi(13^5*1873*342733) = phi(2029*13^3*157*342733) =
  219894898998528 (T = 238347423339337, B4 = 239865439891753).
* swap1873_partner: world [2029 || x, 13^3 || x, 157 || x, 342733 ||
  x, 1873 never | x] -> partner. NO 24337 hypothesis: the base
  deliberately EXCLUDES 24337 so any 24337-power of x stays in C and
  is harmless (swap_general needs only Coprime B C, Coprime T C, phi
  identity). KEY STRUCTURAL LESSON: a first B5-based draft (base with
  24337) wrongly needed Coprime (B4*24337) C - broken by 24337^2 | x.
  When the twin avoids a prime, drop that prime from the BASE.
* HthirteenDeep4: SEVEN disjuncts (2029^2; 13^4; 24337; 157^2;
  157^2-and-342733 corner; 342733^2 corner; NEW honest residual
  [2029 || x, 13^3 || x, 1873 | x]). The old bare corner's wire cases
  now split; swap24337_partner (R9) is subsumed on this branch.
* thirteen7_of_deep4 (wire to R5.HthirteenDeep2) + main10.
* r1 error classes (2): (a) `by decide` on Nat.totient 1873 hits max
  recursion depth - use Nat.totient_prime (LESSON: decide is fine for
  totient 2029 but NOT 1873; prime rule always); (b) main10 typed
  OMA.R_oeis_a014197_R1.H2 instead of OMA.R_oeis_a014197_R1_H2_R1.H2
  - error prints BOTH sides identically (namespace-prefix elision);
  LESSON: copy the exact target type from the previous reduction's
  main lemma (R9's main9 line 403).
* Axiom check: all 7 new top decls = [propext, Classical.choice,
  Quot.sound].

LEAF rewired (proofs/oeis-a014197.R1.H2.R1.H2.lean, 128 -> 149 lines):
imports R10; thirteen_deep3_world REPLACED by thirteen_deep4_world
(seven disjuncts, sorry line 142); deep4_world unchanged (sorry line
124); solution = R8.main8 deep4_world (R10.thirteen7_of_deep4
thirteen_deep4_world). RC=0, exactly 2 intentional sorry warnings +
benign dupNamespace - matches baseline (compile_a014197_leaf_t402.log
vs compile_a014197_leaf_t401.log; line shifts 100->116, 114->130,
124->144). Olean emitted with `lake env lean -o .lake/build/lib/lean/
OMAReductions/<mod>.olean <file>`.

NEXT (t403): (1) the 2029^2 world - multiplicity labyrinth (banked
twin 3*7*13^4*2029^2 needs 3-never/7-never which 1806^2|x FORBIDS;
B-absorption of 2^a*3^2*7^2*43^2 forces exact-multiplicity case trees;
probe whether any unitary twin survives the forced 3|C/7|C); (2) the
157^2 / 342733^2 corners (wire context now richer: 2029||x, 13^3||x -
probe B4-based twins with 157 in C); (3) the 1873 residual - park as
honest (chase proven non-terminating); (4) Hdeep4's 163^3/52489/
3079 residuals unchanged; (5) poll PRs once.

FILES: reductions/...R10.lean (KEEP - deliverable + PR), leaf (KEEP),
compile_a014197_r10_t402_r1/r2.log + compile_a014197_r10_t402.log +
compile_a014197_leaf_t402.log (KEEP - evidence), .oma/scratch/
t402_probe.py (KEEP - probes, re-runnable), staged
/c/fc/formal-conjectures/OMAReductions/R_...R10.lean + its olean
(build artifacts, KEEP for leaf compiles).

## Turn 403 (2027-01-02) - R11: the 2029^2-world case tree; NINE closures kernelized; 65.6% of the world grid closes

Problem: oeis-a014197.R1.H2.R1.H2 (Carmichael partner worlds). Lease
53e76595-9e6f-4850-b0d2-761c6ec2a91f (8 pts).

THE KEY STRUCTURAL REALISATION: the leaf stubs are BARE - no 1806^2,
no 8-never, no gate hypotheses inside the stub. t401's "1806^2|x
forbids 3-never/7-never" analysis does NOT apply at the stub level:
the {3,7}-gated banked twin phi(3*7*13^4) = phi(13^3*157) = 316368
is USABLE. Everything lifts by a common phi(2029^m) factor
(m = padicValNat 2029 x), so the kernels keep phi(2029^m) SYMBOLIC
and only prove the concrete core identities.

PROBES (.oma/scratch/t403_probe.py + t403_probe_v2.py, re-runnable,
ALL PASS):
* Strictly-unitary hunt (primes(T) subset primes(B)) over 17 bases
  (2029^2*13^e, *157^f, *342733^f, *24337, 2029^3, 1806-absorbed,
  the 157^2/342733^2 corners): ZERO hits - the corners are
  unitary-dead at this depth (banked for t404 deeper gates).
* Single-gate scan (v2) over B = 2029^k*13^e*157^f (k=2..4, e=0..4,
  f=0..2), gates from {2,3,7,43,1873,24337,342733}: exactly NINE
  twins, all in the wire primes: 13*157<->1873 (1872), 13^2*157
  <->24337 (24336), 13^3*157<->3*7*13^4 (316368, the banked one),
  13^4*157<->13*342733 (4112784, t401 core), 157<->13^2 (156).
  The 157^2 corner needs phi(q) = 157*156 - no small q: dead here.
* Routing simulation over the full flag grid (e=v13 in 0..3, f=v157
  in 0..1, gates 3/7/1873, v2 in {0,1,>=2}): EVERY world routes to
  one of nine closures or six residuals; 126/192 close (65.6%).
* S8 symbolic identity phi(3*2^(a-1)) = phi(2^a) (a>=2) checked
  a = 2..39.

R11 (reductions/oeis-a014197.R1.H2.R1.H2.R11.lean, 890 lines, RC=0
zero sorry ZERO WARNINGS after the haveILetI set_option; logs
compile_a014197_r11_t403_r1/r2/r3/r4.log + _final.log):
* exists_split2029: x = 2029^m * D * C, m = padicValNat 2029 x >= 2,
  2029-free C (pow_padicValNat_dvd + pow_succ_padicValNat_not_dvd).
* swap2029_world: generic lift (phi(2029^m) cancels; R6.swap_general).
* The nine closures: swap169_157 (S1), swap157_13du (S10),
  swap1873_2041 (S2), swap24337_13du157 (S3), swap37_13cu157 (S4,
  the banked twin), swap21_13 (S9), partner_double (S6, y=2x),
  partner_half (S7, y=x/2), swap3pow2 (S8, the 2-adic swap
  2^a <-> 3*2^(a-1) via padicValNat 2).
* HthirteenDeep5: TWELVE disjuncts (old six + R1-R6);
  thirteen8_of_deep5 (wire to R5.HthirteenDeep2; the 2029||x
  branches still route through R10/R9's kernelized swaps) + main11.
* r1 error classes (46): (a) swap157cu/swap342733_partner live in
  R9, NOT R10 (selective open fixed); (b) `by decide` on totient 157
  ALSO hits max recursion in this context - LESSON BANKED: prime rule
  for ALL totients, no decide; (c) coprime_iff_not_dvd direction:
  prime p needs ¬p∣n for Coprime p n (¬157∣13 passed where ¬13∣157
  expected - 3 sites); (d) Fact (Nat.Prime p) instances needed
  explicitly (haveI + set_option linter.style.haveILetI false to
  keep the zero-warning profile); (e) THE padicValNat SELF-REFERENCE
  TRAP: hxC : x = 2029^(padicValNat 2029 x) * D * C - a plain
  `rw [hxC]` rewrites the x INSIDE padicValNat on the goal's RHS,
  nesting the valuation. Fix: `conv_lhs => rw [hxC, hu]` (20 sites)
  or set-abbreviate first. LESSON: any equation whose RHS mentions
  padicValNat p x needs conv_lhs (or occurrence control).
* r2: Nat.pow_ne_zero unknown (root pow_ne_zero); inline
  `.symm.pow_right _` at swap2029_world argument positions
  mis-elaborates to a lambda - LESSON: ascribe via a named `have`
  before passing (5 sites converted).
* r3: Nat.mul_left_cancel wants 0 < a, NOT a ≠ 0 (use positivity);
  S9 witness arithmetic bug - h3C/h7C witnesses missing the 13
  factor (goal showed 39 vs 3; the t401 witness class AGAIN:
  witness = x/(modulus*u), D included).
* r4: S8 hne block ordering - rw [hb] BEFORE intro h (goal becomes
  False after intro); Nat.pow_succ already yields a^(n+1) = a^n * a
  (no trailing pow_one step).
* Axiom check: all 13 new top decls = [propext, Classical.choice,
  Quot.sound].

LEAF rewired (proofs/oeis-a014197.R1.H2.R1.H2.lean, 149 -> 181
lines): imports R11; thirteen_deep4_world REPLACED by
thirteen_deep5_world (twelve disjuncts, sorry line 151);
deep4_world unchanged (sorry line 137); solution = R8.main8
deep4_world (R11.thirteen8_of_deep5 thirteen_deep5_world). RC=0,
warning profile byte-identical to the t402 baseline (2 intentional
sorries + benign dupNamespace; normalized diff empty). Olean emitted
with `lake env lean -o .lake/build/lib/lean/OMAReductions/<mod>.olean`.

RESIDUALS R1-R6 (the 2029^2-world honest set): R1 [2029^2, 13||x,
157||x, 1873|x] (S2 gate); R2 [2029^2, 13^3||x, 157||x, 3|x or
7|x] (S4 gates); R3 [2029^2, 13 never, 157 never, 4|x, 3|x] (S8
gate); R4 [2029^2, 13|x, 157 never, 3|x] (S9/S4 dead); R5 [2029^2,
13^3||x, 157 never, 4 never] (phi^-1(2028) probe-dead: only 13^3
itself); R6 [2029^2, 13||x, 157 never, 4 never, 7|x] (S9 gate).

NEXT (t404): (1) R1-R6 gate-chase: B-absorption variants (absorb the
gate prime's power into B: e.g. B = 2029^m*13*3^b for R4/R6, probe
whether unitary twins survive; R3's 4|x*3|x corner); (2) the
157^2/342733^2 corners with the richer context (unitary-dead at
depth 1; try gate pairs / 24337-absorbed bases); (3) Hdeep4's
163^3/52489/3079 residuals unchanged; (4) poll PRs once.

FILES: reductions/...R11.lean (KEEP - deliverable + PR), leaf
(KEEP), compile_a014197_r11_t403_r1/r2/r3/r4.log +
compile_a014197_r11_t403_final.log + _final2.log +
compile_a014197_leaf_t403.log (KEEP - evidence), .oma/scratch/
t403_probe.py + t403_probe_v2.py + probe_t403.lean +
compile_probe_t403.log (KEEP - probes, re-runnable), staged
/c/fc/formal-conjectures/OMAReductions/R_...R11.lean + its olean
(build artifacts, KEEP for leaf compiles), sandbox/axcheck_t403.lean
(DELETE anytime - axiom output is banked above).

## Turn 404 (2027-01-02) - R12: the PARITY SHRINK + corner kills; stub 12 -> 10 disjuncts; R5/R6 GONE

Problem: oeis-a014197.R1.H2.R1.H2 (Carmichael partner worlds). Lease
53e76595-9e6f-4850-b0d2-761c6ec2a91f.

THE KILL (pure structural realisation, zero search risk): t403's
residuals R5 [2029^2, 13^3||x, 157-never, ¬4∣x] and R6 [..., ¬4∣x,
7∣x] both carry ¬4∣x - but S6/S7 (partner_double/partner_half) close
EVERY ¬4∣x world by a parity case split (¬2∣x -> y = 2x; 2||x ->
y = x/2). t403's routing sim parked them as residuals without trying
the parity closures. HthirteenDeep5 (12 disjuncts) shrinks to
HthirteenDeep6 (10): R5/R6 vanish; R1/R4 sharpen with ∧ 4∣x.

PROBES (.oma/scratch/t404_probe.py + _v2 + _v3, re-runnable, ALL PASS):
* B-absorption unitary hunt over the sharp (4∣x) worlds: W1 (R1':
  13||x, 157||x, 1873|x) probe-DEAD at absorption depth 2 (12 bases,
  supports {2,13,157,1873} and {2,13,157,24337}).
* TWO NEW symbolic phi-twin families found (verified a = 2..10,
  c = 1..6 as exact integers BEFORE kernelization):
  W2a: φ(2^a·3^c·13³·157) = φ(2^(a+2)·3^(c+1)·13⁴) ∀a≥2,c≥1
       (ratio 316368/316368 - the banked S4 core φ(13³)·φ(157) =
       φ(13⁴)·φ(12); the t401 "missing-factor" class AGAIN visible
       in the ratio: 2028·156 = 12·26364);
  W2b: φ(2^a·7·13³·157) = φ(2^(a-1)·157·24337) ∀a≥2 (24337 is a
       never-prime of the R2 world; 157 absorbed exactly).
* R3 2-adic block: F1 φ(2^a·3) = φ(2^(a+1)); L2 φ(2²·3²) = φ(13);
  F2 φ(2^a·3^c) = φ(2^(a-2)·13·3^(c-1)) (a≥3, c≥2, 13 = never-prime).
  c = 1 closes ∀a≥2; c = 2 closes ∀a≥2 (a=2 -> L2, a≥3 -> F2);
  c ≥ 3 closes for a≥3. Open corner: (v2 = 2, v3 ≥ 3) - v2-analysis
  (banked): no twin over {2,3,13,157,24337} exists there.
* W4 frontier (t405): F3 (c=1: T = 2^(a+1)·13^e), e=1 c≥2
  (T = 2^(a+2)·3^(c+1)), e=2 c≥2 (T = 2^a·3^c·157 - the S1 lift!),
  e=3 c=2 (a=2 -> 24337; a≥3 -> 2^(a-2)·3·24337), e=3 c≥3 a≥3
  (T = 2^(a-2)·3^(c-1)·24337) - all verified; open corner
  (v2 = 2, e = 3, c ≥ 3).

R12 (reductions/oeis-a014197.R1.H2.R1.H2.R12.lean, 800 lines, RC=0
zero sorry ZERO WARNINGS after 8 rounds; logs
compile_a014197_r12_t404_r1..r8.log):
* phi_f1/phi_l2/phi_f2/phi_w2a/phi_w2b - the five φ-family lemmas
  (probe patterns verbatim).
* split23 + r3_f1/swap_f2/swap_l2 + r3_c_le_2/r3_a_ge_3/r3_partner -
  the R3 corner kill (r3_partner : 8∣x ∨ ¬27∣x -> partner).
* swapW2a (4∣x, 3∣x, 13³||x, 157||x -> partner, NO gate) and
  swapW2b (4∣x, 7||x, 13³||x, 157||x, ¬24337 -> partner) with full
  multi-prime padicValNat/exactness split plumbing.
* HthirteenDeep6 (10 disjuncts) + shrink (H6 -> H5, the parity
  routing) + main12.
* r1-r7 error classes (LESSONS BANKED):
  (a) the OMEGA-DIVERGENCE TRAP (the big one): omega scans the WHOLE
      context - with ¬49∣x, ¬13⁴∣x, ¬157²∣x, ¬24337∣x + several ¬p∣C
      hypotheses in scope, its residue case analysis diverges
      (800k heartbeats, deterministic timeout). Fix: pure terms -
      Nat.sub_add_cancel (Nat.le_of_succ_le ha2) instead of
      `show ... by omega`. Diagnosed by mini-file bisection (sorry
      after hcT -> fast; hne alone -> timeout). NEVER put omega near
      large-modulus divisibility hypotheses.
  (b) dot-notation `.pow_left _` on a PARENTHESISED coprime chain
      with `_` placeholders mis-elaborates ("Function expected");
      and `.pow_left` on the NEXT LINE parses as applying the field
      to the previous term - keep `((...).pow_left _)` single-line
      AND wrapped when passed as a mul_left argument.
  (c) `totient_prime_pow` SPAWNS (k-1)-FORM EXPONENTS: normalise all
      arithmetic sub-exponents with show-rws AFTER the rewrite chain,
      then pow_add, then ring; concrete φ goals need norm_num not ring.
  (d) `show x = (x-1)+k` rewrites hit EVERY occurrence including
      inside x-1 (self-reference class) - conv_rhs-scope them.
  (e) nested `▸` chains (hC2 ▸ (hC1 ▸ h)) fail motive inference -
      stepwise `have hd : _ ∣ block := by rw [← hC]; exact h` instead.
  (f) padicValNat p=3 witnesses need the 2^pv2 factor: x =
      3^(pv3+1)·(2^pv2·u), not 3^(pv3+1)·u.
  (g) `(padicValNat_dvd_iff_le).not.mp h` with literal 8/27 needs
      explicit (n := 3) + a ¬-form `have` (¬3 ≤ pv, not pv < 3).
  (h) mul_left_cancel needs the SAME association on both sides -
      ring-normalise first (h3 step in swap_f2 hne).
  (i) swapW2a hcT has THREE factors (2,3,13) not four - the hcB
      4-level chain copy was a type error.
  (j) h7C1n (¬7∣C1) was FALSE (v7(C1) = 1!) - deleted; only ¬7∣C2
      holds. Sanity-gate every "obvious" negation against the
      valuation.
  (k) set_option between docstring and lemma = the banked parse bug;
      `set_option ... in` goes ABOVE the docstring.
  (l) the LAST disjunct of an n-disjunct Or-chain gets NO Or.inl
      (Or.inr^(n-1) + the conjunction directly).
* Axiom check: all 16 new top decls = [propext, Classical.choice,
  Quot.sound] (sandbox/axcheck_t404.lean).

LEAF rewired (proofs/oeis-a014197.R1.H2.R1.H2.lean, 181 -> 192
lines): imports R12; thirteen_deep5_world REPLACED by
thirteen_deep6_world (ten disjuncts, sorry line 166); solution =
R8.main8 deep4_world (R11.thirteen8_of_deep5 (R12.shrink
thirteen_deep6_world)). RC=0; warning profile identical to the t403
baseline (2 intentional sorries + benign dupNamespace; normalized
diff empty modulo path-separator cosmetics).

RESIDUALS after R12 (ten): the old six (13^4; 24337; 157^2; the
157^2-and-342733 corner; the 342733^2 corner; the 1873 corner) +
R1' [2029², ¬24337, 13||x, 157||x, 1873|x, 4|x] (probe-dead at
absorption depth 2) + R2corner [2029², ¬24337, 13³||x, 157||x, 4|x,
¬3|x, 49|x] + R3corner [2029², ¬24337, ¬13, ¬157, 4∧¬8, 3∧27|x] +
R4' [2029², ¬24337, ¬13⁴, 13|x, 3|x, ¬157, 4|x].

NEXT (t405): (1) W4 families (probe-verified!) -> kernelize, killing
everything in R4' except (v2=2, 13³||x, 27|x); (2) the 157²/342733²
corners with 24337-absorbed bases / gate pairs (unitary-dead at
depth 1 per t403); (3) R1' deeper absorption (1873^3, 43/342733
gated - likely dead, park); (4) poll PRs once.

FILES: reductions/...R12.lean (KEEP - deliverable + PR), leaf
(KEEP), compile_a014197_r12_t404_r1..r8.log +
compile_a014197_leaf_t404.log + compile_probe_t404*.log (KEEP -
evidence), .oma/scratch/t404_probe*.py + probe_t404.lean (KEEP -
re-runnable), sandbox/axcheck_t404.lean (DELETE anytime - output
banked above), mini_w2b*.lean + R12_p1..p4.txt + R12_full.lean +
R12_draft_part1.lean + norm_*.log (DELETE - build/diag intermediates,
superseded by reductions/R12).

## Turn 405 (2027-01-02) - R13: the R4' 7-SPLIT + the R2corner kill; stub 10 -> 9 disjuncts

Problem: oeis-a014197.R1.H2.R1.H2 (Carmichael partner worlds). Lease
ff1e03d5-725e-4bda-866f-289f3961a301. (Completes the interrupted t405:
46 exploration probes existed uncommitted; their conclusions are banked
below and the numbered probes deleted as superseded.)

THE KILLS:

1. R2corner [2029^2, ¬24337, ¬13^4, 13^3||x, 157||x, 4|x, ¬3|x, 49|x]
   GONE via G1: phi(2^a·7^k·13³·157) = phi(2^(a-1)·3·7^k·13³·157)
   (a >= 2, k >= 2) - uniform in k = v7(x); the twin's 3 is the
   world-never-prime (¬3|x), so the cofactor discipline (T's primes
   fully-valued in B, or world-excluded) holds with NO gate.

2. R4' 7-SPLIT. The cofactor discipline is the t405 organizing lesson:
   the 7-introducing families are safe exactly when 7∤x (7 in T must not
   divide the cofactor C, whose primes are x's primes).
   - 7∤x side: F3 (c=1: 2^a·3·13^e <-> 2^(a+1)·13^e, a>=2, e>=1) and
     F11 UNIFIED (a >= 2, c >= 2, e >= 1: 2^a·3^c·13^e <->
     2^(a-1)·3^(c-1)·7·13^e) - absorbs G6 (a=2,e=1), F10a (a=2,e=2),
     F10b (a=2,e=3). The a=2 instances of F11 were verified separately
     before unification (a=2 works: phi(2^(a-1)) = 2^(a-2) needs only
     a >= 2).
   - 7|x side (fold g = v7(x) >= 1 into B): G8 (e=1, a>=2, c>=1, g>=1:
     2^a·3^c·7^g·13 <-> 2^(a+2)·3^(c+1)·7^g); G9 (e=2, a>=1, c>=1,
     g>=1: 2^a·3^c·7^g·13² <-> 2^a·3^c·7^g·157 - the S1-core lift
     phi(13²) = phi(157) = 156; closes the WHOLE e=2 world, absorbs the
     old G14 cell (e=2, c=1)); G7 (e=3, a>=3, c>=2, g>=1:
     2^a·3^c·7^g·13³ <-> 2^(a-2)·3^(c-1)·7^g·13²·157 - the 157 is
     world-excluded, the 13² in T sits inside B's full 13³ valuation).
   - Residual R4'' = [2029², ¬24337, ¬13⁴, 13³|x, 3|x, ¬157, 4|x, 7|x,
     (¬8|x ∨ ¬9|x)] - the (v2=2 ∨ v3=1) corner of the e=3 7|x world:
     safe-prime DEAD (157/24337 poison the 13-exponent; 19/37 are not
     world-excluded so they may divide C; folding them into B is
     circular - T = B forced).

3. R3corner STAYS (negative result banked): the (v2=2, v3>=3) corner
   has NO twin over the safe primes {2,3,13,157,24337}: 13¹/157/24337
   each poison the 13-exponent (target 13⁰: phi(13) = 12 ok but then the
   2/3-exponents mismatch or T = B circular; 156/24336 carry 13/13²);
   pure 2^j·3^d twins are circular or 2-exponent-off by construction.
   The t405 G4/G5 twins (19·3^(c-2), 2^(a-2)·37·3^(c-2)) are
   arithmetically valid but 19/37 violate the cofactor discipline - the
   same failure class that parked R1' (probe 44). The 19|x fold is
   circular (phi(19) = 2·3² forces a 3-exponent overshoot).

HthirteenDeep7 = NINE disjuncts (old six + R1' + R3corner + R4'').
R2corner gone; R4' sharpened to R4''.

R13 (reductions/oeis-a014197.R1.H2.R1.H2.R13.lean, 935 lines, RC=0
zero sorry ZERO WARNINGS; phi-probe 3 rounds + main 4 rounds):
* phi_g1/phi_f3/phi_f11/phi_g8/phi_g9/phi_g7 - the six NEW families,
  probe-verified in .oma/scratch/t405_phi_probe.lean (RC=0) BEFORE the
  main file, per the standing lesson.
* swapR2corner - G1 plumbing (2/7 padicValNat extraction, 13³/157 exact
  blocks, ¬3∣C from ¬3|x).
* swapR4 - the 7-split: full 2/3/7/13 extraction; e ∈ {1,2,3} by
  divisibility case-splits (13²∣x / 13³∣x / 8∣x / 9∣x - NO omega near
  the ¬13⁴/¬157 hyps, the omega-divergence trap is still live); the
  residual output carries 7∣x so shrink13 can form the R4'' tuple.
* HthirteenDeep7 + shrink13 (Deep7 → Deep6) + main13.
* Axiom check: all 10 new top decls = [propext, Classical.choice,
  Quot.sound] (sandbox/axcheck_t405.lean).

LEAF rewired (proofs/oeis-a014197.R1.H2.R1.H2.lean, 192 -> 209 lines):
imports R13; thirteen_deep6_world REPLACED by thirteen_deep7_world
(nine disjuncts, sorry lines 177/201); solution = R8.main8 deep4_world
(R11.thirteen8_of_deep5 (R12.shrink (R13.shrink13
thirteen_deep7_world))). RC=0; warning profile BYTE-IDENTICAL to the
t404 baseline (2 intentional sorries + benign dupNamespace).

R13/phi-probe error classes (LESSONS BANKED):
(a) pow_left raises the LEFT/base argument (Coprime a b -> Coprime (a^n)
    b); pow_right raises the right. Coprime (p^m) q = (Coprime p q).
    .pow_left m. The mixup cost 8 type errors in the probe r1.
(b) After subst a := b+k, the RHS base is SYNTACTICALLY 2^(b+k-1):
    normalize with an early `rw [show (b+k-1:ℕ) = ... by omega]` BEFORE
    the coprime chains, or the chains never match ("did not find an
    occurrence").
(c) rw AUTO-CLOSES via defeq-rfl: g9's goal closed at pow_one (13·12 and
    157-1 are both literals -> 156) - a trailing `ring` then dies with
    "No goals to be solved". Check whether the rw-list already closed.
(d) `rw [hxC]` inside a Dvd-witness proof rewrites x INSIDE the
    padicValNat exponents (self-reference class) - conv_lhs-scope it.
(e) ring FAILED on a pure re-association goal with power atoms
    (C·2^a·3^c·7^g·13^e = C·(2^a·3^c·7^g·13^e)); the deterministic
    ac-closer is `simp only [mul_assoc, mul_comm]` (mul_left_comm
    triggers the unused-simp-arg lint when not needed).
(f) Coprime.mul_left chains: n factors need exactly n-1 nodes; one
    extra nesting = a partially-applied function ("has type
    Coprime ?m C -> ...").
(g) Top-level `·` bullets must sit at the SAME column as the by_cases
    that created them; a column-0 bullet escapes the by block
    ("unexpected token '·'; expected command") and cascades "unsolved
    goals" at the by_cases site.
(h) Derived non-divisibility chains to the RIGHT predecessor: ¬2∣C goes
    via h2C3 (2∣C -> 2∣C3), not h7C.
(i) hCx (C ∣ x) witness: conv_lhs => rw [hxC]; simp only [mul_assoc,
    mul_comm].

PRE-CHECKS: .oma/scratch/t405_families_final.py - all six families as
exact integers over grids (G1 a=2..8 k=2..5; F3/F11 a=2..8, c=2..5,
e=1..3; G8 a=2..7 c=1..5 g=1..4; G9 a=1..7 c=1..5 g=1..4; G7 a=3..7
c=2..5 g=1..4): TOTAL FAILURES 0. Re-runnable.

HYGIENE: the 46 numbered exploration probes (.oma/scratch/
t405_probe1..46.py from the interrupted session) DELETED as superseded -
their conclusions are banked above and in t405_r4p_analysis.py (the R4'
coverage matrix, KEEP). base404.txt/cur405.txt deleted (diagnostics).

RESIDUALS after R13 (nine): the old six (13^4; 24337; 157²; the
157²-and-342733 corner; the 342733² corner; the 1873 corner) + R1'
[2029², ¬24337, 13||x, 157||x, 1873|x, 4|x] + R3corner [2029², ¬24337,
¬13, ¬157, 4∧¬8, 3∧27|x] + R4'' [2029², ¬24337, ¬13⁴, 13³∣x, 3∣x,
¬157, 4∣x, 7∣x, ¬8∨¬9].

NEXT (t406): (1) the old six are the TERMINAL/base residuals (probe-40
analysis: they are the stub's real content) - the 13^4|x world is the
shallowest attack surface (unitary hunt at absorption depth >= 3 over
the banked cores); (2) R1'/R3corner/R4'' - one systematic deeper
absorption pass each (likely dead after the t405 negative results;
park); (3) poll PRs once; (4) consider sending R13 via the batch-PR
route (the file is deliverable-grade: RC=0, zero sorry, axioms clean).

FILES: reductions/...R13.lean (KEEP - deliverable + PR), leaf (KEEP),
.oma/scratch/t405_phi_probe.lean + t405_families_final.py +
t405_r4p_analysis.py (KEEP - re-runnable), compile_a014197_phi_t405_
r1..r3.log + compile_a014197_r13_t405_r1..r4.log +
compile_a014197_r13_t405_final.log + compile_a014197_leaf_t405.log +
axcheck_t405_out.log (KEEP - evidence), sandbox/axcheck_t405.lean
(DELETE anytime - output banked above), t405_probe1..46.py (DELETED -
superseded), base404.txt/cur405.txt (DELETED - diagnostics).

## Turn 406 (2027-01-02) - R14 Stage 1: the new 13183/342733 cores + core_swap + extraction; the 13^4-world collapse DESIGNED, omega root-cause FIXED, 41 type errors banked for t407

Problem: oeis-a014197.R1.H2.R1.H2 (Carmichael partner worlds). Lease
re-took this turn (t405 hit the 12-note cap): released ff1e03d5..., re-
took 1f5223af-8fef-4e20-b1d6-d790c9ab4e5a (8 pts, fresh budget). Beat OK.

THE DISCOVERY (exhaustive inverse-totient + twin scan, this turn):
the bare residual disjunct `13^4 | x` - the shallowest attack surface of
the nine-disjunct stub - almost entirely COLLAPSES. Two new star cores:

  phi(13^4)       = phi(3 * 13183)  = 26364     (13183 prime)
  phi(13^5)       = phi(342733)     = 342732    (342733 prime - already
                                                 a stub disjunct prime!)
  phi(13^e*13183) = phi(7 * 13^(e+3))           (13182 = 6*13^3)
  phi(13^e*13183) = phi(79 * 13^(e+2))          (13182 = 78*13^2)
  phi(9*7) = phi(37) = 36; phi(7)=phi(9)=6; phi(19)=phi(27)=18;
  phi(4*13183) = phi(13^4).

STAGE 1 DELIVERED (reductions/oeis-a014197.R1.H2.R1.H2.R14.lean, 263
lines, RC=0 zero-sorry ZERO WARNINGS; phi-probe 4 rounds):
* the cores above (probe-verified in .oma/scratch/t406_probe.lean RC=0
  BEFORE the main file, per the standing lesson);
* `core_swap` - the master unitary-swap partner lemma (x = A*C,
  phi A = phi B, A,B each coprime to C, A != B  =>  y = B*C);
* `extract2313` - the padicValNat 2/3/13 extraction (R13 pattern);
* `coprime_2313`, `coprime_mul_right`, `cop_pow`, `dvd_of_dvd_mul_right_of`.

THE COLLAPSE (DESIGN, .oma/scratch/t406_families_final.py re-runnable:
9720-family-grid 0 failures; 1728-cell coverage map -> 792 close,
936 residual): given 13^4|x and 4|x, either x lands in one of five
residual corners (resid134) or a partner exists via one of ten unitary
swaps:
  D   (a<=1)  doubling phi(2n)=phi(n);
  C0e4 (c=0,e=4) 13^4 <-> 3*13183;   C0e5 (c=0,e=5) 13^5 <-> 342733;
  C4e4 (c>=4,e=4) 13^4 <-> 2*13183 (2-shift);  C4e5 (c>=4,e=5) 13^5 <-> 342733;
  C1 (c=1) 3-freeze (2-shift);  C2 (c=2) 7<->9;  63x37 (c=2,7||x,37-never)
  63<->37;  C3 (c=3) 19<->27;  K1 (k=1) 13^e*13183 <-> 7*13^(e+3) or
  79*13^(e+2).
  resid134 = R1 13183^2|x | R2 13183||x,7|x,79|x | R3 9||x,7|x,
  (49|x or 37|x) | R4 27||x,19|x | R5 (13^6|x or (13^5|x and
  342733|x)),(3-never or 81|x),13183-never.

STAGE 2 (the case tree) WRITTEN but BANKED INCOMPLETE
(.oma/scratch/t406_r14_stage2_WIP.lean, 693 lines): deep134_split (the
20-branch case tree), doubling_partner, HthirteenDeep7p / shrink14 /
main14 wiring. Structurally complete; the hard ROOT-CAUSE performance
bug is FIXED but 41 type errors remain (pre-existing, masked by timeouts).

THE OMEGA ROOT-CAUSE (the hard bug, FIXED - LESSON BANKED):
`omega` whnf-times-out SPECIFICALLY when a large-composite divisibility
hypothesis (13^4|x, 13^5|x, 13183^2|x, ...) is in its local context.
Micro-verified: a 3-line lemma `omega`-ing `m = 0` from `¬0<m` with
`13^4 ∣ x` in context times out EVEN at 4M heartbeats; the same lemma
with `clear h134` first compiles instantly; `¬4 ∣ x` (negated, small)
is fine. This poisoned every omega in deep134_split + doubling_partner
(the 25-min r5 "timeout" was omega grinding, not the case tree). FIX:
every omega value-derivation (he5/he4'/hc0..hc3) and the 1<=e / 1<=a
side-conditions converted to explicit Nat.le_antisymm /
Nat.lt_succ_iff.mp(Nat.not_le.mp ..) / Nat.sub_add_cancel /
Nat.le_trans (all micro-verified RC=0 in t406_expl_test); doubling_
partner's UNUSED 13^4|x binder dropped (it only needs ¬4|x). ZERO
timeouts remain after the fix.

REMAINING (t407): 41 type errors, five classes (full map in the WIP
header):
  A (~19) hphi coprimality used `cop_pow prime hC2 ..` (Coprime (2^a) C)
     where distinct-prime Coprime (2^a) (13^e)/(19)/(7)/(37)/(342733)/
     (13183) is needed - rebuild from (Coprime p q).pow_left/.pow_right.
  B (~12) extract2313 returns witnesses a,c,e WITHOUT a=padicValNat 2 x
     etc., so `padicValNat_dvd_iff_le : 5 <= padicValNat 13 x` !=
     `5 <= e` - extend its return with the three equations (the witnesses
     already ARE those), capture in the obtain, rw before use.
  C (~3)  R5 residuals pass h13183C : ¬13183|C where ¬13183|x needed
     -> use hk1 (the k=0 hyp).
  D (~3)  doubling_partner refine/omega triple assembly (No goals /
     unsolved / one_mul orientation) - rebuild explicitly.
  E (~4)  misc (rewrite 2^a not found after the h2a subst, etc.).

R14 compile rounds (logs kept): phi-probe r1-r4 (RC=0 at r4); r14 r1-r3
(the cop_pow/pow_left/mul-order/extraction fixes), r4-r7 (the omega
timeout grind - root-caused), r8 (41 type errors post-omega-fix),
stage1_final (RC=0). 

LESSONS BANKED this turn:
(j) omega whnf-times-out with a large-composite `p^k ∣ x` hyp in context
    (even at 4M heartbeats); `clear` it first or use explicit Nat
    arithmetic. Negated/small-dvd hyps are fine.
(k) cop_pow (Coprime (p^k) n from ¬p∣n) is for block-vs-TAIL coprimality;
    block-vs-block (e.g. (2^a*3^c) vs 13^e) needs distinct-prime
    (Coprime p q).pow_left/.pow_right, NOT the tail-nondivisibility hyps.
(l) an existential `obtain` DISCARDS the witness definitions - if the
    witnesses are padicValNat p x and later steps need that identity, the
    extraction lemma must RETURN the equations explicitly.
(m) a monolithic 20-branch theorem compiles pathologically slow when one
    tactic class (omega) blows up; the per-tactic heartbeat cap turns a
    finishable grind into a 25-min timeout. Root-cause the tactic, don't
    just raise maxHeartbeats.

FILES: reductions/...R14.lean (KEEP - Stage 1 deliverable, RC=0),
.oma/scratch/t406_r14_stage2_WIP.lean (KEEP - the case tree + t407 error
map), t406_probe.lean + t406_families_final.py (KEEP - re-runnable
evidence), phi_t406_r1..r4 + r14_t406_r1..r4,r6..r8 + stage1_final logs
(KEEP - evidence). Micro-tests (t406_dbl/omega/expl_test.lean), fill
snippets, t406_stage2_full.lean, t406_ph_table.pkl, tmp_t406_next.json
(DELETED - superseded/diagnostic). r5 log (DELETED - 0-byte timeout).

NEXT (t407): (1) fix the 41 R14 Stage 2 errors (classes A-E, map in the
WIP header) - start with B (extract2313 equations, fixes ~12) then A
(hphi coprimality, ~19) then C/D/E; (2) recompile R14 to RC=0 zero-sorry;
(3) rewire the leaf to thirteen_deep7p_world (the new 9-disjunct stub);
(4) leaf compile + warning-profile diff; (5) ritual; (6) consider the
batch-PR route for R14 once it is zero-sorry.

## Turn 407 (2027-01-02) - R14 COMPLETE: Stage 2 case tree RC=0 zero-sorry zero-warning; merged into reductions R14.lean; leaf rewired to the HthirteenDeep7p gate (the 13^4-world is collapsed)

Deliverable: reductions/oeis-a014197.R1.H2.R1.H2.R14.lean is now 931 lines,
RC=0, ZERO sorry, ZERO warnings (t407 r4, .oma/scratch/compile_t407_r4.log
0 bytes), and it BUILDS in the real lake pipeline (copied to
/c/fc/formal-conjectures/OMAReductions/R_oeis_a014197_R1_H2_R1_H2_R14.lean,
`lake build OMAReductions.R_..._R14` OK). Contents: Stage 1 (t406: cores,
core_swap, extract2313) + Stage 2 (t407: resid134, deep134_split - the
20-branch 13^4-world case tree, doubling_partner, the HthirteenDeep7p
gate, shrink14, main14).

Leaf: proofs/oeis-a014197.R1.H2.R1.H2.lean rewired R13 -> R14 (t407).
The bare nine-disjunct sorry thirteen_deep7_world is REPLACED by
thirteen_deep7p_world : HthirteenDeep7p (the gate whose 13^4-disjunct is
(13^4|x, 4|x, resid134 x)); solution chains main8 deep4_world (thirteen8_of_deep5
(shrink (shrink13 (shrink14 thirteen_deep7p_world)))). Leaf compile RC=0,
warning profile IDENTICAL to the t405 baseline (2 sorry warnings at the two
OPEN gates + the pre-existing dupNamespace linter; sorry decl lines 192/201).

Compile rounds: r1 41 errors (0 warn, 16 s); r2 8 errors (20 min - the
poison-omega grind); r3 2 errors (15 s); r4 RC=0 (15 s).

Error-class resolutions (all 41 banked in t406 fixed):
- B (12): extract2313 extended to return a = padicValNat 2 x, c = padicValNat 3 x,
  e = padicValNat 13 x (rfl proofs - the witnesses already were those); every
  value-derivation now `rw [he_eq]/[hc_eq]; exact (padicValNat_dvd_iff_le ...).mp/.not.mp`.
- A (19): wrong-target coprimality rebuilt - the pattern is
  `Nat.Coprime.mul_left` needs BOTH args coprime to the TARGET (e.g.
  ((norm_num : Coprime 2 13).pow_left a).pow_right e : Coprime (2^a) (13^e));
  cop_pow-prime hypotheses (Coprime (p^k) C) only fit C-targets;
  C0e4's hB needed mul_left not coprime_mul_right (direction: k | (m*n) vs (m*n) | ...).
- C (4): the four R5 residual exits pass hk1 : ¬13183 ∣ x (k=0 branch),
  not the C-derived ¬13183 ∣ C.
- D (4): doubling_partner - `rw [hm, hu]` DOES need the trailing ring
  (2*(2*u) = 4*u is not rfl); `have : x = 0 := by rw [hm, h0]` closes by rfl
  (ring after = "No goals"); second branch one_mul is NOT .symm; the m≠x
  bullet rebuilt as omega + rw-at-hyp + Nat.lt_irrefl.
- E (2): the two `show a+1-1 = a by omega` steps hit the POISONED-CONTEXT
  omega trap again (13^4|x etc. in context) -> replaced by the TERM
  `Nat.add_sub_cancel a 1`; C1's hphi rw list needed that term too.

NEW LESSONS (t407):
(n) The poison-omega trap is CONTEXT-WIDE and survives t406's fixes: ANY
omega anywhere under a 13^4|x-style hyp grinds to the 2.4M-heartbeat cap
even on `a+1-1 = a`. Term proofs (Nat.add_sub_cancel) are the safe route.
The 20-minute r2 vs 15-second r3/r4 compile times are the fingerprint.
(o) `Nat.Coprime.mul_left h1 h2` proves Coprime (m*n) k from Coprime m k,
Coprime n k - BOTH hypotheses must name the SAME target k. Passing a
coprime-between-factors fact (Coprime (2^a) (3^c)) is the recurring bug.
(p) `X |>.pow_right e` applies to the mpr RESULT: prove ¬q ∣ 13 (concrete!)
and let pow_right build the exponent; `¬q ∣ 13^e` with e a variable is
unprovable by norm_num and pow_right then double-powers.
(q) rw-closes-by-rfl is empirical, not guessable: 2*0 = 0 closes (mul by
literal 0), 2*(2*u) = 4*u does NOT (variable stuck). When in doubt keep
ring; the "No goals" error means the PREVIOUS tactic closed it.
(r) extract2313's return carries the padicValNat equations (rfl) - use
`rw [he_eq]` to transport padicValNat_dvd_iff_le across witnesses; never
re-derive from divisibility hypotheses directly.

Hygiene: t406_r14_stage2_WIP.lean + t407_build.lean DELETED (fully merged
into the committed R14.lean - drift risk otherwise); r1-r4 logs +
t407_errors_r1.txt kept as evidence; t406_probe.lean / t406_families_final.py
kept (re-runnable pre-check evidence).

NEXT queue (t408+): the remaining gap is EXACTLY the five resid134 corners
R1-R5 (13183^2; 13183||x+7+79; 9||x+7+(49|37); 27||x+19; deep-13 worlds)
plus the eight untouched 2029/24337/157 disjuncts and deep4_world (R8).
Options: (1) attack R1 (13183^2 | x) - needs new twin families around
phi(13183^2) = 13182 * 13183 (13183 | the phi-factor, so 13183-twins are
self-poisoning; look for safe-prime lifts of the 13183^2 core);
(2) R5's 13^6/342733-world via deeper K-family cores; (3) the batch-PR
route (R14 is zero-sorry now) - post reduction #14 to the repo PR queue.

## Turn 408 (2027-01-02) - R1 CORNER BROKEN: the 13183^2-world dies to three new prime-carrier swap families (q3, q4, r3) + the k>=3 A'-at-j=e-1 ladder; R13/R14 PRs filed (#441343/#441344)

Continued t407 (R14 merged, leaf on HthirteenDeep7p). Queue option (3) first:
BATCH PR ROUTE - done. Then option (1): attack R1 (13183^2 | x).

### Batch PRs (the whole R1-R14 stack is now in the queue)
- red-a014197-r1h2r1h2r13-t405 (at ac4bbad88fb2) -> PR #441343 (first attempt 502,
  retry through; lesson: GitHub 502 on gh pr create is transient, 15s + retry).
- red-a014197-r1h2r1h2r14-t407 (at be3dbc8bc430) -> PR #441344.
- Poll (1x): R1-R12 PRs all OPEN (#402828, #419974, #436885, #437146, #437412,
  #437752, #437922, #438037, #438195, #438697, #438994, #439451), no verdicts yet.

### R1 DESIGN (all discovery in Python, zero Lean cost until the swap lemmas)
The R1 corner is BARE (13183^2 | x under 13^4|x, 4|x) and the partner y is
UNCONSTRAINED (0 < y, y != x, phi y = phi x) - a pure phi-collision problem.
Write x = 2^s * 3^c * 13^e * 13183^k * C (s>=2, e>=4, C coprime to 2,3,13,13183).

PARITY OBSTRUCTION (banked lesson (s)): phi(13183^2) = 13183 * 13182 has v2 = 1,
and every odd prime carrier p contributes v2(p-1) >= 1 to phi(y) - so multi-prime
carrier families are IMPOSSIBLE and the single-carrier equation is TIGHT:
  family A  (k=2):  q - 1 = 13183 * 13182 * 13^j      [q3 = j=3: 381790938283 PRIME]
                                              [q4 = j=4: 4963282197667 PRIME]
  family A' (2-absorbed / k>=3): q - 1 = 13183 * 12 * 13^j
                            [r3 = j=3: 347556613 PRIME; j=8, 12, 17, 27 PRIME;
                             j=4..7, 9..11, 13..16, 18..26 COMPOSITE (probed)]
  family B  (q - 1 = 13183*2*13^m): composite m=1..40 - and the k>=3 B-shape is
    DEAD anyway by the v2 budget (see (t)).
- (s) norm_num primality for big literals: `Nat.Prime 347556613` needs
  `set_option maxRecDepth 1000000` (kernel DEEP RECURSION, not heartbeats -
  r1 failed both big primes at default depth, 13s each after the fix; q3+q4
  together 3min, RC=0 zero-warning). Trial division scales ~sqrt(n).
- (t) K1 PEELING IS INVALID AT k>=2: the core 13^e*13183 is NOT coprime to the
  remaining 13183^(k-1), so phi-multiplicativity fails (the 226/300 chain-FAIL
  trace was exactly this). The k>=3 world instead reduces (v2 budget, unique
  shape) to: y = 2^s * 3^c * 13183^(k-1) * p1 * C with p1 - 1 = 13183*12*13^(e-1)
  - family A' at j = e-1. Coverage: e in {4, 9, 13, 18, 28} CLOSED; e in
  {5..8, 10..12, 14..17, 19..27} OPEN (j composite, probed to 26).
- (u) the k=2 e=4 bad case (q3 | C) dies to A' j=3 (r3): the 2-absorbed shape
  y = 2^(s-1) * 3^c * r3 * 13^e * C works for ANY e >= 1 (the 13^e core is
  untouched; r3 - 1 = 2 * 13183 * 13182 exactly).
- NUMERIC VERIFICATION: good-case 200/200 (random s,c,e,C grids, phi-equal +
  y != x), shape matrix 226/226 (k=2 A/A'/A'-bad + k>=3 A'-at-j=e-1), zero fails.

### Kernel (one lean window, 2 rounds)
t408_r15_core.lean (KEEP - R15 staging): primeq3/primeq4(primeq4 DEFERRED to
t409)/primer3 + phiq3/phiq3fact + h13p + phi13183sq + coprime13pow + coprimeq3x
+ core_swap_r1 (the family-A j=3 identity, e >= 4) + r1_kill_k2 (the full
EXISTENTIAL k=2 good-case kill lemma). r1: 10 errors, all class-known:
  - (v) Nat.dvd_mul in v4.33.1 is the FACTORIZATION form
    (k | m*n <-> exists k1 k2, ...), NOT the prime disjunction - rcases on it
    yields a NATURAL NUMBER component (the mystery "h : ℕ" error class). The prime version
    is hp.dvd_mul (Nat.Prime.dvd_mul). Probe-isolated in 2 rounds.
  - (w) coprime_mul_right is a LOCAL lemma of R14 (line 282), not global -
    re-declare per file (Nat.Coprime.mul_right).
  - (x) totient_mul rewrite DIRECTION: split the RHS core with FORWARD
    Nat.totient_mul hc2 (not <-); the 13^3 * 13^(e-4) merge needs the
    ring-reassociation step first (12 sits between the powers).
  - (y) coprime_comm/pow ORDER: flip FIRST, then power -
    `(Nat.coprime_comm.mp (prime.coprime_iff_not_dvd.mpr h)).pow_right 2`
    (the pre-flip pow_right hits the wrong side: Coprime 13183 (X^2) not
    (X) (13183^2)).
  - (z) unused-binder upgrade CONFIRMED (t314 lesson again): hs (2 <= s),
    hC2, hC3 all unused - the group atom 2^s*3^c*C is kept INTACT by the
    totient_mul split, so the k=2 kill needs only 13-/13183-/q3-freeness of
    C. Binders dropped -> STRONGER r1_kill_k2, zero warnings.

### Final state (r4): RC=0, 0-byte log, zero sorry, zero warnings, 44s/round
(t408_r15_core.lean: primeq3 + primer3 kernel-verified; core_swap_r1 the
family-A j=3 identity; r1_kill_k2 the full existential k=2 good-case kill.)
Probe files DELETED (t408_prime_probe.lean/t408_prime_probe2.lean - timing
evidence banked in lesson (s) above); r1-r3 logs + final log KEPT as evidence.

Hygiene: t408_r15_core.lean KEEP (R15 staging deliverable, committed);
compile_t408_r15core{,_r1,_r2,_r3}.log KEEP (evidence); /tmp probes ephemeral.

NEXT queue (t409+):
(1) R15 assembly: r1_kill_r3 (A' j=3, any e >= 1, kills k=2 whenever
    ¬r3|C - covers the e=4 bad case AND all good cases), r1_kill_kdeep
    (parameterized A'-at-j=e-1 for k >= 3; instantiate p1 = r3 at e=4,
    j=8 prime at e=9, j=12 at e=13, j=17 at e=18, j=27 at e=28), primeq4 +
    the q4 j=4 bad-case lemma; then the resid134-R1 case tree:
    [k=2: ¬q3|C -> A; ¬r3|C -> A'; ¬q4|C -> A4] / [k>=3: e-1 prime-j ladder]
    with the honest residual = [q3|C ∧ r3|C (∧ q4|C)] ∪ [k>=3 ∧ e-1 composite
    ∨ p1|C]. New gate Hresid134R1free; leaf rewire.
(2) Probe A' j=28..44 (cheap Python) to widen the k>=3 e-coverage.
(3) R2/R3/R4/R5 corners of resid134 (the remaining four).
(4) The eight 2029/24337/157 disjuncts of HthirteenDeep7p + deep4_world.
(5) PR poll once per turn; #441343/#441344 filed this turn.

## Turn 409 (2027-01-02) - R15 ASSEMBLY COMPLETE (RC=0 zero-sorry zero-warning): r1_kill_kdeep (parameterized A'-at-j=e-1 kill, ALL k >= 2) + primeq4 kernel-primed + the A4 j=4 fallback kill + the e=4/r3 instantiation example

### (2) FIRST: A' probe j=28..44 (Python Miller-Rabin, deterministic)
- j=40 PRIME: q = 57138599372380536620329763159349447404684867207797 (52 digits)
  -> k>=3 e-coverage widens to e in {4, 9, 13, 18, 28, 41}.
- j in {28,29,30,31,...,39,41,...,44} COMPOSITE.
- LESSON (aa): 52-digit A' prime is Python-verified ONLY - norm_num trial
  division scales ~sqrt(n) and sqrt(5.7e51) ~ 7.6e25 is hopeless; kernel
  route needs native_decide or a Pratt certificate (t410+ decision point).
  Do NOT attempt primej40 via norm_num.

### (1) R15 assembly - t409_r15_assembly.lean (KEEP, 307 lines, 22 decls)
- DESIGN CHANGE vs the t408 queue: the standalone 2-absorbed r1_kill_r3
  (y = 2^(s-1)*3^c*13^e*r3*C) was DROPPED. Root cause: splitting 2^(s-1) off
  the 2^s side needs Coprime (2^(s-1)) (3^c*13^e*C), i.e. knowledge of v2(C) -
  no hC2 binder exists (lesson (z) cut it). Its unique coverage (k=2, q3|C,
  q4|C, e-1 composite) is not worth an unprovable binder. LESSON (ab):
  any swap shape that re-cuts the 2-power needs v2(C); keep the group atom
  2^s*3^c*C INTACT on both sides (the (z) trick) or die.
- r1_kill_kdeep (s c e k C p1) (hp1 : p1 prime) (hph : p1 - 1 = 13183*12*13^(e-1))
  (he : 1 <= e) (hk : 2 <= k) (hC13) (hC13183) (hCp1) : the FULL existential
  with x = 2^s*3^c*13^e*13183^k*C, y = 2^s*3^c*p1*13183^(k-1)*C. Covers ALL
  k >= 2 (k=2 instantiates at p1 = r3 when e = 4; the j-prime ladder for k>=3).
  Core identity phi(p1 * 13183^(k-1)) = phi(13^e * 13183^k) via hph +
  phi13183pow + h13p; y != x by double cancellation -> 13183 | p1 absurd
  (omega kills 158196*s + 1 = 13183*n directly - no Nat.dvd_sub needed).
- primeq4 : Nat.Prime 4963282197667 KERNEL-PRIMED (norm_num, maxRecDepth
  1e6, maxHeartbeats 8e8; the 2m35s compile was ~all primeq4).
- core_swap_r1_j4 (e >= 5) + r1_kill_k2_j4 (k=2, e >= 5, ¬q4|C): the A4
  fallback; t408 ports coprime13pow + n13183_group re-declared locally.
- INSTANTIATION example: e=4, p1=r3, primer3 + norm_num hph -> the kdeep
  wiring is proven end-to-end at the leaf's actual gate shape.
- LESSON (ac): Nat.mul_left_cancel_iff / Nat.mul_right_cancel_iff in v4.33.1
  take 0 < a (NOT a ≠ 0); Nat.totient_prime_pow leaves a *(p-1) residue that
  ring closes; `rw [show k = k-1+1]` rewrites BOTH sides - scope with
  `conv => lhs; rw [...]` before pow_succ; phi13183pow (k-1) produces
  k-1-1 syntactically - state follow-up pow identities in k-1-1 form.

### Compile rounds (one window, sequential)
r1: 2 errors (h2p missing ring; cancel-iff ≠0 vs 0<) -> r2: 1 error (conv)
-> r3: RC=0, 0-byte log, 14s (kdeep alone) -> r4 (stage C): RC=0, 0-byte log,
2m35s (primeq4). Logs compile_t409_asm_r1..r4.log KEPT as evidence.

### PR poll (1x)
- #441343 (R13), #441344 (R14) still OPEN, no verdicts. Repo confirmed:
  the PRs live on lefttosolve2/open-math-agents (NOT formal-conjectures -
  the google-deepmind 404s were the wrong host repo; PR numbers there are
  ~13.5k). LESSON (ad): poll lefttosolve2/open-math-agents for the red-*
  stack.

### The R1 case tree as it now stands (kernel-backed pieces in [ ])
- k=2: ¬q3|C -> r1_kill_k2 [t408]; ¬q4|C ∧ e>=5 -> r1_kill_k2_j4 [t409];
  e=4: kdeep@r3 [t409 example]; residual: q3|C ∧ q4|C (∧ e=4 handled) - THIN.
- k>=3: kdeep at j = e-1 prime: e in {4,9,13,18,28} kernel-primed ladder
  (r3 + j=8/12/17/27 primality STILL NEEDS kernel proofs - norm_num feasible
  for j=8 (~1.3e14, minutes) but NOT j>=12; j=40 Python-only).
- Honest residual gate: [q3|C ∨ q4|C] ∪ [k>=3 ∧ (e-1 non-prime ∨ p1|C)].

Hygiene: t409_r15_assembly.lean KEEP (R15 staging, committed); compile logs
r1-r4 KEEP (evidence); no new deletions (j-probe was inline Python).

NEXT queue (t410+):
(1) Kernel-primality route decision for the ladder: norm_num for j=8 (one
    ~4min round); j=12/17/27/40 need native_decide probes (trusting-mode
    check: does the leaf gate admit native_decide? probe in a scratch file)
    or Pratt certificates via pow_mod chains.
(2) resid134-R1 case-tree lemma + new gate Hresid134R1free + leaf rewire
    (the k=2 half is fully kernel-backed now; wire it first, ladder halves
    behind per-j decidability hypotheses if needed).
(3) R2/R3/R4/R5 corners of resid134.
(4) The eight 2029/24337/157 disjuncts of HthirteenDeep7p + deep4_world.
(5) PR poll once per turn (lefttosolve2/open-math-agents).

## Turn 410 (2027-01-02) - R1 CORNER CASE TREE KERNEL-COMPLETE (R15 RC=0 zero-sorry zero-warning, 35 decls): r1_corner discharges every 13183^2-world except the honest residR1free residual; leaf rewired to HthirteenDeep8/shrink15 (RC=0, warning profile = baseline)

### What landed
- **j=8 ladder probe (queue item 1): DEAD.** `Nat.Prime (13183*12*13^8+1)` by
  norm_num hits kernel deep-recursion after 13m44s (.oma/scratch/
  t410_j8_prime_probe.lean:8, compile_t410_j8_r1.log RC=1). native_decide is
  BANNED by VERIFY.md; Pratt certificates deferred. So the A'-ladder at
  j = e-1 in {8,12,17,27,40} stays NON-kernel-primed and the k>=3, e>=5
  worlds are an honest residual.
- **R15 reduction assembled** (reductions/oeis-a014197.R1.H2.R1.H2.R15.lean,
  672 lines, 35 decls, RC=0 zero-sorry zero-warning): merges the t408 core +
  t409 assembly staging bodies with the NEW case-tree section, all under
  namespace OMA.R_oeis_a014197_R1_H2_R1_H2_R15.
- **r1_corner** (the deliverable): given 13^4|x, 4|x, 13183^2|x and NOT
  residR1free x, a phi-twin partner exists - via four kernel-proven kills:
  k>=3 -> kdeep@r3 (e=4); k=2,e>=5,~q4 -> r1_kill_k2_j4; k=2,e=4,~r3 ->
  kdeep@r3; k=2,~q3 -> r1_kill_k2.
- **residR1free** (honest R1 residual): 13183^2|x AND (k=2: q3|x and
  (e=4 -> r3|x) and (e>=5 -> q4|x)) AND (k>=3: e=4 -> r3|x).
- **HthirteenDeep8 + shrink15**: the nine-disjunct gate with the bare
  13183^2|x corner of resid134 replaced by residR1free; shrink15 :
  HthirteenDeep8 -> HthirteenDeep7p uses r1_corner on the R1 corner and
  passes R2-R5 through resid134rest (a char-exact copy of resid134's tail).
- **Leaf rewired** (proofs/oeis-a014197.R1.H2.R1.H2.lean, 217 lines): stub
  thirteen_deep8_world : HthirteenDeep8 (sorry, replaces thirteen_deep7p_world);
  chain main8 deep4 (thirteen8_of_deep5 (shrink (shrink13 (shrink14
  (shrink15 thirteen_deep8_world))))). RC=0, 0 errors, warning profile =
  baseline (2 sorry stubs deep4_world/thirteen_deep8_world + 1 pre-existing
  dupNamespace on OMA.solution - structural, unchanged by this turn).

### Compile rounds (R15): r1=10 err, r2=5, r3=4 (omega), r4=RC=0 + LESSONS
- (ae) norm_num primality is DEAD at j>=8 (deep recursion 13m44s); feasible
  only up to ~j=4 (r3/q3/q4). Ladder j>=8 needs Pratt certificates.
- (af) `conv_lhs => rw [a, b]; tac` parses as `conv_lhs => (rw [a,b]; tac)` -
  the follow-up runs INSIDE the conv focus and misses its pattern. Split onto
  separate lines (hit in hnC's pow_succ' step).
- (ag) dvd_mul_of_dvd_left : a|b -> a|b*c ; dvd_mul_of_dvd_right : a|c ->
  a|b*c. Bulletproof alternative for a|b*c: explicit witness `<<w, by ring>>`.
- (ah) `rw [hCeq]` rewrites C1 INSIDE `padicValNat 13183 C1` on the unfocused
  side; protect with `conv_lhs => rw [hCeq]` (hit twice: hCC1, final x-shape).
- (ai) `Nat.Prime.pow_dvd_pow_iff` does NOT exist in v4.33.1; the hk3 block
  using it was unused (kdeep only needs 2 <= k, already a binder) - deleted.
- (aj) absurd is (h : a) -> (¬a) -> b; four sites, each positive-then-negative.
- (ak) `not_imp` ambiguous (_root_ vs Classical); `_root_.not_imp` is
  DEPRECATED -> use `Classical.not_imp`.
- (al) `omega` whnf-TIMEOUTS inside r1_corner: it scans the whole context
  (padicValNat/pow-laden hxC, heq). Fix: clean-context helper lemmas
  nat_eq_four / nat_eq_two proved by omega in isolation, applied by exact.
- (am) resid134 split R1-vs-R2..R5 made robust via `Iff.rfl` (resid134rest is
  a char-exact tail copy), independent of rcases def-unfolding transparency.
- (an) R15 olean is 475MB (primeq3/primeq4 norm_num primality certificates).
  NOT a problem: .lake gitignored; lean imports lazily, so the leaf (needs
  only HthirteenDeep8/shrink15 TYPES, not the giant proof terms) compiles in
  14s. LESSON: olean size != import cost for type-only use. Emission typo to
  remember: `lean -o <path>` writes olean bytes to <path> regardless of
  extension - I wrote ...R15.lean by mistake and had to mv to ...R15.olean.

### Hygiene
- DELETE: unsloth-tmp/r15_asm.py, r15_bodyA.txt, r15_bodyB.txt, r15_newsec.lean
  (assembly intermediates - R15.lean committed); compile_t410_r15_r2.log,
  r3.log (superseded debugging rounds); compile_t410_r15_olean.log (0 bytes);
  .oma/scratch/t410_j8_prime_probe.lean (probe served its purpose).
- KEEP+commit: reductions/...R15.lean (deliverable); .oma/scratch/
  compile_t410_r15_r1.log (first-error evidence), compile_t410_r15_r4.log
  (final RC=0), compile_t410_j8_r1.log (ladder-dead evidence),
  compile_a014197_h2_t410.log (leaf RC=0).

NEXT queue (t411+):
(1) residR1free residual attack: the k=2 q3|C∧q4|C (e>=5) / r3|C (e=4) worlds
    and the k>=3 worlds - new prime-carrier families or the ladder.
(2) R2/R3/R4/R5 corners of resid134 (resid134rest).
(3) The eight 2029/24337/157 disjuncts + deep4_world (R8 Hdeep).
(4) Ladder primality certificates (Pratt via pow_mod chains) IF the residual
    attack needs them.
(5) PR poll once per turn (lefttosolve2/open-math-agents): #441343/#441344.

## Turn 411 (2027-01-02) - THE T409 DROP WAS VOID: 2-absorbed r3 kill kernel-proven (r1_kill_k2_absorbed); residR1free k=2 residual TIGHTENED to q3 AND r3 AND (e>=5 -> q4); R15 RC=0 in 2 rounds; leaf re-verified at baseline profile

### The discovery (re-derivation, zero new machinery)
The t409 DESIGN NOTE dropped the 2-absorbed shape y = 2^(s-1)*3^c*13^e*r3*C
because "splitting 2^(s-1) off the 2^s side needs knowledge of v2(C) - no
hC2 binder exists (lesson (z) cut it)". RE-DERIVED THIS TURN: the objection
is VOID in the r1_corner context:
  - extractR1's underlying extract2313 DOES supply ~2|C (it was merely
    underscore-discarded as unused); hoisted + threaded through extractR1.
  - 4|x gives 2 <= s via extractR1's ha2 (also previously underscore-unused).
  - C is ODD, so every coprimality side-condition of the re-cut atom
    G' = 2^(s-1)*3^c*C holds with NO v2(C) knowledge.
The absorption identity (s >= 2): phi(2^(s-1))*phi(r3)
  = 2^(s-2) * (2*13183*13182) = 2^(s-1)*13183*13182 = phi(2^s)*phi(13183^2),
since r3 - 1 = 2*13183*13182 EXACTLY. y != x unconditionally: cancellation
reduces it to r3 = 2*13183^2, i.e. 347556613 = 347582978 - false.
COVERAGE: kills EVERY k=2 world with ~r3|C - ANY e >= 1, NO q3/q4/e conditions
(strictly dominates the old q3/q4/e-split tree; lesson (u) "any e" confirmed).

### Python prechecks (zero Lean cost)
- absorbed-swap grid 200/200 (phi-equal + y != x, random s in 2..8, c in 0..4,
  e in 1..8, C = random 5..5000-prime products) + low-e boundary 3/3 (e=1,2,3).
  BUG IN MY FIRST phi FACTOR: dropped p^(a-1) for prime powers (200 "fails"
  were the bug, not the swap); corrected + sanity-asserted (phi(169)=156 etc).
- family A (q-1 = 13183*13182*13^j) j=5..12: ALL COMPOSITE - no new A carriers.
- A' (q-1 = 13183*12*13^j) j=45..60: ALL COMPOSITE - ladder picture unchanged;
  k>=3 e-coverage stays {4, 9, 13, 18, 28, 41}.

### Kernel (R15, one window, 2 rounds)
- NEW r1_kill_k2_absorbed (~120 lines): full existential k=2 kill, witness
  y = 2^(s-1)*3^c*13^e*r3*C. Hypotheses: hs2 (2<=s), hC (1<=C), hC2 (~2|C),
  hC13, hC13183, hCr3. NO he, NO hC3 (unused-binder discipline (z)/(ac)).
- residR1free k=2 branch TIGHTENED: q3|x AND (e=4 -> r3|x) AND (e>=5 -> q4|x)
  becomes q3|x AND r3|x AND (e>=5 -> q4|x). Removed worlds: exactly
  {k=2 AND e>=5 AND q3|C AND q4|C AND ~r3|C}. k>=3 branch unchanged.
- extractR1 STRENGTHENED: return gains ~2|C (hCC1 hoisted, shared by the
  2/13-freeness derivations); r1_corner obtain re-bound (ha2, hC2 now used).
- r1_corner Case B REWIRED: by_cases hr3C : r3|C FIRST. ~ branch -> absorbed
  kill (done). + branch -> hPf' (r3|x supplied) -> q3 kill / (Classical.not_imp
  -> e>=5 AND ~q4) -> j4 kill. Case A hP type updated to the new conjunct
  (vacuous proof unchanged). H8/shrink15/leaf text UNCHANGED (residR1free is
  referenced, not inlined; stub burden strictly smaller).
- r1: 4 errors (all in the new lemma) -> r2: RC=0, 0-byte log, 3m24s.
  Leaf re-verified: RC=0, warning profile IDENTICAL to t410 baseline
  (2 stub sorries at 185/204 + dupNamespace; 13s).
- LESSON (ao): the le_of_dvd-absurd pattern (prime | p^m -> prime | p ->
  prime <= p) only produces a contradiction for primes >= 5. For prime 2 and
  3^c: le_of_dvd gives 2 <= 3 (TRUE). Use the false literal directly:
  absurd (prime2.dvd_of_dvd_pow h) (by norm_num : ~ 2 | 3).
- LESSON (ap): h2p at m = s-1 leaves 2^(s-1-1); ring treats 2^(s-1-1) and
  2^(s-2) as DIFFERENT atoms. Normalize first: rw [show s-1-1 = s-2 by omega].
- LESSON (aq): lesson (af) RECURRED - unscoped rw [show s = (s-1)+1 by omega]
  rewrote BOTH sides (RHS s-1 -> s-1+1-1). Always conv_lhs-scope such rewrites.
- LESSON (ar): `norm_num at h4` on a false literal equation then `exact h4`
  can cascade into "No goals to be solved". Robust closer:
  have hne : ~(347556613 = 2*13183^2) := by norm_num; exact hne h4.

### The R1 corner case tree as it now stands
- k=2: ~r3|C -> ABSORBED kill [t411, ALL e]; r3|C: ~q3 -> q3 kill; q3 AND
  e>=5 AND ~q4 -> j4 kill; residual: q3 AND r3 AND (e>=5 -> q4) - THIN.
- k>=3: kdeep at j = e-1 prime: e in {4, 9, 13, 18, 28} kernel-primed ladder;
  e=4 residual r3|C; e>=5 residual (A' primes j=8/12/17/27 NOT kernel-primed,
  j=40 Python-only; norm_num deep-recursion dead at j=8, native_decide BANNED).
- Honest residual gate residR1free (kernel-stated, stub thirteen_deep8_world):
  [k=2: q3 AND r3 AND (e>=5 -> q4)] UNION [k>=3: (e=4 -> r3)].

Hygiene: compile_t411_r15_r1.log (first-error evidence, 4 errors),
compile_t411_r15_r2.log (final RC=0), compile_a014197_h2_t411.log (leaf
baseline) KEPT as evidence. No deletions (all Python inline, no probe files).
R15.lean + mirror re-synced (header comment-only t411 note; olean from r2).

PR poll (1x): #441343 (R13), #441344 (R14) still OPEN, no verdicts.

NEXT queue (t412+):
(1) residR1free k=2 residual attack: worlds are now q3 AND r3 AND (e>=5 -> q4).
    Parity obstruction (lesson (s)) says single-carrier for the 13183^2 world;
    family A j>=5 all composite (t411). Consider: A'-carrier swaps INSIDE the
    k=2 residual (r3/q3 dual-carrier structures), or 2-absorbed variants with
    OTHER A' primes (j=8 needs Pratt), or accept + move on.
(2) R2/R3/R4/R5 corners of resid134 (resid134rest) - four untouched corners.
(3) The eight 2029/24337/157 disjuncts + deep4_world (R8 Hdeep).
(4) Pratt-certificate route for the k>=3 ladder IF the residual needs it.
(5) PR poll once per turn (lefttosolve2/open-math-agents): #441343/#441344.

## Turn 412 (2027-01-02) - R4 CORNER KILLED (f=1 slice, unconditional smooth twin): r4_kill + r4_corner_kill + resid134rest2; H8-D1 strengthened; R15 RC=0 in 3 rounds; leaf re-verified at baseline

### The corner + the twin (queue item 2 from t411)
resid134 R4 = [27|x, ¬81|x, 19|x]. DISCOVERY: the SMOOTH twin
  phi(2^a * 3^3 * 19) = 2^(a-1)*324 = phi(2^(a+1) * 3^5)   (162*2 = 324 = 18*18)
kills the f=1 slice (19 EXACTLY ONCE, ¬19|D): witness y = 2^(a+1)*3^5*13^e*D.
NO new primes (no carrier-freeness gate beyond D's own), 13^e and phi(13^e*D)
kept INTACT as atoms, y != x unconditional (cancellation: 2*3^2 = 19, i.e.
18 = 19, false). Residual: 19^2|x (the f >= 2 twin search is OPEN).
DEAD ENDS banked: the "13-bump" twin 2^(a-2)*3^2*13*19^f <-> 2^a*3^3*19^f is
standalone-valid (a >= 3) but DIES when embedded - its 13 MERGES with x's 13^e
(multiplicativity breaks, phi ratio 936/864). The SAME merge kills R14's C3
family (19 <-> 27) here: 27 merges with x's 3^3 (phi(3^6) = 486 != 324).
R2/R3/R5 triaged: R3's 37-branch h=1 has a clean twin (2^a*3^2*7*37 <->
2^(a+2)*3^4*7, phi-core 2^(a+1)*324 both sides) - DEFERRED to t413; R3-49 /
R2 / R5 need deep carrier searches (342733<->13^5 twin fails when merged with
13^e; 553=7*79 has no odd twin; q_e = 24*13^(e-1)+1 probe: only e=7 PRIME
(9-digit, future norm_num candidate), e=4,5,6,8..12 composite).

### Kernel (R15, one window, 3 rounds)
- NEW r4_kill (f=1 smooth-twin kill) + r4_corner_kill (extract2313 -> c=3 via
  padicValNat_dvd_iff_le -> 19|C exactly once -> r4_kill).
- NEW resid134rest2 = R2 | R3 | [27|x, ¬81|x, 19^2|x] | R5 (R4 disjunct
  strengthened to the 19^2 residual). H8-D1 now references resid134rest2;
  shrink15-D1 rewired: rcases resid134 into R1/R2/R3/R4/R5; R4 by_cases 19^2:
  ¬ -> r4_corner_kill (partner); + -> resid134rest2. Leaf UNCHANGED (stub
  burden strictly smaller). resid134rest (old) kept for history.
- r1: 11 errors -> r2: 3 errors + 2 unused-binder warnings -> r3: RC=0,
  zero-warning, 3m22s. Leaf re-verified RC=0, profile IDENTICAL to t411
  baseline (2 stub sorries 185/204 + dupNamespace, 13s).
- LESSON (as): coprime_mul_right raises the RIGHT argument (same k on both
  sides); for Coprime (2^m * 3^n) D use Nat.Coprime.mul_left (the R14
  coprime_2313 pattern): Coprime a c -> Coprime b c -> Coprime (a*b) c.
- LESSON (at): lesson (ap) RECURRED - h2p leaves 2^(a+1-1); ring sees a
  different atom than 2^a. Normalize exponents (rw [show a+1-1 = a by omega])
  BEFORE the pow-successor step.
- LESSON (au): ¬4 ≤ c is NOT defeq to c < 4 - `rwa`/assumption fails on the
  negated-bound goal. Use Nat.lt_of_not_ge / Nat.le_antisymm + Nat.lt_succ_iff.
- LESSON (av): lesson (ae) RECURRED x3 - omega whnf-times-out (200000 hb) in
  pow-laden contexts (hxC : x = 2^a*3^c*13^e*C). Replacements: c=3 via
  le_antisymm; 1<=D via D≠0 + Nat.pos_of_ne_zero; 1<=a via
  Nat.le_trans (by norm_num : 1<=2) ha2.
- LESSON (aw): hand-counted Or-injections into a 4-way disjunction are
  error-prone (3 mismatch errors). Use `unfold resid134rest2; tauto` -
  structure-agnostic, always correct.
- LESSON (ax): r4_kill's he4/hD13 unused (phi(13^e*D) is an ATOM on both
  sides) - DROPPED, lemma stronger (lesson (z) recurred). r4_corner_kill's
  he4/hC13 underscored.

### Python prechecks
- Kill-B corrected grid 200/200 (phi-equal + y!=x) + boundary a=2/e=4 OK.
  FIRST grid run 0/200 was MY bug (y kept the 19: y = 2^(a+1)*3^5*13^e*19^f*D
  - the twin DROPS the 19); corrected y = 2^(a+1)*3^5*13^e*D passes.
- q_e = 24*13^(e-1)+1 (2-absorbed 13-swap carriers, R3-49/R5 futures):
  e=7 PRIME (9 digits), rest composite e=4..12.

Hygiene: compile_t412_r15_r1.log (11-error evidence), r2.log (3-error +
warnings), r3.log (final RC=0), compile_a014197_h2_t412.log (leaf baseline)
KEPT. No deletions (all Python inline). R15.lean + mirror re-synced.

PR poll (1x): #441343 (R13), #441344 (R14) still OPEN, no verdicts.

NEXT queue (t413+):
(1) R3 37-branch h=1 kill: 2^a*3^2*7*37 <-> 2^(a+2)*3^4*7 (clean twin, hand-
    verified; resid134rest2's R3 disjunct would strengthen to the h>=2 / 49
    residual) - SAME pattern as r4_kill, highest-value clean win.
(2) R4-19^2 residual twin search (f >= 2): carrier 229 (phi=228=2^2*3*19) for
    a=2/f=2 etc. - constrained search, or accept.
(3) R2/R5 deep carrier searches (553 no odd twin; 342733 merge-dead).
(4) The eight 2029/24337/157 disjuncts + deep4_world (R8 Hdeep).
(5) Pratt-ladder route for k>=3 IF needed.
(6) PR poll once per turn (lefttosolve2/open-math-agents): #441343/#441344.

## Turn 413 (2027-01-02) - R3 37-branch h=1 KILLED (smooth twin 2^a*3^2*37 <-> 2^(a+2)*3^4; 7^g stays in the D atom - NO separate 7-extraction): r3_37_kill + r3_corner_kill; resid134rest2-R3 refined to (49 ∨ 37^2); R15 RC=0 in ONE round; leaf re-verified at baseline

### The corner + the twin (queue item 1 from t412)
resid134 R3 37-branch, h=1 slice (37 EXACTLY ONCE, ¬37|D). SMOOTH twin:
  phi(2^a * 3^2 * 37) = 2^(a-1)*216 = phi(2^(a+2) * 3^4)   (4*54 = 216 = 6*36)
kills it: witness y = 2^(a+2)*3^4*13^e*D. KEY SIMPLIFICATION (lesson (ay)):
the twin only STRIPS the 37, so the rest (7^g * 13^e * D) stays as ONE ATOM -
NO separate 7-extraction, NO g/hg1/hD7 hypotheses at all (r3_37_kill binds
only a, e, D). D = 7^g*D_orig carries the corner's 7|x automatically. NO new
primes; phi(13^e*D) an ATOM on both sides (so no he1 needed - lesson (z)).
y != x unconditional: cancellation gives 2^2*3^2 = 37, i.e. 36 = 37, false.
Residual: 37^2|x (h >= 2) and the 49|x branch (g >= 2, no smooth twin found).

### Kernel (R15, ONE round - the pattern library is reliable)
- NEW r3_37_kill (f/h=1 smooth-twin kill, no g) + r3_corner_kill (extract2313
  -> c=2 via padicValNat_dvd_iff_le -> 37|C exactly once -> r3_37_kill; the
  corner's 7|x needs NO extraction).
- resid134rest2 R3 disjunct REFINED: (49|x ∨ 37|x) -> (49|x ∨ 37^2|x). H8-D1
  unchanged (references resid134rest2); shrink15-R3 rewired: rcases 49/37;
  37 by_cases 37^2: ¬ -> r3_corner_kill (partner); + -> resid134rest2. Leaf
  UNCHANGED (stub burden strictly smaller).
- r1 = RC=0 ZERO-WARNING (one round!). The r4_kill skeleton + ALL t411/t412
  lessons applied pre-emptively: Nat.Coprime.mul_left (as), exponent-normalize
  before pow-successor (ap/at), NO omega in pow-laden contexts (av: c=2 via
  le_antisymm + Nat.lt_of_not_ge; 1<=D via D≠0 + pos_of_ne_zero; 1<=a via
  Nat.le_trans), unfold+tauto for resid134rest2 membership (aw), unused
  binders dropped (ax/z: no he1/hg1/hD7). Leaf re-verified RC=0, profile
  IDENTICAL to baseline (2 stub sorries 185/204 + dupNamespace, 13s).
- LESSON (ay): ATOM-GROUPING - when a smooth twin strips exactly one prime
  factor (37 here), keep the remaining cofactor (7^g * 13^e * D) as a SINGLE
  atom: no per-prime extraction, no freeness hypotheses for the kept primes,
  phi(cofactor) identical on both sides. The cleanest formulation yet; r3_37
  _kill is strictly stronger than a g-parameterized version.

### Python prechecks
- R3-37-h1 twin grid 200/200 (phi-equal + y!=x) + boundary g=1/a=2/e=4 OK.
- Core sanity: phi(4*9*7*37) = phi(16*81*7) = 2592 (a=2) and phi(8*9*7*37)
  = phi(32*81*7) (a=3) ✓.

Hygiene: compile_t413_r15_r1.log (RC=0), compile_a014197_h2_t413.log (leaf
baseline) KEPT. No deletions (Python inline). R15.lean + mirror re-synced.

PR poll (1x): #441343 (R13), #441344 (R14) still OPEN, no verdicts.

NEXT queue (t414+):
(1) R4-19^2 residual (f >= 2) twin search: carrier 229 (phi(229) = 228 =
    2^2*3*19) for the a=2/f=2 cell etc. - constrained search, or accept.
(2) R3-49 branch (g >= 2): no smooth twin yet; try 13-bump / 2-absorption
    variants or the q_e = 24*13^(e-1)+1 family (e=7 prime, 9-digit).
(3) R2 (13183*7*79) / R5 (13^6 | 13^5*342733) deep carrier searches.
(4) The eight 2029/24337/157 disjuncts + deep4_world (R8 Hdeep).
(5) Pratt-ladder route for k>=3 IF needed.
(6) PR poll once per turn (lefttosolve2/open-math-agents): #441343/#441344.
