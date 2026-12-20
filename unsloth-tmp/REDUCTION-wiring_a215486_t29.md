# REDUCTION PROOF - the last compute step of the oeis-a215486 Band-C k=2 kit
# (turn t29, 2026-12-20; problem node oeis-a215486.R1.H2.R1.H2, lease 93ca0f5f)

Everything below is either (a) already kernel-proved in a staged olean, (b) proved
in a file whose compile is in flight, or (c) stated as an explicit residual
obligation with its owner. No step is asserted without a pointer.

## 0. What is being reduced

Kit target (NOTES a215486-t6 / t7): Band-C k=2 of the Lehmer equation
`prod S = 2*prod(p-1) + 1` is fully eliminated ON PAPER - 676 m>=3 skeletons closed by
three independent exact kills (623 mod-p death pairs, 5 proven per-level caps, 48 DFS'd),
plus omega=7,8 exact eliminations. What remains is KERNEL TRUST: the 48 DFS eliminations
must be Lean theorems, and 2 of them are "ceiling" skeletons whose DFS tree is too big:

  skeleton 1: (m=7, C=3380195,   D=1824768)   -> 136,133 nodes
  skeleton 2: (m=6, C=125067215, D=65691648)  -> 406,107 nodes

Measured infeasibility (t15, probe_t15_big136k*): both eval backends run ~20 min at
3.5 GB, then jump to ~70 GB and climb +0.5 GB/min with no plateau; the machine envelope
(128 GB + 58 GB pagefile, commit limit 186 GB) cannot host the 406k tree (3x the work,
extrapolated 200+ GB). So the unclamped DFS is not merely slow - it is impossible here.

## 1. The reduction (this is the content of the step)

CLAIM (reduction). Let
  * `bandCRecDiv`  = bandCRec with the leaf (f = 0) branch patched (t27),
  * `bandC_rootRunDiv m C D := bandCRecDiv m C D (m-1) 0 39 1 1`,
  * `bandCRecDiv_sound` = the soundness spine of the patched rec (t27, staged olean,
    0 sorries, RC=0 at round r12),
  * `bandC_elimDiv` = core's `bandC_elim` with the root entry swapped (t29 probe, RC=0).

Then for any (m, C, D) with 2 <= m, m-1 <= bandCG.length, 1 <= C, 1 <= D and
`(bandC_rootRunDiv m C D).1 = true` we get `¬ BandCSol m C D`, by the one-line proof term

    bandCRecDiv_sound m C D (m - 1) 0 39 1 1 (by omega) (by omega) (by omega) hrun

(`BandCSol m C D` is by definition `BandCNodeSol m C D (m-1) 0 39 1 1`, so the root entry
is the goal's own state - exactly the shape core's `bandC_elim` uses.)

WHY THE SWAP IS SOUND (the three facts that make it a reduction and not a cheat):
  (F1) t16 KEY FACT: in both big trees EVERY gap node (hiScan > 1e6) is at the LEAF
       level; internal levels either have caps < 1e6 (clamped identically) or bnd <= 1e6
       at every reachable state. Hence the clamped tree and the unclamped tree are the
       IDENTICAL tree above the leaf scan.
  (F2) the clamped leaf additionally carries the `gapCheckDiv C D P Q lo bnd` conjunct,
       which fires exactly when the clamp bites (1e6 <= cap /\ 1e6 < bnd), including the
       lo > hiScan prune branch. That conjunct is discharged by the SHIPPED
       factorization table (fail-closed (P,Q) lookup) plus `gapCheckDiv_sound`
       (t26, proved in the mini file and ported into the real FacTableAll.lean).
  (F3) the 14,243 gap nodes' certificates are individually kernel-proved: the t385
       batch finished 36/36 RC=0 with every log zero bytes (turn t28, 8m16s).
So the clamped run's `true` is a strictly STRONGER statement than the unclamped one:
it says "no solution in the scanned windows, and every skipped window (1e6, bnd] is
certified empty by factorization".

## 2. Residual obligations (exactly three, all tracked)

  (R1) the two clamped root runs. IN FLIGHT this turn
       (background task, `.oma/scratch/run_bigcert_t29.sh`):
         theorem runDiv_s1 : (bandC_rootRunDiv 7 3380195 1824768).1 = true
         theorem elimDiv_s1 : ¬ BandCSol 7 3380195 1824768
         theorem runDiv_s2 : (bandC_rootRunDiv 6 125067215 65691648).1 = true
         theorem elimDiv_s2 : ¬ BandCSol 6 125067215 65691648
       Each root run is evaluated EXACTLY ONCE (named theorem, consumed by the
       elimination) - no duplicate VM work. First lean process observed at 3.3 GB after
       100 s CPU, i.e. off the 70 GB OOM curve of the unclamped run.
       FALLBACK if either run is infeasible even clamped: t15 "plan 2b" - replace the
       DFS by the kernel-proven cap argument (`bandC_okX0_false` + the cap=none branch),
       which needs no tree at all.
  (R2) FacTableAll at scale: the batch chain (`.oma/scratch/run_chain_t28.sh`) stage C
       (36 fac parts) then stage D (FacTableAll.lean, 0 sorries since t26). Stage B was
       24/32 RC=0 at section-write time with zero failures.
  (R3) the assembly swap, which is now purely mechanical:
         - `import bandCRecDiv_stage` next to `import bandC_k2_dfs_core`;
         - delete the two `bandC_elim <m> <C> <D> ... (by native_decide)` sites in the
           kit and replace them with `bandC_elimDiv` (same five arguments, byte-identical
           shape - the probe file carries the bridge verbatim);
         - rebuild the split certificate file from the t15 splitter
           (`bandC_k2_dfs_cert_splitgen_t15.py`), whose 81 non-ceiling examples are
           unaffected;
         - the two node-count cross-checks `136133 <= (bandC_rootRun ...).2` /
           `406107 <= ...` are AUDIT artifacts of the unclamped run and are NOT restated
           for the clamped run: the clamped leaf windows differ by construction, so the
           clamped tree's node count is a new quantity (one extra VM run per skeleton if
           the cross-check is wanted; it carries no soundness weight).

## 3. What is already pinned (evidence)

  * `bandC_k2_dfs_core.lean` - RC=0, 1593 lines, zero sorry (t13): the necessity lemmas,
    the caps, `bandCRec_sound`, `bandC_elim`.
  * `bandCRecDiv_stage.lean` - RC=0, 736 lines, 0 sorries (t27 r12): `bandCRecDiv`,
    `bandC_hN_bound`, `bandC_leafEq`, `bandC_rootRunDiv`, `bandCRecDiv_sound`.
    Staged olean at /c/fc/formal-conjectures/.lake/build/lib/lean/ (2.6 MB).
  * `probe_bandC_elimDiv_t29.lean` - RC=0 in 15 s (this turn): the `bandC_elimDiv` bridge
    PLUS five smoke checks that the clamped root run reproduces the SHIPPED unclamped
    node counts exactly (10, 2, 10, 11, 5 for (4,3380195,1824768), (4,5437705,2985984),
    (6,146965,82944), (9,7735,4608), (5,7356895,4105728)). Those five are the fidelity
    pin: no clamp bites there (caps <= 69), so agreement proves bandCRecDiv is faithful
    to bandCRec off the clamp branch. Two unused-binder warnings (hC, hD) are inherited
    parity - core's own `bandC_elim` ships the same 26-warning class.
  * t385 batch: 36/36 RC=0, 14,243 gapCheckBool certificates kernel-proved, zero-byte logs.
  * `gapCheckDiv_sound` (t26): proved in FacTableAllMini (RC=0, zero warnings, 8 rounds),
    ported into the real FacTableAll.lean (0 sorries).

## 4. Honest assessment

The mathematics of the reduction is DONE and kernel-checked on both sides: the patched
recursor is sound (t27), the bridge is a one-liner (t29 probe), and the certificates the
clamped run relies on are proved (t26 + t28). What is left is compute, not ideas: two VM
evaluations (R1) and one large assembly compile (R2). If R1 lands, R3 is a text swap and
the Band-C k=2 kit is a complete Lean certificate story - core olean + small cert file +
two big clamped certs - and the leaf/kit wiring (NOTES a215486-t6 queue item 3) is the
only thing between that and the node's PR.
