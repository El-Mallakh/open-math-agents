t72 (El-Mallakh): GATE DISPATCH REWRITE for the split architecture - done + probe-validated.

Work this turn:
- gen_gate_assembly_t57.py rewritten: 256 split-module imports (assert covers all
  101325 nodes); 256 chunkmatch decides (per-sub-file base k*3167+j*400); NEW 256
  wmatch decides bridging the tail W-table to certificate c-constants as exact
  Rationals (machine-checkable form of "W(i) = U_i exact"); NEW master_dispatch
  (k-chain x j-chain = 256 generated leaves); log_le_W is now a PROOF - and its
  old (W r : Nat) RHS ascription was a latent type error (W : Q, no Q->N cast),
  fixed to (W r : R). Sorries down to 2 (rankOf_valid, kill_all_small).
- Two probes green before touching the gate: probe_dispatch_t72 (54 s) and
  probe_dispatch2_t72 (2m51s, full k=0 chain, W-free variant). Banked lessons:
  (1) bounded-decide over getD chains dies at default maxRecDepth 512 -> every
  lineage decide carries set_option maxRecDepth 200000; (2) master's P (and
  dfltN) are defs - simp only [P, dfltN] before rw; (3) LHS base+i vs goal r ->
  isolated-have assembly (rw [hbi.symm] inside a private have, then rw once).
- gate_kill_t57.lean regenerated (15.7 MB) with structural self-checks all green;
  mirrored to scratch. Compile gated on: 256 split oleans + tail olean.

Assessment: the last generator-side unknown before the gate compile is now
closed; remaining risk concentrates in (a) wmatch decide outcomes (data referee)
and (b) the two sorries' assembly rounds. Both are compile-round work, not design.

Jobs: split batch 77/256 rc=0 at 18:39, pace ~3/min (ETA ~19:40). Tail r4 still
elaborating, linter-only warnings so far.

Next queue:
1. batch 256/256 -> olean inventory check.
2. tail r4 RC=0 -> #print axioms + olean stage.
3. wmatch spot-check probe (x2 sub-files) as soon as the tail olean exists.
4. gate compile: comp/corr decides (measured), then 512 lineage decides
   (~2-4 h kernel), then rankOf_valid + kill_all_small sorries.
5. step H1 takeability re-check -> submit H1 proof.
