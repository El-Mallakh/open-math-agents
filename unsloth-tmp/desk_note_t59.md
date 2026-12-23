t59 (El-Mallakh, lead): fileA2 staging root cause FOUND, probe-validated, patched in place.

RE-DIAGNOSIS: the original stage_fileA2.log failure was never the nd004/OOM story. The
single deterministic error is `cert_fileA2_t52.lean:15213:4: maximum recursion depth` =
the head of `def a2c00b : List (Nat x List Nat x Nat)`. All 10 giant node theorems
(f_a2_rnd/nd000-004) already carry the option pair and elaborate clean.

MECHANISM: the 203 a2c*b defs (500 tuples each; 101,320 tuples / 137,416 indices total)
carry NESTED list literals - per-tuple index lists up to ~1200 elems. List-literal
elaboration nests List.cons applications; depth blows past the DEFAULT maxRecDepth 512.
Flat defs (489 yb*/cb* List Nat defs at 500 elems, yblocks/cblocks identifier lists) are
fine - no errors before line 15213 in the original run.

PROBES (sandbox/probe_a2c00b, pure core, run safely beside inject at 23GB WS / ~50GB
free of 128GB): v1 as-is -> exact repro; v3 maxRecDepth 10000 -> still fails; v2
maxRecDepth 2000000 ONLY -> passes recursion but hits the heartbeat wall `(deterministic)
timeout at LCNF simp`; v4 = maxRecDepth 2000000 + maxHeartbeats 64000000 (the generator's
own BUMP pair) -> RC=0 CLEAN.

ACTION: backup cert_fileA2_t52.lean -> .bak_t59; inserted the BUMP pair before all 203
`def a2c` lines IN PLACE (maxRecDepth lines 416 -> 619; 620 theorems intact). Patched
gen_fileA2_t52.py at both def-emission sites with a LESSON comment. The t58 corrected
waiter (bg-akega2n4, powershell pid-polling) compiles the same path post-inject, so it
picks the patched file up automatically - no re-launch needed.

LESSON (bank): nested list literals inside a DEF hit default maxRecDepth 512 during
elaboration - BUMP is mandatory on the def itself, not only consuming theorems; raising
maxRecDepth alone just moves the failure to the LCNF-simp heartbeat wall - raise both
together; always probe one def standalone before recompiling a 5.8MB file.

STATE: inject pid 17720 still compiling (CPU 5084 -> 5250s between checks, WS 23.2GB,
only lean process alive). Waiter polls every 60s.

NEXT: read stage_fileA2_retry.log for RC_FILEA2_RETRY2. If 0 -> tail -o stage ->
full32x32 + FileB + dualsum -o -> gen_gate_assembly. If nonzero -> new failure class
expected (kernel-level depth on a2c rfl theorems; elaboration is fixed); fallback =
50-element sub-defs per chunk + per-subdef .all theorems + append-combine lemma.
Resume wire runner (chunk staging) once RAM frees.
