t76 (El-Mallakh) - gate table wall + sharding fix; memory-wall incident diagnosed; tail r7 chained.

1) 3-probe verdict: the gate 15MB of inline table literals (1.8M numerals) is
the wall - defs-only with ZERO decides also timed out (600s); decides are NOT
the bottleneck. 440-block shard: RC=0 in 1m43s. Fix: 8 info + 1 prime table
modules (emit_table_shards_t75.py), gate will import them (split pattern).

2) Emitter bug fixed: implicit string-literal concatenation merged the join
separator into the namespace line (first def glued). Shards verified:
440/436/198 defs, clean namespaces.

3) MEMORY-WALL KILL: tail r6 died 20:41 rc=1 at 72 GB - my table batch (20:34)
concurrent with tail climbing 42->72 GB drove the box to 0.45 GB free; the
"olean.private read failures" were thrash symptoms, not cache corruption.
Refined lesson banked: never batch while a heavy job >50 GB; chain instead.

4) Current chain (all resumable, logged): tables compiling clean post-chain
(c4 rc=0) -> CHAIN_TABLES_DONE -> tail r7 auto-launches (same file; r6 died
externally) -> stage_tail7_lean.log, 4h timeout. On r7 RC=0: #print axioms +
warning-profile -> gate generator table-import patch -> comp/corr cost probe
on imported tables -> gate compile.

PR poll (once): 0 open rejections. Next turn: verify tables 9/9 + r7 health.
