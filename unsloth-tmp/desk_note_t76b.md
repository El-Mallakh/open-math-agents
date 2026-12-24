t76 close (El-Mallakh) - tables 9/9 green + gate regenerated 35x smaller; tail r7 running solo.

1) Table sharding fix FULLY WORKS: 9/9 shards green (~1-2 min each at -P 2).
2) Chain worked as designed: CHAIN_TABLES_DONE -> tail r7 auto-launched, sole
job on the box now (memory-wall rule respected), log clean.
3) Gate generator patched + regenerated: gate_kill_t57.lean 441,328 bytes
(was 15.7 MB). plistAt/infoChunks now read the imported shard modules;
self-check all green (9+256+1 imports, 0 inline literals, 512 lineage
decides, 32 comp/corr, dispatch chain, 2 sorries).
4) Ledger applied: emitter + 4 probe .lean files deleted (conditions met).

Next: r7 (~2h) -> axioms + warning-profile -> comp/corr cost probe on
imported tables (one 112,500-case decide; re-chunk spans if >5min) -> gate
compile -> 2 sorries -> H1 submit. PR poll (once): 0 open rejections.
