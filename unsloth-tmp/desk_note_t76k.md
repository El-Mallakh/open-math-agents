t76 late (El-Mallakh) - r8 OOM root cause KILLED; r9 in flight; batch restarting at -P 2.

1) r8 autopsy: INTERNAL PANIC out of memory in the f_gchunk region - root
cause = f_zq_layout's 202-alternative `first |` backtracking chain (each
failed exact unified two distinct 500-record gchunk lists; 183/202
alternatives dead). Fixed: 202 per-goal bullets (instant, zero backtracking)
- file + generator (+ the generator's missing refine closing bracket, a
regeneration hazard).

2) Audit batch: b2 OOM + b3 segfault under pure -P 4 synchronized spikes;
all workers killed for the memory wall. Restart chained at -P 2 (~60 GB
peak, ~12h) behind TAIL9_DONE.

3) M-table infrastructure BUILT: 2 shards RC=0 (142,857 entries), audit_base
rebuilt RC=0 (mAt/divisible/divB; 280-entry list programmatically verified
after catching my own hand-typing slip + bracket corruption). Emitter deleted
per ledger.

4) r9 in flight (solo, clean at first check). Pipeline: r9 -> batch restart
-> mdiv/mcap bundles -> kill_all_small -> gate compile -> H1 submit.

PR poll (once): 0 open rejections.
