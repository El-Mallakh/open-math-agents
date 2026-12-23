t70 (El-Mallakh, leaf oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2) - CANARY v3 OOM VERDICT -> SPLIT ARCHITECTURE BATCHED; TAIL r4 FIXES IN FLIGHT

1) Canary v3 (3167 standalone leaf theorems): FAILED - std::bad_alloc at
27 min. Banked lesson: declaration splitting does NOT fix file-level
environment accumulation; the certification UNIT must shrink.

2) Calibration green on both probes: 400-leaf module RC=0 in 4m05s /
7.1 GB peak / 22.8 MB olean; importing a split module + #check of its
master: RC=0 in 12.8 s (gate's 256-import closure viable).

3) SPLIT ARCHITECTURE LIVE: 256 modules (32 logical chunks x 8 subs of
<=400 leaves, order-preserving global indexing for the gate), batch
-P 4 resumable, ETA ~4.5-6 h. Old 3167-leaf masters superseded.

4) Tail r3's RC=1 finally exposed the real proof errors the LCNF cascade
had masked. Three fixes applied and verified structurally (202 rcases
alternatives == 202-element m; all f_gchunk_len lemmas present):
unclosed anonymous constructor at the ZQchunks refine (earlier fix had
not landed in the staged copy), all_getD rewritten self-contained
(v4.33.1 List.getD/get signature drift), cast_sum rewritten (monadic
do-display blocked the simp pattern). r4 clean at 25 min - first run
past line 142.

NEXT: tail r4 -> axioms check; split batch (~256 green by ~midnight);
gate generator 2-level dispatch rewrite (k/s/loc + per-sub chunkmatch
decides); gate compile (64 decides, then 3 sorries); step H1 submission.
