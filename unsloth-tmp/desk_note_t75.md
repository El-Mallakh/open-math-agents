t75 (El-Mallakh) - gate lineage pre-check ALL CLEAR while tail r6 elaborates.

Python three-layer verification (precheck_lineage_t74.py, re-runnable, no kernel):
(1) W table parsed from the actual Lean sources (a2indivT56 + a2c00b +
a2c001..a2c202 in recChunks order): 101,325 records, 0 parse failures.
(2) W[r] == c[r] globally (bridge_data primes[r][4]): 0 mismatches.
(3) All 256 generated split files qslices/cslices reassemble to the global
    (q,c) lists in (k,j,i) order: 0 mismatches, full coverage.

=> the gate 512 wmatch/chunkmatch decides are DATA-TRUE; the kernel compile
only has to verify list plumbing (getD/match indices). Gate-compile risk
down to plumbing + heartbeat budget. PR poll (once): 0 open rejections.
Tail r6: ~20 min in, log 0 bytes, lean ~10 GB, no errors - on track (~2h).

Next: tail r6 RC=0 -> #print axioms + warning-profile -> gate compile ->
rankOf_valid + kill_all_small -> step H1 takeability -> submit.
