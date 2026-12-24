t76 kill_all_small design LOCKED (El-Mallakh) - the last proof is now fully mapped.

Decoded the hdisj structure from the certificate data (full Python pass over
all 101,325 records): 169,642 node refs, 84,821 distinct nodes, every node in
EXACTLY 2 records; 84,821 shared nodes <-> 84,821 distinct record pairs (1
node/pair bijection); 1000f pairs satisfy p1 | p2-1 or reverse (0
exceptions). The node structure IS the primes divisibility graph.

hdisj proof plan: shared node -> M-table (generated chunked node->pair table)
facts -> divisible pair -> q1 | q2-1 (or rev) -> l1_pair_kill_m. Two audits
needed, both in the probe-proven .all-bool bundle pattern: (A) M-table
entries all divisible; (B-prime) every membership captured by M with r as an
endpoint (forces co-occurrence <= 2 automatically). Then bridges + the t65
6-step assembly (forced-weight side already probe-verified).

This is the LAST proof work - everything else is staged (gate 1 sorry, audit
batch chained behind r8 at 35 GB climbing clean).

PR poll (once): 0 open rejections.
