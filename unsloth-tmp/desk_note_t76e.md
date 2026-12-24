t76 audit pipeline staged (El-Mallakh).

1) audit_base_t76.lean BUILT (RC=0, 26s): shared defs (plistAt/infoAt/rankOf
from table shards) + compB/corrB + probe-validated bridges + range bridge
(List.all_eq_true EXISTS in v4.33.1). Single source of truth for gate+bundles.

2) 32 bundle modules emitted (880 lemmas = 440 comp + 440 corr spans of 4096
over [7,1.8e6)). CANARY RC=0 3m07s / 2 lemmas (~93s/lemma, on estimate).

3) batch_audit.sh (-P 4 resumable, ETA ~6h wall) CHAINED behind tail r8
(memory wall). r8 healthy: 17.9 GB, at the 69,632-byte warning point (same as
predecessors), 0 errors, ~45 min in.

Pipeline: r8 (~1.5h) -> audit batch (~6h) -> gate comp/corr patch (bundle
imports + bridges) -> gate compile -> 2 sorries -> H1 submit.

PR poll (once): 0 open rejections.
