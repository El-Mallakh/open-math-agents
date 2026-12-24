t76 gate on bundle path (El-Mallakh).

Gate generator patched: imports audit_base_t76 + the 32 audit bundles (raw
table-shard imports dropped - audit_base carries plistAt/infoAt/rankOf +
compB/corrB + bridges, opened in the gate); the 16+16 instance-form comp/corr
emissions removed (880 bundle lemmas replace them, consumed via
all_range_eq_true + compB_true/corrB_true at compile round). Regenerated
433,059 bytes, all self-checks green (290 imports, 0 inline defs, lineage +
dispatch intact, 2 sorries).

The gate is now FULLY batch-ready: when the 32 bundle oleans + tail olean
land, gate compile starts with zero further code changes.

r8: 19.9 GB, slow climb in the heavy phase (r6 trajectory shape), 0 errors.
Audit batch chained behind it (~6h). PR poll (once): 0 open rejections.
