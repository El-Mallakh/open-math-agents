t76 probes (El-Mallakh) - comp/corr cost ladder banked; gate parse bug fixed; r8 chained.

1) comp/corr decide cost on imported tables: instance-form bounded-forall
DIES bad_alloc (16384 file @18min; 112500 single @30.7GB). .all Bool-fold
form: 4096 RC=0 3m10s (~46ms/case), 16384 >10min (linear ~13min), 112500
dies. Mega-spans infeasible in both forms - the per-case decide-instance
evaluation is the wall. Bool-arith form (pure Nat cmp+mod, no inner decide)
probing now - verdict picks the design (bridge + Prop spans vs small-span
.all bundles at -P 4).

2) Gate parse bug fixed en route: two consecutive /-- docstrings before def
infoChunks = orphan-docstring error; generator emits plain -- comments now.
Gate regenerated 441,294 bytes, self-checks green.

3) Tail r7 killed 21:18 rc=127 bad_alloc - MY probe contention (3-4 concurrent
leans while r7 climbed), NOT a code error. Lesson banked (twice now): chain
probes behind heavy jobs. r8 chained (fires when lean count hits 0, after the
bool probe), 4h timeout.

PR poll (once): 0 open rejections. Next: bool-probe verdict -> comp/corr
design lock -> r8 (sole job ~2h) -> axioms -> gate compile.
