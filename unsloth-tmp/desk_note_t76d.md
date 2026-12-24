t76 design lock (El-Mallakh) - comp/corr audit design DECIDED after the cost ladder.

1) Bool-arith verdict: 4096-span bool probe 3m14s vs decide-in-all 3m10s -
bool predicates buy NOTHING; ~24ms/case is the per-case kernel floor (same
order as the lineage decides). The full 258k-case file timed out at 25m.

2) Bridge probe GREEN (12.9s): compB_true/corrB_true validated - Bool->Prop
conversion works (simpa reduction + Nat.dvd_of_mod_eq_zero; && left-assoc;
explicit statement form, no let-bound e).

3) LOCKED DESIGN: 4096-case .all-bool spans, 880 lemmas, 32 bundle modules,
-P 4 resumable batch (~24h kernel / ~6h wall), chained after tail r8 (memory
wall). Total audit 3.6M cases is the irreducible sieve-audit cost - X=1.8e6
fixed by the merged reduction.

4) Tail r8 healthy (12 GB, sole job, log clean, ~2h expected). Gate
generator bundle patch is the next code task after r8.

PR poll (once): 0 open rejections.
