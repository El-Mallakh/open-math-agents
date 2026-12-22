t41 (El-Mallakh) - t37 batch OOM triage: root cause found, -P 2 + auto-retry, first re-runs GREEN

Diagnosis: the launched batch was dying wholesale - bad_alloc/RC=127, "INTERNAL PANIC:
out of memory", and "failed to read X.olean" on oleans that demonstrably exist. One
root cause: -P 4. A single native_decide chunk peaks ~18.6GB; four concurrent spike
past free RAM, and under that pressure even mmap'd olean READS fail (memory
exhaustion masquerading as I/O error).

Fix: runner now -P 2 (128GB box, ~35GB steady-state headroom) wrapped in up to 5
passes - OOM-killed chunks never enter .done37.txt so they retry automatically;
resume semantics unchanged. Stale pre-STAGE-export result lines archived to
RESULTS37.stale_t40. Batch relaunched: bg-cz3z579m.

Validated: s1_0001/0002/0003 - each had failed under -P 4 - now RC=0 at 222/252/221s.
Memory plateaus, free RAM flat. 4/447 green; ETA ~15h (overnight, self-retrying).
Commit 09c0077215c (NOTES t41 + runner + archive). Lesson banked: on this box lean
native_decide parallelism is RAM-bound, not CPU-bound; cap -P at 2.
