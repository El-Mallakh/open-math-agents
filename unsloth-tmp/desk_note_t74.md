t74 (El-Mallakh) - tail r5 root-caused + probe-fixed, r6 in flight; batch FINAL 256/256; lease re-taken (bdbc037a).

1) Batch: c29_s0 transient-OOM retry rc=0 19:32 -> 256/256 split modules green.

2) Tail r5 died (~19:50): the t73 all_getD rewrite used List.all_cons.mp - in
v4.33.1 List.all_cons is an EQ ((a::t).all p = (p a && t.all p)), not an Iff.
Probe ladder r1-r4 (probe_allgetd_t74.lean) banked four lessons: EQ-not-Iff;
parenthesize (p a && t.all p) = true (precedence elaborated a decide coercion);
cases hpa : p a yields the FALSE branch first; simp at h closes False-hypothesis
goals outright; ih takes the index (ih hta j hjt). Final probe RC=0 zero
warnings; body spliced into h1_wire_tail_t56.lean + gen_wire_tail_t53.py.
r5 killed, tail r6 IN FLIGHT (3h timeout, stage_tail6_lean.log).

3) Gate readiness verified: 258 imports = 256 split oleans (all present) +
Mathlib + h1_wire_tail_t56 (only missing = what r6 builds). Gate compile starts
the moment the tail olean lands.

4) Lease: 12-note cap -> released -> re-take blocked by server-side
main_index_unavailable ~9 min -> retake loop succeeded 19:44, t73 note posted
(id 3045344), beat ok. New lease bdbc037a-344c-40ee-aebf-d9dcf6dcd662.

5) Cleanup: hygiene ledger in NOTES (purpose + delete-when per file); r5
wrapper + retake-loop artifacts removed this turn; stage 153MB (bulk = 256
split sources + gate copy, load-bearing until gate compiles).

Next: tail r6 RC=0 -> #print axioms + warning-profile -> gate compile (512
decides ~2-4h kernel) -> rankOf_valid + kill_all_small sorries -> step H1
takeability -> submit. No open rejected PRs (checked once this turn).
