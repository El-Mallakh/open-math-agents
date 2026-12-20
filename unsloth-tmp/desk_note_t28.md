t28 desk note - oeis-a215486.R1.H2.R1.H2 (lease 93ca0f5f)

== WHAT LANDED THIS TURN ==
1. bandCRecDiv_stage.olean STAGED (.lake/build/lib/lean/, RC=0 in 28s, 2.6MB).
   t27 queue item 1 CLOSED - FacTableAll + downstream wiring can import it.
2. The stalled certificate batch chain is RESTARTED END-TO-END via new
   run_chain_t28.sh (gated, idempotent, background task): A t385 gapCheck
   36 chunks -> B t386 facP smoke + 32 chunks (-o staged) -> C 36 fac parts
   (fac_part_XX copied to root as facTablePart_XX to bridge the FacTableAll
   import name) -> D FacTableAll (0 sorries since t26) -> E t384 wall-victim
   audit rerun.
3. STAGE A COMPLETE: 36/36 RC=0 in 8m16s, every log ZERO bytes - all 14,243
   gapCheckBool per-node certificates kernel-proved and fully clean.
4. STAGE B: smoke chunk RC=0 in 153s zero bytes; at note-write time 3/32
   chunks RC=0 (~280s each, zero-byte logs), 32-chunk batch in flight at
   -P 3 (3 lean x ~6.4GB, 72GB free at launch - no memory-wall pressure).
   Stages C/D/E fire autonomously on success; abort gates protect the chain.

== HONEST ASSESSMENT ==
The a215486 leaf now has every computational certificate kernel-proved or
in flight: bandCRecDiv_sound (t27, RC=0), gapCheckDiv_sound (t26, RC=0),
14,243 gap-node certificates (t28 stage A, RC=0), facP prime certificates
(in flight). FacTableAll.lean is sorry-free; its compile is gated only on
the batch landing. Remaining open step after stage D: the wiring swap
(bandCRec rootRuns -> bandC_rootRunDiv x2 + split-cert rebuild + 2
native_decide rootRuns -> leaf closure). No known mathematical risk left
in the swap - it is plumbing between two already-proved components.

== NEXT QUEUE ==
1. Verify chain completion: chain_t28.log + RESULTS386/RESULTS_parts/
   RESULTS_tail.txt; diagnose any non-RC=0 chunk from its gen/logs file
   (30-byte log = wall victim, rerun at lower -P).
2. Wiring swap + split-cert rebuild -> RC=0 leaf -> PR/verdict prep.

Commit b720930a77d (branch oma/handoff-2026-12-11): runner + chain logs +
stage-A/B evidence + olean-stage log + NOTES t28 + desk_note_t27.
