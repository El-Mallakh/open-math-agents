#!/usr/bin/env bash
# t77 PIPELINE RECOVERY CHAIN: tail r9' (solo) -> audit bundles b2..b31 (-P 2).
# PURPOSE: the t76 chain (r9 + batch restart) died with the studio session ~01:05
#   Dec 24, after b0/b1 oleans landed (01:04). This relaunches the two remaining
#   stages SERIALLY: stage 1 = tail compile (r6/r7/r8 OOM history; the 202-bullet
#   fix is verified in the staged source; launched solo with ~66 GB free);
#   stage 2 = the 30 remaining sieve bundles (~45 min/module serial estimate ->
#   ~11 h at -P 2), independent of the tail, run regardless of stage-1 RC.
# DELETE WHEN: both stages are logged in NOTES (tail RC + bundle RC table) -
#   same rule as the t76 ledger entries stage_tail9.sh / batch_audit2.sh.
set -u
FC="/c/fc/formal-conjectures"
S="/c/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
cd "$FC" || exit 9
echo "[chain t77 start $(date -Is)]"
rm -f "$S/TAIL9_DONE" "$S/BATCH2_DONE"
echo "[tail r9' start $(date -Is)]"
timeout 21600 lake env lean "$FC/scratch_stage/h1_wire_tail_t56.lean" > "$S/stage_tail9_lean.log" 2>&1
trc=$?
echo "[tail r9' RC=${trc} $(date -Is)]" | tee -a "$S/stage_tail9_rc_t77.log"
touch "$S/TAIL9_DONE"
echo "[bundles b2..b31 -P2 start $(date -Is)]"
seq 2 31 | xargs -P 2 -I{} bash "$S/run_bundle_t77.sh" {}
echo "[bundles end $(date -Is)]"
touch "$S/BATCH2_DONE"
echo "[chain t77 end $(date -Is)]"
