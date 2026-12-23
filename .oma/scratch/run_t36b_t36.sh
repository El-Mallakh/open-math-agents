#!/bin/bash
# run_t36_t36.sh - guarded-replica bigcert: same two skeleton eliminations as
# t29 but through bandCRecDivP/gapCheckDivG (VM-instant per t35 cost model).
S="C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
R="/c/fc/formal-conjectures"
cd "$R"
LOG="$S/gen/logs/t36.log"
log(){ echo "[t36b $(date '+%m-%d %H:%M:%S')] $*" >> "$LOG"; }
log "=== start guarded bigcert r2 (4h window) ==="
start=$(date +%s)
timeout 14400 lake env lean "$S/bandCRecDivG_stage_t36.lean" > "$S/compile_bandCRecDivG_stage_t36_r2.log" 2>&1
rc=$?
echo "t36b RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/compile_bandCRecDivG_stage_t36_r2.log")" >> "$S/gen/logs/RESULTS_t36b.txt"
log "done RC=$rc"
echo T36_DONE
