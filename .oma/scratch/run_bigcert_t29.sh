#!/bin/bash
# run_bigcert_t29.sh - the two big clamped rootRuns (t16 queue item 4) as a gated pair.
S="C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
R="/c/fc/formal-conjectures"
cd "$R"
LOG="$S/gen/logs/bigcert_t29.log"
log(){ echo "[bigcert $(date '+%m-%d %H:%M:%S')] $*" >> "$LOG"; }
log "=== start (unclamped OOM pair, clamped retry) ==="
start=$(date +%s)
timeout 21600 lake env lean "$S/bandC_elimDiv_bigcert_t29.lean" > "$S/compile_bandC_elimDiv_bigcert_t29_r1.log" 2>&1
rc=$?
echo "bandC_elimDiv_bigcert RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/compile_bandC_elimDiv_bigcert_t29_r1.log")" >> "$S/gen/logs/RESULTS_bigcert_t29.txt"
log "done RC=$rc"
echo BIGCERT_T29_DONE
