#!/bin/bash
# t384 batch: compile all 88 Pocklington chunks, 6-way parallel. (v2: export S)
export S="C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
cd /c/fc/formal-conjectures
mkdir -p "$S/gen/logs"
: > "$S/gen/logs/RESULTS.txt"
export PATH
ls "$S"/gen/gen_t384_*.lean | xargs -P 6 -I @ bash -c '
  b=$(basename "@" .lean)
  b=${b%.lean}
  start=$(date +%s)
  timeout 7200 lake env lean "@" > "$S/gen/logs/$b.log" 2>&1
  rc=$?
  echo "$b RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/$b.log" 2>/dev/null)" >> "$S/gen/logs/RESULTS.txt"
'
echo BATCH_DONE
sort "$S/gen/logs/RESULTS.txt" | awk '{print $2}' | sort | uniq -c
