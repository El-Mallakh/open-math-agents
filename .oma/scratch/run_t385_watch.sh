#!/bin/bash
# wait for the t384 Pocklington batch to finish (88 results), then run the t385 gapCheck batch.
S="C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
while [ "$(wc -l < "$S/gen/logs/RESULTS.txt" 2>/dev/null || echo 0)" -lt 88 ]; do sleep 60; done
echo "T384 batch complete: $(sort "$S/gen/logs/RESULTS.txt" | awk '{print $2}' | sort | uniq -c | tr '\n' ' ')"
cd /c/fc/formal-conjectures
mkdir -p "$S/gen/logs"
: > "$S/gen/logs/RESULTS385.txt"
ls "$S"/gen/gen_t385_[0-9]*.lean | xargs -P 6 -I @ bash -c '
  b=$(basename "@" .lean)
  start=$(date +%s)
  timeout 7200 lake env lean "@" > "$S/gen/logs/$b.log" 2>&1
  rc=$?
  echo "$b RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/$b.log" 2>/dev/null)" >> "$S/gen/logs/RESULTS385.txt"
'
echo GAPCHECK_BATCH_DONE
sort "$S/gen/logs/RESULTS385.txt" | awk '{print $2}' | sort | uniq -c
