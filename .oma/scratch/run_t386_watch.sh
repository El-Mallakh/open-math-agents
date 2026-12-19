#!/bin/bash
# t386 facP watcher v2: wait for t385 (36 results), smoke chunk 31, then the 32-chunk
# facP batch WITH olean staging (the table parts import gen.gen_t386_facp_XX).
S="C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
while [ "$(wc -l < "$S/gen/logs/RESULTS385.txt" 2>/dev/null || echo 0)" -lt 36 ]; do sleep 60; done
echo "T385 batch complete: $(awk '{print $2}' "$S/gen/logs/RESULTS385.txt" | sort | uniq -c | tr '\n' ' ')"
cd /c/fc/formal-conjectures
mkdir -p "$S/gen/logs" .lake/build/lib/lean/gen bandC_tmp
: > "$S/gen/logs/RESULTS386.txt"
cp "$S/gen/gen_t386_facp_31.lean" bandC_tmp/
start=$(date +%s)
timeout 3600 lake env lean -o ".lake/build/lib/lean/gen/gen_t386_facp_31.olean" "bandC_tmp/gen_t386_facp_31.lean" > "$S/gen/logs/facp_smoke.log" 2>&1
rc=$?
echo "facp_smoke RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/facp_smoke.log" 2>/dev/null)" >> "$S/gen/logs/RESULTS386.txt"
if [ "$rc" != 0 ]; then echo "SMOKE FAILED - aborting facP batch"; head -30 "$S/gen/logs/facp_smoke.log"; exit 1; fi
ls "$S"/gen/gen_t386_facp_*.lean | xargs -P 6 -I @ bash -c '
  S="'"$S"'"
  b=$(basename "@" .lean)
  cp "@" "bandC_tmp/$b.lean"
  start=$(date +%s)
  timeout 7200 lake env lean -o ".lake/build/lib/lean/gen/$b.olean" "bandC_tmp/$b.lean" > "$S/gen/logs/$b.log" 2>&1
  rc=$?
  echo "$b RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/$b.log" 2>/dev/null)" >> "$S/gen/logs/RESULTS386.txt"
'
echo FACP_BATCH_DONE
sort "$S/gen/logs/RESULTS386.txt" | awk '{print $2}' | sort | uniq -c
# tail step: re-run the t384 memory-wall victims at -P 2 (audit artifacts; nothing imports them)
if grep -qv "RC=0 " "$S/gen/logs/RESULTS.txt"; then
  echo "rerunning t384 wall victims at -P 2"
  grep -v "RC=0 " "$S/gen/logs/RESULTS.txt" | awk '{print $1}' | sort -u > "$S/gen/logs/t384_fails.txt"
  echo "fails: $(cat "$S/gen/logs/t384_fails.txt" | tr '\n' ' ')"
  cat "$S/gen/logs/t384_fails.txt" | xargs -P 2 -I @ bash -c '
    S="'"$S"'"
    start=$(date +%s)
    timeout 7200 lake env lean "$S/gen/@.lean" > "$S/gen/logs/@.log" 2>&1
    rc=$?
    echo "@ RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/@.log" 2>/dev/null)" >> "$S/gen/logs/RESULTS.txt"
  '
  echo RERUN_DONE
  echo "remaining non-RC=0: $(grep -v 'RC=0 ' "$S/gen/logs/RESULTS.txt" | wc -l)"
fi
