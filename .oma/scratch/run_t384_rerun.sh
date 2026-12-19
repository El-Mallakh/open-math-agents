#!/bin/bash
# Re-run the t384 memory-wall victims LAST (after the full t384 -> t385 -> facP chain),
# at -P 2 to stay under the commit limit. Gate: RESULTS386 >= 33 (smoke + 32 chunks).
S="C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
while [ "$(wc -l < "$S/gen/logs/RESULTS386.txt" 2>/dev/null || echo 0)" -lt 33 ]; do sleep 60; done
echo "facP chain complete; rerunning t384 wall victims at -P 2"
cd /c/fc/formal-conjectures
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
