#!/bin/bash
# t58: CORRECTED waiter. t57 script's `kill -0 17720` fails in Git Bash for external
# Windows pids, so it wrongly concluded inject was gone and ran fileA2 CONCURRENTLY
# (killed that run, pid 9476). This version polls via powershell Get-Process instead.
LOG=/c/fc/formal-conjectures/scratch_stage/stage_fileA2_retry.log
echo "T58_WAITER_START $(date)" >> "$LOG"
while powershell -NoProfile -Command "if (Get-Process -Id 17720 -ErrorAction SilentlyContinue) { exit 0 } else { exit 1 }"; do
  sleep 60
done
echo "INJECT_PROC_GONE_CONFIRMED $(date)" >> "$LOG"
sleep 10
if [ -f /c/fc/formal-conjectures/.lake/build/lib/lean/cert_inject_t50.olean ]; then
  echo "INJECT_OLEAN_OK" >> "$LOG"
else
  echo "INJECT_OLEAN_MISSING" >> "$LOG"
fi
cd /c/fc/formal-conjectures
timeout 7200 lake env lean -o ".lake/build/lib/lean/cert_fileA2_t52.olean" "scratch_stage/cert_fileA2_t52.lean" >> "$LOG" 2>&1
echo "RC_FILEA2_RETRY2=$? $(date)" >> "$LOG"
