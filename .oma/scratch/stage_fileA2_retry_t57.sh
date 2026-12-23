#!/bin/bash
# t57: wait for inject -o (pid 17720) to finish -> verify olean -> stop wire runner -> fileA2 -o solo retry
LOG=/c/fc/formal-conjectures/scratch_stage/stage_fileA2_retry.log
echo "START $(date)" > "$LOG"
while kill -0 17720 2>/dev/null; do sleep 30; done
echo "INJECT_PROC_GONE $(date)" >> "$LOG"
sleep 5
if [ -f /c/fc/formal-conjectures/.lake/build/lib/lean/cert_inject_t50.olean ]; then
  echo "INJECT_OLEAN_OK" >> "$LOG"
else
  echo "INJECT_OLEAN_MISSING" >> "$LOG"
fi
# Stop wire runner (bash pid 459) + its lean chunk children to free RAM
kill 459 2>/dev/null; sleep 2
pkill -f "chunk_t37" 2>/dev/null; sleep 5
echo "RUNNER_STOPPED $(date)" >> "$LOG"
# fileA2 -o solo retry, generous timeout
cd /c/fc/formal-conjectures
timeout 7200 lake env lean -o ".lake/build/lib/lean/cert_fileA2_t52.olean" "scratch_stage/cert_fileA2_t52.lean" >> "$LOG" 2>&1
RC=$?
echo "RC_FILEA2_RETRY=$RC $(date)" >> "$LOG"
