#!/bin/bash
# r16_queue_t93.sh - serial compile queue on the idle machine (t93).
# Concurrency cap: 1 (R12 already running elsewhere). Generous timeouts.
cd /c/fc/formal-conjectures || exit 1
BASE="/c/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents"
TMP="$BASE/unsloth-tmp"
ST="$TMP/r16_queue_t93_status.txt"
echo "queue started $(date)" > "$ST"

timeout 1800 lake env lean "$BASE/../../open-math-agents/unsloth-tmp/r15_refine_probe_t92.lean" > "$TMP/compile_r15_probe_t93_r1.log" 2>&1
PRC=$?
echo "probe t93 RC=$PRC at $(date)" >> "$ST"
if [ "$PRC" = "0" ]; then
  timeout 3600 lake env lean "$BASE/reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R15.lean" > "$TMP/compile_red_h2r15_t93_r1.log" 2>&1
  echo "R15_RC=$? at $(date)" >> "$ST"
else
  echo "R15 SKIPPED (probe failed)" >> "$ST"
fi

timeout 7200 lake env lean "$BASE/reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R14.lean" > "$TMP/compile_red_h2r14_t93_r1.log" 2>&1
echo "R14_RC=$? at $(date)" >> "$ST"

timeout 7200 lake env lean "$BASE/reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R8.lean" > "$TMP/compile_red_h2r8_t93_r1.log" 2>&1
echo "R8_RC=$? at $(date)" >> "$ST"

ls "$BASE/reductions/" | grep -q "R1.H1.R1.H2.R1.H1.R1.H2.R9.lean" && {
  timeout 5400 lake env lean "$BASE/reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R9.lean" > "$TMP/compile_red_h2r9_t93_r1.log" 2>&1
  echo "R9_RC=$? at $(date)" >> "$ST"
}
echo "queue done $(date)" >> "$ST"
