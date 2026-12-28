#!/bin/bash
cd /c/fc/formal-conjectures || exit 1
BASE="/c/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents"
TMP="$BASE/unsloth-tmp"
ST="$TMP/r15_chain_t93_status.txt"
echo "chain started $(date)" > "$ST"
timeout 1800 lake env lean "$TMP/r15_refine_probe_t92.lean" > "$TMP/compile_r15_probe_t93b_r1.log" 2>&1
PRC=$?
echo "probe RC=$PRC at $(date)" >> "$ST"
if [ "$PRC" = "0" ]; then
  timeout 3600 lake env lean "$BASE/reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R15.lean" > "$TMP/compile_red_h2r15_t93_r1.log" 2>&1
  echo "R15_RC=$? at $(date)" >> "$ST"
else
  echo "R15 SKIPPED (probe failed)" >> "$ST"
fi
echo "chain done $(date)" >> "$ST"
