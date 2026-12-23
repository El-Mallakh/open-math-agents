#!/bin/bash
S="C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
R="/c/fc/formal-conjectures"
export S R
STAGE="$R/.t37stage"
cd "$R"
b=bandC_k2_dfs_cert_div_t37_stubcheck
start=$(date +%s)
cp "$S/$b.lean" "$STAGE/$b.lean"
timeout 7200 lake env lean "$STAGE/$b.lean" > "$S/gen/logs/$b.log" 2>&1
rc=$?
echo "$b RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/$b.log")" >> "$S/gen/logs/RESULTS37.txt"
echo "STUBCHECK_T37_DONE RC=$rc"
