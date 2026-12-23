#!/bin/bash
# wire_t37.sh - FINAL assembly gate for the a215486 R3 leaf reduction.
# Polls for trunk_t37_s2.olean (produced by run_t37_chunks.sh phase 2 once all
# 346 s2 chunks are green); on appearance compiles bandC_k2_dfs_cert_div_t37.lean
# (make_certdiv_t37.py output: imports trunk_t37_s1 + trunk_t37_s2, wires
# elimDiv_s1_t37 / elimDiv_s2_t37 into the two ceiling examples) into the lake
# build lib. RC=0 => the leaf's two bigcert facts are both discharged.
S="C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
R="/c/fc/formal-conjectures"
export S R
STAGE="$R/.t37stage"
cd "$R"
OLEAN=".lake/build/lib/lean/trunk_t37_s2.olean"
deadline=$(( $(date +%s) + 80*3600 ))
while [ ! -f "$OLEAN" ]; do
  now=$(date +%s)
  [ "$now" -ge "$deadline" ] && { echo "WIRE_T37_TIMEOUT: no $OLEAN after 80h" >> "$S/gen/logs/RESULTS37.txt"; exit 2; }
  sleep 300
done
echo "WIRE_T37: $OLEAN present; compiling kit" >> "$S/gen/logs/RESULTS37.txt"
b=bandC_k2_dfs_cert_div_t37
start=$(date +%s)
cp "$S/$b.lean" "$STAGE/$b.lean"
timeout 7200 lake env lean -o ".lake/build/lib/lean/$b.olean" "$STAGE/$b.lean" > "$S/gen/logs/$b.log" 2>&1
rc=$?
echo "$b RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/$b.log")" >> "$S/gen/logs/RESULTS37.txt"
echo "WIRE_T37_DONE RC=$rc"
