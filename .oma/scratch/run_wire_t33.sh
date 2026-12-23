cd /c/fc/formal-conjectures
S="/c/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
start=$(date +%s)
timeout 2400 lake env lean -o .lake/build/lib/lean/GapCheckDivWired.olean bandC_tmp/GapCheckDivWired.lean > "$S/gen/logs/wired_t33.log" 2>&1
rc=$?
echo "wired RC=$rc elapsed=$(( $(date +%s) - start ))s"
{ echo "wired RC=$rc elapsed=$(( $(date +%s) - start ))s"; echo "--- log tail:"; tail -8 "$S/gen/logs/wired_t33.log"; } > "$S/RESULTS_wire_t33.txt"
if [ $rc -eq 0 ]; then
  timeout 600 lake env lean bandC_tmp/probe_gapcheck_t33.lean > "$S/gen/logs/probe_gapcheck_t33.log" 2>&1
  prc=$?
  echo "probe RC=$prc" >> "$S/RESULTS_wire_t33.txt"
  cat "$S/gen/logs/probe_gapcheck_t33.log" >> "$S/RESULTS_wire_t33.txt"
fi
