#!/bin/bash
# run_certdiv_t30.sh - gated R3 kit compile for a215486.
# Gate: bigcert RESULTS RC=0 (bg-dqnq9tuk, timeout 21600s). Then:
#   1. build bandC_elimDiv_bigcert_t29.olean into the lake build lib (where
#      bandC_k2_dfs_core.olean / bandCRecDiv_stage.olean already live),
#   2. compile bandC_k2_dfs_cert_div_t30.lean (48 eliminations, 2 via elimDiv).
S="C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
R="/c/fc/formal-conjectures"
L="$R/.lake/build/lib/lean"
cd "$R"
LOG="$S/gen/logs/certdiv_t30.log"
RES="$S/gen/logs/RESULTS_certdiv_t30.txt"
log(){ echo "[certdiv $(date '+%m-%d %H:%M:%S')] $*" >> "$LOG"; }
log "=== waiting for bigcert gate ==="
gate=""
for i in $(seq 1 900); do
  if [ -f "$S/gen/logs/RESULTS_bigcert_t29.txt" ]; then
    if grep -q "RC=0" "$S/gen/logs/RESULTS_bigcert_t29.txt"; then gate=ok; break; fi
    if grep -q "RC=" "$S/gen/logs/RESULTS_bigcert_t29.txt"; then gate=fail; break; fi
  fi
  sleep 30
done
log "gate=$gate"
if [ "$gate" != ok ]; then echo "certdiv ABORT gate=$gate $(cat "$S/gen/logs/RESULTS_bigcert_t29.txt" 2>/dev/null)" >> "$RES"; exit 2; fi

# 1. bigcert olean
cp "$S/bandC_elimDiv_bigcert_t29.lean" bandC_tmp/
start=$(date +%s)
timeout 3600 lake env lean -o "$L/bandC_elimDiv_bigcert_t29.olean" "bandC_tmp/bandC_elimDiv_bigcert_t29.lean" > "$S/gen/logs/olean_bigcert_t30.log" 2>&1
rc=$?
echo "bigcert_olean RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/olean_bigcert_t30.log")" >> "$RES"
log "bigcert_olean RC=$rc"
if [ "$rc" != 0 ]; then exit 3; fi

# 2. the div kit (stubcheck already RC=0 with axiom stubs; this is the real import)
cp "$S/bandC_k2_dfs_cert_div_t30.lean" bandC_tmp/
start=$(date +%s)
timeout 7200 lake env lean "bandC_tmp/bandC_k2_dfs_cert_div_t30.lean" > "$S/gen/logs/certdiv_t30_r1.log" 2>&1
rc=$?
echo "certdiv_kit RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/certdiv_t30_r1.log")" >> "$RES"
log "certdiv_kit RC=$rc"
echo CERTDIV_T30_DONE
