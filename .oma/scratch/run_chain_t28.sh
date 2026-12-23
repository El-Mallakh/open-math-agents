#!/bin/bash
# run_chain_t28.sh -- restart the stalled a215486 certificate chain end-to-end (t28).
#   A: t385 gapCheck 36 chunks  (-P 4)                 -> RESULTS385.txt   (audit certs)
#   B: t386 facP smoke + 32     (-P 3, -o staged gen/) -> RESULTS386.txt
#   C: fac parts 36             (-P 4, -o staged)      -> RESULTS_parts.txt
#      (gen/fac_part_XX.lean copied to root as facTablePart_XX.lean; FacTableAll imports that name)
#   D: FacTableAll              (root copy, -o staged) -> RESULTS_tail.txt
#   E: t384 wall-victim rerun   (-P 2, audit only)     -> appends RESULTS.txt
# Gates: B aborts on smoke fail. C aborts unless all 32 facP RC=0. D aborts unless all 36 parts RC=0.
S="C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
R="/c/fc/formal-conjectures"
L="$R/.lake/build/lib/lean"
cd "$R"
mkdir -p "$S/gen/logs" "$L/gen" bandC_tmp
LOG="$S/gen/logs/chain_t28.log"
log(){ echo "[chain $(date '+%m-%d %H:%M:%S')] $*" >> "$LOG"; }

log "=== chain start ==="

# ---- Stage A: t385 gapCheck chunks (audit certificates; GapCheckBase import) ----
: > "$S/gen/logs/RESULTS385.txt"
ls "$S"/gen/gen_t385_[0-9]*.lean | xargs -P 4 -I @ bash -c '
  S="'"$S"'"; b=$(basename "@" .lean)
  start=$(date +%s)
  timeout 7200 lake env lean "@" > "$S/gen/logs/$b.log" 2>&1
  rc=$?
  echo "$b RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/$b.log" 2>/dev/null)" >> "$S/gen/logs/RESULTS385.txt"
'
log "stage A done: $(awk '{print $2}' "$S/gen/logs/RESULTS385.txt" | sort | uniq -c | tr '\n' ' ')"

# ---- Stage B: t386 facP (smoke chunk 31 first, then 32 chunks with olean staging) ----
: > "$S/gen/logs/RESULTS386.txt"
cp "$S/gen/gen_t386_facp_31.lean" bandC_tmp/
start=$(date +%s)
timeout 3600 lake env lean -o "$L/gen/gen_t386_facp_31.olean" "bandC_tmp/gen_t386_facp_31.lean" > "$S/gen/logs/facp_smoke.log" 2>&1
rc=$?
echo "facp_smoke RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/facp_smoke.log" 2>/dev/null)" >> "$S/gen/logs/RESULTS386.txt"
if [ "$rc" != 0 ]; then log "SMOKE FAILED - aborting chain"; head -30 "$S/gen/logs/facp_smoke.log" >> "$LOG"; exit 1; fi
log "stage B smoke RC=0"
ls "$S"/gen/gen_t386_facp_*.lean | xargs -P 3 -I @ bash -c '
  S="'"$S"'"; L="'"$L"'"; b=$(basename "@" .lean)
  cp "@" "bandC_tmp/$b.lean"
  start=$(date +%s)
  timeout 7200 lake env lean -o "$L/gen/$b.olean" "bandC_tmp/$b.lean" > "$S/gen/logs/$b.log" 2>&1
  rc=$?
  echo "$b RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/$b.log" 2>/dev/null)" >> "$S/gen/logs/RESULTS386.txt"
'
nb=$(grep -c "^gen_t386_facp" "$S/gen/logs/RESULTS386.txt")
nok=$(grep "^gen_t386_facp" "$S/gen/logs/RESULTS386.txt" | grep -c "RC=0 ")
log "stage B done: $nok/$nb RC=0"
if [ "$nb" != 32 ] || [ "$nok" != 32 ]; then log "facP batch incomplete - aborting before parts"; exit 1; fi

# ---- Stage C: fac parts (copy fac_part_XX -> root facTablePart_XX; olean staged) ----
: > "$S/gen/logs/RESULTS_parts.txt"
for f in "$S"/gen/fac_part_[0-9][0-9].lean; do
  b=$(basename "$f" .lean); n=${b#fac_part_}
  cp "$f" "$R/facTablePart_$n.lean"
done
ls "$R"/facTablePart_[0-9][0-9].lean | xargs -P 4 -I @ bash -c '
  S="'"$S"'"; L="'"$L"'"; b=$(basename "@" .lean)
  start=$(date +%s)
  timeout 3600 lake env lean -o "$L/$b.olean" "@" > "$S/gen/logs/$b.log" 2>&1
  rc=$?
  echo "$b RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/$b.log" 2>/dev/null)" >> "$S/gen/logs/RESULTS_parts.txt"
'
np=$(grep -c "^facTablePart" "$S/gen/logs/RESULTS_parts.txt")
nop=$(grep "^facTablePart" "$S/gen/logs/RESULTS_parts.txt" | grep -c "RC=0 ")
log "stage C done: $nop/$np RC=0"
if [ "$np" != 36 ] || [ "$nop" != 36 ]; then log "parts incomplete - aborting before FacTableAll"; exit 1; fi

# ---- Stage D: FacTableAll (the real assembly; 0 sorries since t26) ----
: > "$S/gen/logs/RESULTS_tail.txt"
cp "$S/FacTableAll.lean" "$R/FacTableAll.lean"
start=$(date +%s)
timeout 7200 lake env lean -o "$L/FacTableAll.olean" "FacTableAll.lean" > "$S/gen/logs/FacTableAll_t28.log" 2>&1
rc=$?
echo "FacTableAll RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/FacTableAll_t28.log" 2>/dev/null)" >> "$S/gen/logs/RESULTS_tail.txt"
log "stage D done: RC=$rc"

# ---- Stage E: t384 wall-victim rerun at -P 2 (audit artifacts; nothing imports them) ----
if grep -qv "RC=0 " "$S/gen/logs/RESULTS.txt"; then
  log "stage E: rerunning t384 victims"
  grep -v "RC=0 " "$S/gen/logs/RESULTS.txt" | awk '{print $1}' | sort -u > "$S/gen/logs/t384_fails.txt"
  cat "$S/gen/logs/t384_fails.txt" | xargs -P 2 -I @ bash -c '
    S="'"$S"'"; R="'"$R"'"
    start=$(date +%s)
    timeout 7200 lake env lean "$S/gen/@.lean" > "$S/gen/logs/@.log" 2>&1
    rc=$?
    echo "@ RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/@.log" 2>/dev/null)" >> "$S/gen/logs/RESULTS.txt"
  '
  log "stage E done"
fi
log "=== chain complete ==="
echo CHAIN_T28_DONE
