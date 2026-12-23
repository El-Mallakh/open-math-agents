#!/bin/bash
# run_chain_resume_t31b.sh -- resume the a215486 chain after the stage-B memory wall.
# t31: chunks 29 (std::bad_alloc, RC=127, 88B log) and 30 (INTERNAL PANIC: out of
# memory, RC=1, 30B log) died under -P 3 contention while bigcert + other leans
# were live (banked lesson: commit-limit memory wall, not a code error).
#   B': reruns ONLY the 2 failed facP chunks SEQUENTIALLY (-P 1), preserving the
#       memwall logs as *.memwall.log evidence, then gates 32/32 RC=0.
#   C:  fac parts 36 (-P 3, reduced from t28's -P 4 to keep <=5 concurrent leans
#       with bigcert + audit live).
#   D:  FacTableAll (single, root copy, -o staged).
#   E:  t384 wall-victim rerun (audit only; verbatim from t28).
S="C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
R="/c/fc/formal-conjectures"
L="$R/.lake/build/lib/lean"
cd "$R"
mkdir -p "$S/gen/logs" "$L/gen" bandC_tmp
LOG="$S/gen/logs/chain_resume_t31b.log"
RESB="$S/gen/logs/RESULTS386.txt"
log(){ echo "[resume $(date '+%m-%d %H:%M:%S')] $*" >> "$LOG"; }
log "=== resume start (B' 30 only (29 already RC=0 at 11:01), then C, D, E) ==="

# ---- B': retry the two memory-wall chunks, sequentially ----
for n in 30; do
  b="gen_t386_facp_$n"
  [ -f "$S/gen/logs/$b.log" ] && cp "$S/gen/logs/$b.log" "$S/gen/logs/$b.memwall.log"
done
grep -v "^gen_t386_facp_30 " "$RESB" > "$RESB.tmp" && mv "$RESB.tmp" "$RESB"
for n in 30; do
  b="gen_t386_facp_$n"
  cp "$S/gen/$b.lean" bandC_tmp/
  start=$(date +%s)
  timeout 7200 lake env lean -o "$L/gen/$b.olean" "bandC_tmp/$b.lean" > "$S/gen/logs/$b.log" 2>&1
  rc=$?
  echo "$b RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/$b.log")" >> "$RESB"
  log "B' $b RC=$rc elapsed=$(( $(date +%s) - start ))s"
done
nb=$(grep -c "^gen_t386_facp" "$RESB")
nok=$(grep "^gen_t386_facp" "$RESB" | grep -c "RC=0 ")
log "stage B' done: $nok/$nb RC=0"
if [ "$nb" != 32 ] || [ "$nok" != 32 ]; then log "facP still incomplete - aborting before parts"; echo RESUME_ABORT_B; exit 1; fi

# ---- Stage C: fac parts (copy fac_part_XX -> root facTablePart_XX; olean staged) ----
: > "$S/gen/logs/RESULTS_parts.txt"
for f in "$S"/gen/fac_part_[0-9][0-9].lean; do
  b=$(basename "$f" .lean); n=${b#fac_part_}
  cp "$f" "$R/facTablePart_$n.lean"
done
ls "$R"/facTablePart_[0-9][0-9].lean | xargs -P 3 -I @ bash -c '
  S="'"$S"'"; L="'"$L"'"; b=$(basename "@" .lean)
  start=$(date +%s)
  timeout 3600 lake env lean -o "$L/$b.olean" "@" > "$S/gen/logs/$b.log" 2>&1
  rc=$?
  echo "$b RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/$b.log" 2>/dev/null)" >> "$S/gen/logs/RESULTS_parts.txt"
'
np=$(grep -c "^facTablePart" "$S/gen/logs/RESULTS_parts.txt")
nop=$(grep "^facTablePart" "$S/gen/logs/RESULTS_parts.txt" | grep -c "RC=0 ")
log "stage C done: $nop/$np RC=0"
if [ "$np" != 36 ] || [ "$nop" != 36 ]; then log "parts incomplete - aborting before FacTableAll"; echo RESUME_ABORT_C; exit 2; fi

# ---- Stage D: FacTableAll (the real assembly; 0 sorries since t26) ----
: > "$S/gen/logs/RESULTS_tail.txt"
cp "$S/FacTableAll.lean" "$R/FacTableAll.lean"
start=$(date +%s)
timeout 7200 lake env lean -o "$L/FacTableAll.olean" "FacTableAll.lean" > "$S/gen/logs/FacTableAll_t31.log" 2>&1
rc=$?
echo "FacTableAll RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/FacTableAll_t31.log")" >> "$S/gen/logs/RESULTS_tail.txt"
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
log "=== resume complete ==="
echo CHAIN_RESUME_T31_DONE
