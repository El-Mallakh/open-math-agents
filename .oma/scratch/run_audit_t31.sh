#!/bin/bash
# run_audit_t31.sh - autonomous two-stage clamped-count audit (NOTES t30 queue item 3).
# Stage 1: #eval emits K1/K2 (clamped DFS node counts) -> audit_count_t31.log
# Stage 2: auditgen_t31.py embeds the literals into equality pins (native_decide)
#          -> bandC_k2_audit_pins_t31.lean, compiled -> RESULTS_audit_t31.txt
S="C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
R="/c/fc/formal-conjectures"
cd "$R"
LOGD="$S/gen/logs"
RES="$LOGD/RESULTS_audit_t31.txt"
log(){ echo "[audit $(date '+%m-%d %H:%M:%S')] $*" >> "$S/gen/logs/audit_t31.log"; }
log "=== audit start (stage 1: #eval counts) ==="

# ---- stage 1 ----
cp "$S/bandC_k2_audit_count_t31.lean" bandC_tmp/
start=$(date +%s)
timeout 14400 lake env lean "bandC_tmp/bandC_k2_audit_count_t31.lean" > "$LOGD/audit_count_t31.log" 2>&1
rc=$?
el1=$(( $(date +%s) - start ))
echo "audit_count RC=$rc elapsed=${el1}s bytes=$(wc -c < "$LOGD/audit_count_t31.log")" >> "$RES"
log "stage1 RC=$rc elapsed=${el1}s"
if [ "$rc" != 0 ]; then echo "AUDIT ABORT stage1 RC=$rc" >> "$RES"; log "ABORT stage1"; exit 2; fi

# ---- generate stage 2 ----
start=$(date +%s)
python "$S/auditgen_t31.py" "$LOGD/audit_count_t31.log" "$S/bandC_k2_audit_pins_t31.lean" > "$LOGD/auditgen_t31.log" 2>&1
rc=$?
echo "auditgen RC=$rc elapsed=$(( $(date +%s) - start ))s" >> "$RES"
log "auditgen RC=$rc"
if [ "$rc" != 0 ]; then echo "AUDIT ABORT auditgen RC=$rc" >> "$RES"; log "ABORT auditgen"; exit 3; fi

# ---- stage 2: equality pins ----
cp "$S/bandC_k2_audit_pins_t31.lean" bandC_tmp/
start=$(date +%s)
timeout 14400 lake env lean "bandC_tmp/bandC_k2_audit_pins_t31.lean" > "$LOGD/audit_pins_t31_r1.log" 2>&1
rc=$?
el2=$(( $(date +%s) - start ))
echo "audit_pins RC=$rc elapsed=${el2}s bytes=$(wc -c < "$LOGD/audit_pins_t31_r1.log")" >> "$RES"
log "stage2 RC=$rc elapsed=${el2}s"
echo AUDIT_T31_DONE
