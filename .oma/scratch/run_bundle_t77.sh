#!/usr/bin/env bash
# t77 single audit-bundle compile runner (called by run_tail9_bundles_t77.sh via xargs -P 2).
# PURPOSE: compile scratch_stage/audit_bundle_t76_bN.lean (one of the 32 sieve-audit
#   bundles), append its RC line to bundle_rcs_t77.log, log to auditlog_bN_t77.log.
# DELETE WHEN: all 30 remaining bundles (b2..b31) are RC=0 and the RC table is
#   logged in NOTES - together with run_tail9_bundles_t77.sh.
b="$1"
FC="/c/fc/formal-conjectures"
S="/c/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
cd "$FC" || { echo "b${b} RC=9 cd-fail $(date -Is)" >> "$S/bundle_rcs_t77.log"; exit 9; }
timeout 14400 lake env lean "$FC/scratch_stage/audit_bundle_t76_b${b}.lean" > "$S/auditlog_b${b}_t77.log" 2>&1
rc=$?
echo "b${b} RC=${rc} $(date -Is)" >> "$S/bundle_rcs_t77.log"
exit $rc
