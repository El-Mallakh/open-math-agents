#!/bin/bash
# r12_chain_compile_t89.sh - wait for R11 lean to APPEAR then FINISH, then compile R12
cd /c/fc/formal-conjectures || exit 1
LOG="/c/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/sandbox/unsloth-tmp/compile_red_h2r12_t89_r1.log"
WF="R1.H1.R1.H2.R1.H1.R1.H2.R11.lean"
RF="R1.H1.R1.H2.R1.H1.R1.H2.R12.lean"
for i in $(seq 1 300); do
  N=$(powershell -NoProfile -Command "@(Get-CimInstance Win32_Process -Filter \"name='lean.exe'\" | Where-Object { \$_.CommandLine -like '*$WF*' }).Count" 2>/dev/null | tr -d '\r\n ')
  [ "$N" != "0" ] && [ -n "$N" ] && break
  sleep 30
done
for i in $(seq 1 300); do
  N=$(powershell -NoProfile -Command "@(Get-CimInstance Win32_Process -Filter \"name='lean.exe'\" | Where-Object { \$_.CommandLine -like '*$WF*' }).Count" 2>/dev/null | tr -d '\r\n ')
  [ "$N" = "0" ] && break
  sleep 30
done
timeout 2700 lake env lean "/c/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/reductions/oeis-a254576.$RF" > "$LOG" 2>&1
echo "R12RC=$?"
