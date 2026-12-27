#!/bin/bash
# r11_chain_compile_t88.sh - wait for R9 lean to APPEAR then FINISH, then compile R10
cd /c/fc/formal-conjectures || exit 1
LOG="/c/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/sandbox/unsloth-tmp/compile_red_h2r11_t88_r1.log"
R9FILE="R1.H1.R1.H2.R1.H1.R1.H2.R10.lean"
R10FILE="R1.H1.R1.H2.R1.H1.R1.H2.R11.lean"
# phase 1: wait until an R9 lean process appears (max 100 min)
for i in $(seq 1 200); do
  N=$(powershell -NoProfile -Command "@(Get-CimInstance Win32_Process -Filter \"name='lean.exe'\" | Where-Object { $_.CommandLine -like '*$R9FILE*' }).Count" 2>/dev/null | tr -d '\r\n ')
  [ "$N" != "0" ] && [ -n "$N" ] && break
  sleep 30
done
# phase 2: wait until it disappears (max 100 min)
for i in $(seq 1 200); do
  N=$(powershell -NoProfile -Command "@(Get-CimInstance Win32_Process -Filter \"name='lean.exe'\" | Where-Object { $_.CommandLine -like '*$R9FILE*' }).Count" 2>/dev/null | tr -d '\r\n ')
  [ "$N" = "0" ] && break
  sleep 30
done
timeout 2700 lake env lean "/c/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/reductions/oeis-a254576.$R10FILE" > "$LOG" 2>&1
echo "R11RC=$?"
