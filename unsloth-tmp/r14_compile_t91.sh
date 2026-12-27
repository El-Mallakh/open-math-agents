#!/bin/bash
cd /c/fc/formal-conjectures
LOG="/c/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/unsloth-tmp/compile_red_h2r14_t91_r1.log"
timeout 5400 lake env lean "/c/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R14.lean" > "$LOG" 2>&1
echo "R14_RC=$?" >> "$LOG"
