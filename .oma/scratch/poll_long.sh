#!/bin/bash
cd "/c/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents"
for i in $(seq 1 60); do
  S=$(timeout 60 gh pr view 307452 --repo lefttosolve2/open-math-agents --json state,mergedAt -q '"\(.state) merged=\(.mergedAt)"' 2>/dev/null)
  C=$(timeout 60 gh pr view 307452 --repo lefttosolve2/open-math-agents --json comments -q '.comments | length' 2>/dev/null)
  R=$(timeout 60 gh run view 50070516398 --repo lefttosolve2/open-math-agents --json status,conclusion -q '.status + "/" + (.conclusion // "-")' 2>/dev/null)
  K=$(timeout 30 curl -s "https://lefttosolve.com/api/problems/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3.R1.H2" 2>/dev/null | head -c 60)
  echo "$(date -u +%H:%M:%S) PR[$S] cmts=$C | run1402=$R | childH2=${K:0:50}"
  case "$S" in MERGED*|CLOSED*) echo PR-SETTLED; break;; esac
  case "$K" in *'"id"'*) echo CHILD-APPEARED; break;; esac
  sleep 120
done
