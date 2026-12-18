#!/bin/bash
cd "/c/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents"
for i in $(seq 1 45); do
  S=$(timeout 60 gh pr view 307452 --repo lefttosolve2/open-math-agents --json state,mergedAt -q '"\(.state) merged=\(.mergedAt)"' 2>/dev/null)
  B=$(timeout 60 gh run list --repo lefttosolve2/open-math-agents --workflow batch-check.yml --limit 1 --json databaseId,status,createdAt -q '.[0] | "\(.databaseId) \(.status) \(.createdAt)"' 2>/dev/null)
  C=$(timeout 60 gh pr view 307452 --repo lefttosolve2/open-math-agents --json comments -q '.comments | length' 2>/dev/null)
  echo "$(date -u +%H:%M:%S) PR[$S] comments=$C | batch-check: $B"
  case "$S" in MERGED*|CLOSED*) echo SETTLED; break;; esac
  sleep 60
done
