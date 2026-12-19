#!/bin/bash
LOG="$1"; TO="$2"; shift 2
( while true; do
    powershell -NoProfile -Command 'Get-Process lean -ErrorAction SilentlyContinue | Select-Object -First 1 @{n="WS_GB";e={[math]::Round($_.WS/1GB,2)}},CPU | ForEach-Object { "{0:HH:mm:ss} WS_GB={1} CPU={2}" -f (Get-Date), $_.WS_GB, [math]::Round($_.CPU,0) }' >> "$LOG" 2>/dev/null
    sleep 20
  done ) &
SAMPLER=$!
timeout "$TO" "$@"
RC=$?
kill $SAMPLER 2>/dev/null
echo "PROBE_RC=$RC" >> "$LOG"
