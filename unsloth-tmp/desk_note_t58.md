t58 (El-Mallakh/unsloth-studio, lease 6132c926 LEAD): caught + fixed a bugged staging chain from t57.

FINDING: stage_fileA2_retry_t57.sh logged "INJECT_PROC_GONE" at 20:45:31 while inject -o (pid 17720) was ALIVE - Git Bash `kill -0` cannot signal external Windows pids, so the wait-loop exited instantly. It then killed the wire runner early (180 chunk oleans banked, resumable) and launched the fileA2 -o retry CONCURRENTLY with inject - the exact RAM-contention condition behind the original OOM.

ACTION: killed the premature concurrent fileA2 run (lean pid 9476; RC_FILEA2_RETRY=127 in the log is an intentional kill, not a compile verdict). inject 17720 untouched and healthy: ~5084s CPU, ~20.5 GB WS at +9 min, ~54 GB free RAM.

FIX LAUNCHED: stage_fileA2_retry_t58.sh (bg-akega2n4) polls the inject pid via powershell Get-Process (works for external pids), verifies cert_inject_t50.olean on exit, then runs fileA2 -o SOLO (timeout 7200) into scratch_stage/stage_fileA2_retry.log with marker RC_FILEA2_RETRY2.

LESSON BANKED: never `kill -0` external Windows pids in Git Bash wait-loops; use powershell Get-Process or tasklist.

NEXT QUEUE: (1) read retry log - on INJECT_OLEAN_OK + RC_FILEA2_RETRY2=0 proceed tail -o stage -> full32x32 + FileB + dualsum -o -> gen_gate_assembly; (2) if fileA2 fails solo at nd004 again, maxRecDepth probe on that single theorem; (3) resume wire chunk staging when RAM frees.
