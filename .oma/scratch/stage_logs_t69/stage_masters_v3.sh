#!/bin/bash
# t67: v3 master batch - waits for canary verdict (RC=0), then stages 32
# masters at -P 3 (3 shard-workers, k mod 3). Resumable via masters_v3.done.
cd /c/fc/formal-conjectures || exit 1
LOG=scratch_stage/masters_v3_batch.log
SRC="/c/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
STAGE=scratch_stage
DONE=$STAGE/masters_v3.done
touch "$DONE"

echo "BATCH_START $(date)" >> "$LOG"
# wait up to 3.5h for the canary verdict
for i in $(seq 1 420); do
  grep -q CANARYV3DONE $STAGE/canary_c0_v3_stage.log 2>/dev/null && break
  sleep 30
done
RC=$(grep -o 'RC_CANARY_V3=[0-9]*' $STAGE/canary_c0_v3_stage.log 2>/dev/null | tail -1 | cut -d= -f2)
echo "CANARY_RC=$RC $(date)" >> "$LOG"
if [ "$RC" != "0" ]; then echo "CANARY_NOT_GREEN - batch halted, human needed" >> "$LOG"; exit 1; fi

stage_one() {
  k=$1
  name="bridge_full32_c${k}_t276"
  if grep -qx "${name} 0" "$DONE" 2>/dev/null; then return 0; fi
  cp "$SRC/${name}.lean" "$STAGE/${name}.lean" || { echo "CPCOPY_FAIL $name $(date)" >> "$LOG"; return 1; }
  timeout 14400 lake env lean -o ".lake/build/lib/lean/${name}.olean" "$STAGE/${name}.lean" > "$STAGE/master_c${k}_v3.log" 2>&1
  rc=$?
  echo "${name} rc=${rc} $(date)" >> "$LOG"
  if [ $rc -eq 0 ]; then echo "${name} 0" >> "$DONE"; fi
  return $rc
}

for w in 0 1 2; do
  (
    for k in $(seq $w 3 31); do
      stage_one $k
    done
    echo "WORKER$w_DONE $(date)" >> "$LOG"
  ) &
done
wait
echo "BATCH_ALL_DONE $(date)" >> "$LOG"
grep -c " 0$" "$DONE" >> "$LOG" 2>/dev/null
