#!/bin/bash
# run_t37_chunks.sh - t38: gated split-certificate batch (t37 reduction route).
# Phase 1: compile+stage every chunk_t37_s{1,2}_*.lean with -P 4 (RESUMABLE:
#          chunks with a prior RC=0 are skipped via .done37.txt).
# Phase 2 (gated on every chunk having an RC=0): compile+stage the trunks.
S="C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
R="/c/fc/formal-conjectures"
export S
# t39 fix: `lake env lean -o` requires the INPUT file to be under the lake root
# (447/447 chunks failed with "must be contained in root directory" otherwise).
# Stage each chunk/trunk copy under $R/.t37stage/ (module-name round-trip
# verified t39: .t37stage/x.lean -o .lake/.../x.olean then `import x` works).
STAGE="$R/.t37stage"
export STAGE   # t40: xargs workers run `bash -c`; unexported STAGE expanded empty -> cp to /
export R
mkdir -p "$STAGE"
mkdir -p "$S/gen/logs"
touch "$S/gen/logs/RESULTS37.txt" "$S/gen/logs/.done37.txt"
cd "$R"
done_list="$S/gen/logs/.done37.txt"
todo="$S/gen/logs/.todo37.txt"
total=0
for f in "$S"/gen/chunk_t37_s1_*.lean "$S"/gen/chunk_t37_s2_*.lean; do
  total=$((total+1))
done
ndone=$(wc -l < "$done_list")
echo "T37 chunk batch: total=$total done=$ndone"
# t41: -P 4 exhausted RAM (bad_alloc / INTERNAL PANIC out-of-memory / mmap
# read failures under memory pressure; one chunk alone peaks ~19GB). -P 2 on
# a 128GB box leaves headroom, and up to 5 passes retry any chunk a transient
# OOM killed (failed chunks never enter .done37.txt, so resume is automatic).
PASS=1
while [ "$PASS" -le 5 ]; do
  : > "$todo"
  for f in "$S"/gen/chunk_t37_s1_*.lean "$S"/gen/chunk_t37_s2_*.lean; do
    b=$(basename "$f" .lean)
    grep -qx "$b" "$done_list" || echo "$f" >> "$todo"
  done
  ntodo=$(wc -l < "$todo")
  echo "PASS $PASS: remaining=$ntodo"
  [ "$ntodo" = "0" ] && break
  xargs -P 2 -I @ bash -c '
    f="@"
    b=$(basename "$f" .lean)
    start=$(date +%s)
    cp "$f" "$STAGE/$b.lean"
    timeout 7200 lake env lean -o ".lake/build/lib/lean/$b.olean" "$STAGE/$b.lean" > "$S/gen/logs/$b.log" 2>&1
    rc=$?
    echo "$b RC=$rc elapsed=$(( $(date +%s) - start ))s bytes=$(wc -c < "$S/gen/logs/$b.log" 2>/dev/null)" >> "$S/gen/logs/RESULTS37.txt"
    if [ "$rc" = "0" ]; then echo "$b" >> "$S/gen/logs/.done37.txt"; fi
  ' < "$todo"
  PASS=$((PASS+1))
done
echo CHUNKS37_DONE
sort "$S/gen/logs/RESULTS37.txt" | awk '{print $2}' | sort | uniq -c
done2=$(wc -l < "$done_list")
echo "done_count=$done2 / total=$total"
if [ "$done2" -ge "$total" ]; then
  for t in trunk_t37_s1 trunk_t37_s2; do
    start=$(date +%s)
    cp "$S/gen/$t.lean" "$STAGE/$t.lean"
    timeout 14400 lake env lean -o ".lake/build/lib/lean/$t.olean" "$STAGE/$t.lean" > "$S/gen/logs/$t.log" 2>&1
    rc=$?
    echo "$t RC=$rc elapsed=$(( $(date +%s) - start ))s" >> "$S/gen/logs/RESULTS37.txt"
    echo "$t RC=$rc"
  done
else
  echo "TRUNKS_GATED: $((total-done2)) chunks not yet green (rerun this script to resume)"
fi
echo T37_BATCH_DONE
