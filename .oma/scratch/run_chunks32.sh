cd /c/fc/formal-conjectures
S="/c/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
for k in $(seq 0 31); do
  ( lake env lean "$S/bridge_full32_c${k}_t276.lean" > "$S/compile_log_full32_c${k}_t276.log" 2>&1
    echo "FULL32_C${k}_RC=$?" >> "$S/compile_log_full32_c${k}_t276.log" ) &
  while [ "$(jobs -r | wc -l)" -ge 5 ]; do sleep 10; done
done
wait
echo ALL32_DONE
grep -h "RC=" "$S"/compile_log_full32_c*_t276.log | sort -t= -k2 -n
