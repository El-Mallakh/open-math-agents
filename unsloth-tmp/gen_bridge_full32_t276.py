# t276: the FULL analytic bridge - all 101,325 prime instances log(q/(q-1)) <= U_q,
# split into N chunk files (same pattern as the RC=0 slice1000: Lemma L inlined +
# norm_num [Finset.sum_range_succ] exact sum + norm_num comparison + calc chain).
# Chunk 0 carries all 376 hard primes (n>=5, q<=3923) since the data is q-ascending.
import json, sys
S = "C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
N = 32
d = json.load(open(S + "/bridge_data_t276.json"))
primes = d["primes"]
lemma = open(S + "/log_altsum_t276.lean", encoding="utf-8").read()

def example(q, n, vn, vd, c):
    m = q - 1
    w = f"((1:ℝ)/({m}:ℝ))"
    return f"""example : Real.log (({q}:ℝ)/({m}:ℝ)) ≤ ({c}:ℝ)/1000000000000000 := by
  have hq : ({q}:ℝ)/({m}:ℝ) = 1 + (1:ℝ)/({m}:ℝ) := by norm_num
  have hL := log_one_add_le_altSum {w} (by positivity) {n} (by decide)
  have hV : (∑ k ∈ Finset.range {n}, (-1:ℝ)^k * {w}^(k+1) / (k+1)) = ({vn}:ℝ)/({vd}:ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hle : ({vn}:ℝ)/({vd}:ℝ) ≤ ({c}:ℝ)/1000000000000000 := by norm_num
  calc Real.log (({q}:ℝ)/({m}:ℝ))
      = Real.log (1 + (1:ℝ)/({m}:ℝ)) := by rw [hq]
    _ ≤ ∑ k ∈ Finset.range {n}, (-1:ℝ)^k * {w}^(k+1) / (k+1) := hL
    _ = ({vn}:ℝ)/({vd}:ℝ) := hV
    _ ≤ ({c}:ℝ)/1000000000000000 := hle
"""

per = (len(primes) + N - 1) // N
for k in range(N):
    sel = primes[k*per:(k+1)*per]
    if not sel: continue
    hard = sum(1 for p in sel if p[1] >= 5)
    header = lemma.rstrip("\n") + "\n\n"
    header += (f"-- t276 GENERATED (gen_bridge_full_t276.py) chunk {k}/{N-1}: "
               f"{len(sel)} instances ({hard} hard, n>=5). Full set = 101,325 = {len(primes)}.\n\n")
    out = S + f"/bridge_full32_c{k}_t276.lean"
    open(out, "w", encoding="utf-8").write(header + "\n".join(example(*p) for p in sel) + "\n")
    print("chunk", k, len(sel), "hard", hard, "->", out.split("/")[-1])
print("TOTAL", len(primes))
