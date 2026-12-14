# t276 generator: analytic bridge instances log(q/(q-1)) <= U_q via Lemma L + exact norm_num.
# FIXED vs the first cut: (1) header newline (the `-- ===` line had glued the first example,
# commenting it out -> "No goals to be solved"); (2) hV stated directly over R with
# (Vnum:R)/(Vden:R) and proved by `norm_num [Finset.sum_range_succ]` (probe T4) - no Q
# intermediate, no Rat.cast_div, no div_le_div_iff (dead in v4.33.1; it is div_le_div_iff0);
# (3) hle by plain `norm_num` (probe T2). Data: bridge_data_t276.json entries [q,n,Vn,Vd,c].
import json, sys

S = "C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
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

hard = [p for p in primes if p[1] >= 5]
easy = [p for p in primes if p[1] < 5]
mode = sys.argv[1] if len(sys.argv) > 1 else "smoke"
if mode == "smoke":
    sel = sorted(hard, key=lambda p: -p[1])[:3]
    out = S + "/slice_smoke_t276.lean"
elif mode == "slice1000":
    step = max(1, len(easy) // 624)
    sel = hard + easy[::step][:624]
    out = S + "/bridge_slice1000_t276.lean"
elif mode == "micro100":
    step = max(1, len(easy) // 64)
    sel = sorted(hard, key=lambda p: -p[1])[:36] + easy[::step][:64]
    out = S + "/bridge_micro100_t276.lean"
else:
    raise SystemExit("mode? smoke|slice1000|micro100")

header = lemma.rstrip("\n") + "\n\n"
header += f"-- t276 GENERATED (gen_bridge_slice_t276.py, mode {mode}): {len(sel)} prime instances.\n\n"
open(out, "w", encoding="utf-8").write(header + "\n".join(example(*p) for p in sel) + "\n")
print("wrote", out, len(sel), "examples; hard:", sum(1 for p in sel if p[1] >= 5))
