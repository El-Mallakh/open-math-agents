# t306: gen/verify script for H2core_sharp_t306.lean (asserts clean + idempotent).
# The leaf was assembled inline this turn from section templates + the two lemma
# tactic-bodies extracted VERBATIM from unsloth-tmp/probe_t306.lean (which compiled
# RC=0 zero-warnings at the pin, compile_t306_probe_r4.log). This script is the
# banked guard: re-extract the literals from the t304 source, re-run every
# exact-arithmetic assert on the constants used in the leaf, byte-verify the
# embedded lemma bodies against the probe, check the theorem/def inventory, then
# rewrite the file only when all checks pass (idempotent no-op) + mirror to sandbox.
import re, os, sys, json, shutil
sys.set_int_max_str_digits(1000000)
from fractions import Fraction as F

repo = r"C:\Users\George\Documents\Unsloth Studio\Projects\Math-problems-863f7f93\open-math-agents"
sbx  = r"C:\Users\George\Documents\Unsloth Studio\Projects\Math-problems-863f7f93\sandbox\unsloth-tmp"
LEAF = os.path.join(repo, ".oma/scratch/H2core_sharp_t306.lean")
PROBE = os.path.join(repo, "unsloth-tmp/probe_t306.lean")
T304 = os.path.join(repo, ".oma/scratch/H2core_window_t304.lean")

# 1. literals: extract from t304, assert presence + digit counts in the leaf
t304 = open(T304, encoding="utf-8").read()
Pun = re.search(r"def Pun : ℕ := (\d+)", t304).group(1)
Pud = re.search(r"def Pud : ℕ := (\d+)", t304).group(1)
assert len(Pun) == 164 and len(Pud) == 164
leaf = open(LEAF, encoding="utf-8").read()
assert ("def Pun : ℕ := " + Pun) in leaf and ("def Pud : ℕ := " + Pud) in leaf

# 2. exact-arithmetic asserts on every constant used in the leaf
N = F(51607*25023, 10**6*25000)
assert (N.numerator, N.denominator) == (1291361961, 25000000000)
assert F(1093, 1092) <= F(25023, 25000)                      # intermediate corr < c
Pu = F(int(Pun), int(Pud))
u = (int(Pud) - int(Pun)) / F(int(Pun))
def S_even(u, n):   # S_{2n}: lower bound of log(1+u)
    s = F(0); pw = F(1)
    for k in range(1, 2*n+1):
        pw *= u
        s += pw/k if k % 2 == 1 else -pw/k
    return s
margin = S_even(u, 2) - N
assert margin > F(1, 10**7)                                   # quartic viable, exact
assert (1 - Pu) * F(25000, 25023) > F(1, 20)                  # clean form survives
assert (1 - Pu) * F(25000, 25023) > (1 - Pu) * F(546, 547)    # sharp > t304 algebraic

# 3. leaf constants appear verbatim (no drifted literals)
for lit in ["25023/25000", "1093", "1092", "51607/10^6", "1291361961"]:
    assert lit in leaf, lit

# 4. embedded lemma bodies == probe bodies (byte-identical, probe compiled RC=0)
probe = open(PROBE, encoding="utf-8").read()
def tactic_block(sig, end):
    i = probe.index(sig); j = probe.index(end)
    blk = probe[i:j]
    return blk[blk.index(":= by") + len(":= by"):]
bodyA = tactic_block("example (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :", "-- P4:")
bodyB = tactic_block("example (u : ℝ) (hu : 0 ≤ u) :", "-- P5:")
assert bodyA in leaf and bodyB in leaf

# 5. inventory
thms = re.findall(r"^theorem (\w+)", leaf, re.M)
assert thms == ["neg_log_one_sub_le", "log_one_add_ge", "factor_ne_zero",
    "factor_log_bound_sharp", "sum_lower_sharp", "sum_lower_clean_sharp",
    "sum_lower_Rlog", "neg_log_Pu_gt", "R_log_gt", "sum_lower_gt_decimal"], thms
defs = set(re.findall(r"^(?:noncomputable )?def (\w+)", leaf, re.M))
assert defs == {"factor", "Pun", "Pud", "uPu"}, defs
assert leaf.count("#print axioms") == 10

# 6. idempotent rewrite + mirror + evidence
before = open(LEAF, "rb").read()
open(LEAF, "w", encoding="utf-8").write(leaf)
assert open(LEAF, "rb").read() == before
shutil.copy(LEAF, os.path.join(sbx, "H2core_sharp_t306.lean"))
out = {"status": "ALL ASSERTS CLEAN; idempotent rewrite OK; sandbox mirror OK",
       "Pun_digits": len(Pun), "Pud_digits": len(Pud),
       "S4_margin_vs_N": f"{float(margin):.3e}",
       "theorems": len(thms), "leaf_lines": leaf.count(chr(10)) + 1}
json.dump(out, open(os.path.join(repo, "unsloth-tmp/t306_leaf_verify_results.json"), "w"), indent=1)
print(json.dumps(out, indent=1))
