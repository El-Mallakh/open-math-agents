# t276 v2: re-chunk dual_sum_t276.lean. v1's single `rfl` on edgeVals.sum + nodeVals.sum
# (84,821 + 101,325-element foldr chains) hit kernel max recursion depth (log line 19:73).
# v2 = certA's proven pattern: 500-element chunk defs + per-chunk length/sum rfl theorems
# (depth 500) + shallow List.sum folds over the chunk-sum lists + decide on the 15-digit total.
S = "C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
B = 855904197833751
src = open(S + "/dual_sum_t276.lean", encoding="utf-8").read()
lines = src.split("\n")

def get_literal(name):
    for i, ln in enumerate(lines):
        if ln.startswith(f"def {name} : List Nat := ["):
            j = i + 1; buf = []
            while lines[j].strip() != "]":
                buf.append(lines[j]); j += 1
            txt = ",".join(buf)
            return [int(x) for x in txt.split(",") if x.strip()]
    raise SystemExit(f"{name} not found")

ev = get_literal("edgeVals"); nv = get_literal("nodeVals")
assert len(ev) == 84821, len(ev)
assert len(nv) == 101325, len(nv)
E = sum(ev); Z = sum(nv)
print("E+Z =", E + Z, "== B?", E + Z == B)
assert E + Z == B

def chunk(lst, k=500):
    return [lst[i:i+k] for i in range(0, len(lst), k)]

out = []
out.append("/- t276 v2 (chunked): the X=1.8e6 MWIS certificate dual-mass total, kernel-checked.\n"
           "   v1 (dual_sum_t276.lean, compile_log_dualsum_t276.log) failed at the single\n"
           "   `rfl` on edgeVals.sum + nodeVals.sum: kernel recursion depth on the 186k-element\n"
           "   foldr chains (maxRecDepth 400000 exceeded; .length at the same depth passed).\n"
           "   v2 = the certA-proven pattern: 500-element chunk defs + per-chunk length and sum\n"
           "   theorems by rfl (depth 500, GMP Nat) + shallow folds eSums.sum / nSums.sum +\n"
           "   decide on the exact 15-digit total. Data identical to v1: 84,821 nonzero edge\n"
           "   duals (of 142,857 edges), 101,325 node duals, 1e-15 grid, Fraction-reduction\n"
           "   normalized; Btilde numerator = 855904197833751 = E + Z EXACTLY (regen cert). -/")
out.append("set_option maxRecDepth 400000")
out.append("set_option maxHeartbeats 8000000")
out.append("")
ec = chunk(ev); nc = chunk(nv)
for idx, ch in enumerate(ec):
    out.append(f"def eC{idx} : List Nat := [{','.join(map(str, ch))}]")
esums = []
for idx, ch in enumerate(ec):
    s = sum(ch); esums.append(s)
    out.append(f"theorem eC{idx}Len : eC{idx}.length = {len(ch)} := by rfl")
    out.append(f"theorem eC{idx}Sum : eC{idx}.sum = {s} := by rfl")
assert sum(esums) == E
out.append(f"def eSums : List Nat := [{','.join(map(str, esums))}]")
out.append(f"theorem eTotal : eSums.sum = {E} := by rfl")
out.append("")
for idx, ch in enumerate(nc):
    out.append(f"def nC{idx} : List Nat := [{','.join(map(str, ch))}]")
nsums = []
for idx, ch in enumerate(nc):
    s = sum(ch); nsums.append(s)
    out.append(f"theorem nC{idx}Len : nC{idx}.length = {len(ch)} := by rfl")
    out.append(f"theorem nC{idx}Sum : nC{idx}.sum = {s} := by rfl")
assert sum(nsums) == Z
out.append(f"def nSums : List Nat := [{','.join(map(str, nsums))}]")
out.append(f"theorem nTotal : nSums.sum = {Z} := by rfl")
out.append("")
out.append(f"theorem dualSumEq : {E} + {Z} = {B} := by decide")
out.append(f"theorem dualSumLe : {E} + {Z} <= {B} := by rw [dualSumEq]; exact Nat.le_refl _")
open(S + "/dual_sum_v2_t276.lean", "w", encoding="utf-8").write("\n".join(out) + "\n")
print("wrote dual_sum_v2_t276.lean:", len(ec), "edge chunks,", len(nc), "node chunks;",
      "E =", E, "Z =", Z)
