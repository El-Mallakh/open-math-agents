# t51 gen_nodup: per-node Nodup kernelization (the hnd obligation of certificate_duality).
# The t50 file's okInc gate checks (e < 142857 && y = yAt e) per pair but NOT that each
# edge index appears at most once per node (hnd : List.Nodup ((inc q).map Prod.fst)).
# Emitter invariant (verified here, zero failures): each node's pair list has strictly
# ASCENDING edge indices -> pairwise (<) -> Nodup (List.Pairwise.imp ne_of_lt in Lean).
# Kernel check: sortedLt is a structural-recursive Bool fn, O(n) adjacent comparisons;
# one List.all rfl per 500-node chunk (the proven chunked pattern).
import json

S = "C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
d = json.load(open(S + "/cert_check_data_t276.json"))
nodes = d["nodes"]
n_edges, n_nodes = d["n_edges"], d["n_nodes"]
assert (n_edges, n_nodes) == (142857, 101325)
assert len(nodes) == n_nodes
assert all(nodes[i][0] == i for i in range(n_nodes)), "node index order"

# ---- pre-checks: strictly ascending edge indices per node (=> Nodup), range ----
tot = 0
for idx, q, c, pairs, kz in nodes:
    es = [e for e, y in pairs]
    assert all(es[i] < es[i + 1] for i in range(len(es) - 1)), ("ascending", idx)
    assert all(0 <= e < n_edges for e in es), ("range", idx)
    tot += len(es)
print("pre-checks OK; nodes:", len(nodes), "indices:", tot)

def chunks(lst, k=500):
    return [lst[i:i + k] for i in range(0, len(lst), k)]

nd_chunks = chunks([(n[0], [e for e, y in n[3]]) for n in nodes])
assert len(nd_chunks) == 203

out = []
w = out.append
w("/- t51 GENERATED (gen_nodup_t51.py): per-node Nodup kernelization for the H1 wiring.")
w("   Data: cert_check_data_t276.json. Per node: edge-index list (ascending per the")
w("   emitter invariant, re-verified in Python pre-checks: zero failures, 101,325")
w("   nodes / 169,642 indices). sortedLt = structural-recursive adjacent <",)
w("   strict-less check (O(n)); one List.all rfl per 500-node chunk; ascending")
w("   gives Nodup via List.Pairwise.imp (Nat.ne_of_lt) in the wiring tail.")
w("   Credit: @El-Mallakh. Compile: lake env lean from C:\\fc\\formal-conjectures. -/")
w("")
w("set_option maxRecDepth 400000")
w("set_option maxHeartbeats 8000000")
w("")
w("namespace OMA.A254576NodupT51")
w("")
w("/-- Adjacent strict-less chain: O(n) kernel reduction, no dedup blowup. -/")
w("def sortedLt : List Nat -> Bool")
w("  | [] => true")
w("  | [_] => true")
w("  | a :: b :: t => a < b && sortedLt (b :: t)")
w("")
w("def okNodeND : Nat \u00d7 List Nat \u2192 Bool")
w("  | (_, ks) => sortedLt ks")
w("")
for j, ch in enumerate(nd_chunks):
    w(f"def nd{j:03d} : List (Nat \u00d7 List Nat) := [")
    for (q, es) in ch:
        w(f"({q},{es}),")
    w("]")
    w(f"theorem f_nd{j:03d} : nd{j:03d}.all okNodeND = true := by rfl")
    w("")
w("end OMA.A254576NodupT51")
txt = "\n".join(out) + "\n"
open(S + "/cert_nodup_t51.lean", "w", encoding="utf-8").write(txt)
print("emitted cert_nodup_t51.lean:", len(txt.encode()), "bytes,", txt.count("\n"), "lines")
print("theorems:", sum(1 for l in out if l.startswith("theorem ")))
