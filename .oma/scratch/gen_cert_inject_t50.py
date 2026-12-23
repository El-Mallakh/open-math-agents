# t50 gen_cert_inject: the H1-gate data-injection generator (t49 NEXT QUEUE item 2).
# Emits cert_inject_t50.lean: kernel-checkable chunked data for the H1 wiring
# (certificate_duality instantiation, bridge_mass_t277.lean):
#   * Y  = global edge-dual array, 142,857 entries (1e-15 grid, zeros for the
#     58,036 massless edges), padded to 143,000 = 286 x 500 blocks;
#   * per-node incidence pairs (edgeIdx, y) from cert_check_data_t276.json,
#     169,642 pairs over 101,325 nodes, pair-budget chunks (<= 3,000 pairs,
#     <= 500 nodes; t52 re-chunk), each
#     chunk checked by one List.all rfl (okInc: e < 142857 && y = yAt e,
#     yAt = block getD access, the probe_lemmas_t278 architecture);
#   * Z  = node slacks kappa in node-index order, 203 chunks;
#   * per-block length + sum rfl theorems, shallow-fold totals by decide
#     (the dual_sum_v2_t276 / certA proven pattern; single rfl on the flat
#     143k/186k folds hits the kernel recursion wall - wiki failure note).
# Python pre-checks (this file, before emitting): every pre-check must pass.
import json

S = "C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
d = json.load(open(S + "/cert_check_data_t276.json"))
nodes = d["nodes"]
n_edges, n_nodes = d["n_edges"], d["n_nodes"]
assert (n_edges, n_nodes) == (142857, 101325)
E_TARGET, Z_TARGET, B = 608145378634098, 247758819199653, 855904197833751

# ---- pre-checks (t50, all must pass; mirrors the turn's interactive audit) ----
assert len(nodes) == n_nodes
assert all(nodes[i][0] == i for i in range(n_nodes)), "node index order"
emap = {}
tot_pairs = 0
for idx, q, c, pairs, kz in nodes:
    tot_pairs += len(pairs)
    s = 0
    for e, y in pairs:
        assert 0 <= e < n_edges, (idx, e)
        if e in emap:
            assert emap[e] == y, ("conflict", idx, e)
        else:
            emap[e] = y
        s += y
    assert c <= s + kz, ("FileA", idx)   # re-check of cert_check_full_t276 RC=0
Yfull = [emap.get(e, 0) for e in range(n_edges)]
assert sum(Yfull) == E_TARGET
assert sum(1 for v in Yfull if v != 0) == 84821
Zall = [n[4] for n in nodes]
assert sum(Zall) == Z_TARGET and E_TARGET + Z_TARGET == B
print("pre-checks OK; pairs:", tot_pairs, "distinct edges:", len(emap))

# ---- padding / chunking ----
PAD_TO = 143000                      # 286 * 500
assert PAD_TO % 500 == 0 and PAD_TO >= n_edges
Ypad = Yfull + [0] * (PAD_TO - n_edges)
assert len(Ypad) == PAD_TO and sum(Ypad) == E_TARGET
NB_Y = PAD_TO // 500                 # 286

def chunks(lst, k=500):
    return [lst[i:i+k] for i in range(0, len(lst), k)]

yblocks = chunks(Ypad)               # all length 500 by construction
assert all(len(b) == 500 for b in yblocks) and len(yblocks) == NB_Y
zblocks = chunks(Zall)
assert sum(len(b) == 500 for b in zblocks) == len(zblocks) - 1
# t52: pair-budget chunking. Node-count chunking put 60,343 pairs in chunk 000
# (nodes 0-499 carry the skew; median chunk 454 pairs) -> maxRecDepth on the def
# + 8M-heartbeat whnf timeout on its rfl. Cap by PAIRS instead (3,000/chunk ~
# the largest chunk that compiled clean in the t50 r1 run) AND nodes (500).
# inc-chunk boundaries are layout-independent of the 500-block yAt structure.
# A single node can carry >10k pairs (max 13,973) - past the banked ~10k
# element kernel fold wall. Split big nodes into <= SUB_CAP sub-entries
# (idx, pairs_slice): okInc is a per-entry ps.all, so the emitted
# "every pair passes" semantics is preserved exactly.
SUB_CAP = 2000
inc_items = []
for (idx, pairs) in [(n[0], n[3]) for n in nodes]:
    if len(pairs) <= SUB_CAP:
        inc_items.append((idx, pairs))
    else:
        for j in range(0, len(pairs), SUB_CAP):
            inc_items.append((idx, pairs[j:j + SUB_CAP]))
PAIR_CAP, NODE_CAP = 3000, 500
inc_chunks, _cur, _cp = [], [], 0
for _item in inc_items:
    _np = len(_item[1])
    if _cur and (len(_cur) >= NODE_CAP or _cp + _np > PAIR_CAP):
        inc_chunks.append(_cur); _cur, _cp = [], 0
    _cur.append(_item); _cp += _np
if _cur: inc_chunks.append(_cur)
assert sum(len(c) for c in inc_chunks) == len(inc_items)
assert len(inc_items) >= len(nodes)
assert all(len(c) <= NODE_CAP for c in inc_chunks)
assert all(len(it[1]) <= SUB_CAP for c in inc_chunks for it in c)
_max_chunk_pairs = max(sum(len(it[1]) for it in c) for c in inc_chunks)
_max_node_pairs = max(len(it[1]) for it in inc_items)
assert _max_chunk_pairs <= max(PAIR_CAP, _max_node_pairs)
assert sum(len(it[1]) for c in inc_chunks for it in c) == tot_pairs
print("inc chunking: items=", len(inc_items), "chunks=", len(inc_chunks), "max pairs/chunk=", _max_chunk_pairs, "max single-node pairs=", _max_node_pairs)

# ---- emit ----
out = []
w = out.append
w("/- t50 GENERATED (gen_cert_inject_t50.py): H1-gate data injection for the")
w("   certificate_duality wiring (bridge_mass_t277.lean). Source: cert_check_data_t276.json")
w("   (t276 regen; 101,325 nodes, 142,857 edges, 84,821 carrying dual mass).")
w("   Y = full edge-dual array (zeros for massless edges) padded to 143,000 = 286x500;")
w("   inc-chunks = per-node emitted pairs (edgeIdx, y), 203 chunks of <=500 nodes, each")
w("   chunk ONE List.all rfl (okPair: e < 142857 && y = yAt e, block getD access per the")
w("   probe_lemmas_t278 r4 architecture); Z = node slacks in node-index order, 203 chunks.")
w("   Per-block length+sum rfl theorems; shallow-fold 15-digit totals by decide")
w("   (dual_sum_v2_t276 / certA proven pattern - never one rfl on the flat fold).")
w("   Python pre-checks passed at generation: 169,642 pairs, 84,821 distinct edges,")
w("   zero conflicts, File-A c <= sum+y+kappa re-checked per node, E+Z = B exact.")
w("   Credit: @El-Mallakh. Compile: lake env lean from C:\\fc\\formal-conjectures. -/\n")
w("set_option maxRecDepth 400000")
w("set_option maxHeartbeats 8000000\n")
w("namespace OMA.A254576InjectT50\n")

def emit_list(name, values, per_line=10):
    w(f"def {name} : List Nat := [")
    for i in range(0, len(values), per_line):
        row = values[i:i+per_line]
        tail = "," if i + per_line < len(values) else ""
        w("  " + ",".join(str(v) for v in row) + tail)
    w("]\n")

for i, b in enumerate(yblocks):
    emit_list(f"yb{i:03d}", b)
for i, b in enumerate(zblocks):
    emit_list(f"zb{i:03d}", b)

w("def yblocks : List (List Nat) := [" + ",".join(f"yb{i:03d}" for i in range(NB_Y)) + "]\n")
w(f"def zblocks : List (List Nat) := [" + ",".join(f"zb{i:03d}" for i in range(len(zblocks))) + "]\n")
w("/-- Flat global edge-dual array (143,000 = 286x500, zeros included). -/")
w("def ynat : List Nat := yblocks.foldr (· ++ ·) []\n")
w("/-- Block-local accessor: yAt k = k-th entry of the flat Y array. -/")
w("def yAt (k : Nat) : Nat := (yblocks.getD (k / 500) []).getD (k % 500) 0\n")
w("/-- Block-local accessor for the node-slack array Z (node-index order). -/")
w("def zAt (k : Nat) : Nat := (zblocks.getD (k / 500) []).getD (k % 500) 0\n")
w("/-- Pair gate: edge index in range AND emitted dual equals the global dual. -/")
w("def okPair (p : Nat × Nat) : Bool := p.1 < 142857 && (p.2 = yAt p.1)\n")
w("/-- Node gate: every emitted pair passes okPair. -/")
w("def okInc : Nat × List (Nat × Nat) → Bool")
w("  | (_, ps) => ps.all okPair\n")

for i, ch in enumerate(inc_chunks):
    w(f"set_option maxRecDepth 2000000 in\ndef inc{i:03d} : List (Nat × List (Nat × Nat)) := [")
    for (idx, pairs) in ch:
        pr = ",".join(f"({e},{y})" for (e, y) in pairs)
        w(f"  ({idx},[{pr}])" + "," if (idx, pairs) != ch[-1] else f"  ({idx},[{pr}])")
    w("]\n")
    # 64M-heartbeat bump as cheap insurance (default 8M passed every chunk in
    # the t50 r1 run except the 60k-pair outlier; budget only costs wall-clock
    # on declarations that actually grind).
    w(f"set_option maxHeartbeats 64000000 in\ntheorem f_inc{i:03d} : inc{i:03d}.all okInc = true := by rfl\n")

for i in range(NB_Y):
    w(f"theorem f_yb{i:03d}_len : yb{i:03d}.length = 500 := by rfl")
    w(f"theorem f_yb{i:03d}_sum : yb{i:03d}.sum = {sum(yblocks[i])} := by rfl")
w("")
for i, b in enumerate(zblocks):
    w(f"theorem f_zb{i:03d}_len : zb{i:03d}.length = {len(b)} := by rfl")
    w(f"theorem f_zb{i:03d}_sum : zb{i:03d}.sum = {sum(b)} := by rfl")
w("")

emit_list("yblkSums", [sum(b) for b in yblocks], per_line=4)
emit_list("zblkSums", [sum(b) for b in zblocks], per_line=4)
w("theorem f_yblocks_card : yblocks.length = 286 := by rfl")
w(f"theorem f_ymass : yblkSums.sum = {E_TARGET} := by decide")
w(f"theorem f_zmass : zblkSums.sum = {Z_TARGET} := by decide")
w(f"theorem f_mass_total : yblkSums.sum + zblkSums.sum = {B} := by decide\n")
w("end OMA.A254576InjectT50\n")

txt = "\n".join(out)
open(S + "/cert_inject_t50.lean", "w", encoding="utf-8").write(txt)
print("emitted cert_inject_t50.lean:", len(txt), "bytes,", txt.count(chr(10)), "lines")
print("theorems: inc folds", len(inc_chunks), "| yb len+sum", 2*NB_Y, "| zb len+sum", 2*len(zblocks), "| totals 5")
