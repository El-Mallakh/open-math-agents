# t52 gen_fileA2: the File-A re-issue in yAt form - the LAST data certificate the
# H1 wire tail needs (Design B' architecture, banked in NOTES t52).
#
# Why: the tail's hypotheses are FORALL q IN S (variable q - the leaf's m-world),
# while every certified fact is a literal per-node list. The uniform route:
#   * inc q := indices(q).map (fun e => (e, (yAt e : Q))) with indices(q) read
#     node-aligned from the nodup-t51 chunks via getD (q/500, q%500);
#   * hcons/hidx/hnd discharge uniformly from the nodup + range certificates;
#   * hnode needs c_q <= ((indices(q).map yAt).sum : Q) + kappa_q PER VARIABLE q -
#     the original File-A (cert_check_full_t276.lean, RC=0) checks the RAW pair
#     sums instead, so this file re-checks the SAME inequality with the sums
#     computed through yAt (the block-getD global-dual accessor).
# Layout mirrors cert_check_full_t276 EXACTLY (node-aligned 500-node chunks,
# 203 chunks, last 325) EXCEPT chunk 0: nodes 0-4 (q = 7,13,17,19,23 - all
# admissible, all in S possible) carry 13,973/6,382/4,580/4,035/3,256 indices;
# one all-theorem over nodes 0-499 = 60,343 yAt lookups = the r1 timeout zone,
# so nodes 0-4 get INDIVIDUAL theorems (<= 14k lookups each, ~1.9M hb at the
# r1-observed ~133 hb/lookup, 64M bump = 34x margin) and nodes 5-499 get their
# own all-theorem (~28k lookups, 64M bump).
# Self-contained on purpose (own yblocks/yAt copy, no import/staging dependency;
# the yb SUM theorems are omitted - hmass lives in the inject cert).
# Python pre-checks: every one must pass before emitting.
import json

S = "C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
d = json.load(open(S + "/cert_check_data_t276.json"))
nodes = d["nodes"]
n_edges, n_nodes = d["n_edges"], d["n_nodes"]
assert (n_edges, n_nodes) == (142857, 101325)

# ---- build Yfull + pre-checks ----
emap = {}
for idx, q, c, pairs, kz in nodes:
    for e, y in pairs:
        assert 0 <= e < n_edges
        assert emap.get(e, y) == y
        emap[e] = y
Yfull = [emap.get(e, 0) for e in range(n_edges)]

# File-A re-check in yAt form + raw-form agreement + range + layout
tot_idx = 0
for idx, q, c, pairs, kz in nodes:
    idxs = [e for e, y in pairs]
    raw = sum(y for e, y in pairs)
    yat = sum(Yfull[e] for e in idxs)
    assert raw == yat, ("dual mismatch", idx)          # pairs carry the global duals
    assert c <= yat + kz, ("FileA-yAt", idx)           # the re-issued inequality
    assert all(e < 142857 for e in idxs)
    assert idxs == sorted(idxs) and len(set(idxs)) == len(idxs), ("ascending", idx)
    tot_idx += len(idxs)
assert tot_idx == 169642
qs = [n[1] for n in nodes]
assert all(qs[i] < qs[i+1] for i in range(len(qs)-1))
nd_chunks = [nodes[i:i+500] for i in range(0, n_nodes, 500)]
assert len(nd_chunks) == 203 and len(nd_chunks[-1]) == 325
print("pre-checks OK; yAt-form File-A verified for all 101,325 nodes")

# ---- emit ----
out = []
w = out.append
w("/- t52 GENERATED (gen_fileA2_t52.py): File-A re-issue in yAt form. Per node q:")
w("   c_q <= (sum of yAt e over q's incident edge indices) + kappa_q, all Nat,")
w("   node-aligned 500-node chunks (mirrors cert_check_full_t276.lean layout);")
w("   chunk 0 split: nodes 0-4 individual theorems (oversized index lists),")
w("   nodes 5-499 one all-theorem. yAt = block-getD accessor over the 286x500")
w("   y-blocks (same architecture as cert_inject_t50). Also: per-node range check")
w("   e < 142857 (hidx) and node-aligned c-blocks with per-block length theorems")
w("   (the tail reads c_q by getD (q/500) (q%500)). Namespace-collision-free. -/")
w("")
w("namespace OMA.A254576FileA2T52")
w("")

def emit_list(name, values, per_line=10):
    w(f"def {name} : List Nat := [")
    for i in range(0, len(values), per_line):
        row = ",".join(str(v) for v in values[i:i+per_line])
        w("  " + row + ("," if i + per_line < len(values) else ""))
    w("]\n")

# y-blocks (286 x 500, zeros for massless edges) - data only, no sum theorems
PAD_TO = 143000
Ypad = Yfull + [0] * (PAD_TO - n_edges)
assert len(Ypad) == PAD_TO
yblocks = [Ypad[i:i+500] for i in range(0, PAD_TO, 500)]
assert len(yblocks) == 286 and all(len(b) == 500 for b in yblocks)
for i, b in enumerate(yblocks):
    emit_list(f"yb{i:03d}", b)
w("def yblocks : List (List Nat) := [" + ",".join(f"yb{i:03d}" for i in range(286)) + "]\n")
w("def yAt (k : Nat) : Nat := (yblocks.getD (k / 500) []).getD (k % 500) 0\n")
w("/-- Node gate, yAt form: c <= (sum of yAt over indices) + kappa. -/")
w("def okNodeA2 : Nat × List Nat × Nat → Bool")
w("  | (c, is, kz) => c <= (is.map yAt).sum + kz\n")
w("/-- Range gate: every incident edge index < 142857. -/")
w("def okNodeRng : Nat × List Nat × Nat → Bool")
w("  | (_, is, _) => is.all (fun e => e < 142857)\n")

BUMP = "set_option maxRecDepth 2000000 in\nset_option maxHeartbeats 64000000 in\n"

def entry(n):
    idx, q, c, pairs, kz = n
    is_ = ",".join(str(e) for e, y in pairs)
    return f"({c},[{is_}],{kz})"

# chunk 0: nodes 0-4 individual (BOTH gates), nodes 5-499 grouped
for n in nodes[:5]:
    # names f_a2_nd*/f_a2_rnd* - NOT f_a2_a2*/f_a2_rng*: those would collide
    # with the chunk theorems f_a2_a2001..004 / f_a2_rng001..004 (chunks 1-4).
    w(BUMP + f"theorem f_a2_rnd{ n[0]:03d} : okNodeRng {entry(n)} = true := by rfl")
    w(BUMP + f"theorem f_a2_nd{ n[0]:03d} : okNodeA2 {entry(n)} = true := by rfl")
w("")
rest0 = nodes[5:500]
# t59 LESSON: a2c*b defs carry NESTED list literals (per-tuple index lists up to
# ~1200 elems); elaborating them nests List.cons past default maxRecDepth 512 and
# then hits the heartbeat wall at LCNF simp. BUMP is mandatory on these defs too,
# not just the theorems (probe_a2c00b v1-v4, 2026-12-22).
w(BUMP + "def a2c00b : List (Nat × List Nat × Nat) := [")
for i, n in enumerate(rest0):
    w("  " + entry(n) + ("," if i < len(rest0)-1 else ""))
w("]\n")
w(BUMP + "theorem f_a2_rng00b : a2c00b.all okNodeRng = true := by rfl")
w(BUMP + "theorem f_a2_a200b : a2c00b.all okNodeA2 = true := by rfl\n")

# chunks 1..202: node-aligned (nodes 500+), same as nodup/File-A layout
n_chunk_thms = 0
for j in range(1, 203):
    ch = nodes[j*500:(j+1)*500]
    w(BUMP + f"def a2c{j:03d} : List (Nat × List Nat × Nat) := [")
    for i, n in enumerate(ch):
        w("  " + entry(n) + ("," if i < len(ch)-1 else ""))
    w("]\n")
    w(BUMP + f"theorem f_a2_rng{j:03d} : a2c{j:03d}.all okNodeRng = true := by rfl")
    w(BUMP + f"theorem f_a2_a2{j:03d} : a2c{j:03d}.all okNodeA2 = true := by rfl\n")
    n_chunk_thms += 1

# c-blocks: node-aligned c_q access for the tail (W q := (cAt q : Q))
cblocks = [nodes[i:i+500] for i in range(0, n_nodes, 500)]
for j, b in enumerate(cblocks):
    emit_list(f"cb{j:03d}", [n[2] for n in b])
w("def cblocks : List (List Nat) := [" + ",".join(f"cb{j:03d}" for j in range(203)) + "]\n")
for j, b in enumerate(cblocks):
    w(BUMP + f"theorem f_cb{j:03d}_len : cb{j:03d}.length = {len(b)} := by rfl")
w("")
w(BUMP + "theorem f_cblocks_card : cblocks.length = 203 := by rfl\n")
w("end OMA.A254576FileA2T52\n")

txt = "\n".join(out)
open(S + "/cert_fileA2_t52.lean", "w", encoding="utf-8").write(txt)
print("emitted cert_fileA2_t52.lean:", len(txt), "bytes,", txt.count(chr(10)), "lines")
print("theorems: individual", 10, "| chunk all-thms", 2 + 2*n_chunk_thms, "| cb len", 203, "| card 1")
