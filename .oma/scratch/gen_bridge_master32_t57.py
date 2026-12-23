# t57/v3 GENERATED-MODE master files (t66 REDESIGN after canary r2 OOM: the
# v2 single-declaration 3167-leaf tree with INLINE heavy bodies hit 76 GB RSS /
# 37 min / std::bad_alloc - elaborator memory scales with declaration size):
#   theorem master : forall i in List.range n, Real.log (q/(q-1)) <= c/10^15
#   (q, c read via getD on the chunk's qslices/cslices data lists)
# v3 SPLIT: each heavy instance becomes its OWN standalone theorem
#   leafNNNNN : Real.log ((q:R)/((q:R)-1)) <= (c:R)/10^15 := by hsub+body
# (verbatim t276 body, per-declaration memory bounded, options per leaf);
# the dispatch tree keeps ONLY the cheap part: by_cases i < mid (depth <= 12),
# leaf: i = lo by omega -> subst -> show (getD iota-reduces, probe bank) ->
# exact leafNNNNN. The tree-with-trivial-leaves shape is probe-proven
# (probe_depth2 RC=0 35s at 3167 depth). Module names are TOP-LEVEL
# (bridge_full32_cK_t276) to match the gate's staged imports (t66 fix: the
# gate imported OMA.MasterCK which never resolves against top-level staging).
# Usage: python gen_bridge_master32_t57.py smoke | full [chunkidx]
import json, sys
S = "C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
STAGE = "C:/fc/formal-conjectures/scratch_stage"
N = 32
SUM = "\u2211"
LE = "\u2264"
forall = "\u2200"
inmem = "\u2208"
dot = "\u00b7"
NAT = "\u2115"
REAL = "\u211d"
d = json.load(open(S + "/bridge_data_t276.json"))
primes = d["primes"]
lemma = open(S + "/log_altsum_t276.lean", encoding="utf-8").read()

BODY = (
    "{i}have hq : ({q}:" + REAL + ")/({m}:" + REAL + ") = 1 + (1:" + REAL + ")/({m}:" + REAL + ") := by norm_num\n"
    "{i}have hL := log_one_add_le_altSum ((1:" + REAL + ")/({m}:" + REAL + ")) (by positivity) {n} (by decide)\n"
    "{i}have hV : (" + SUM + " k " + inmem + " Finset.range {n}, (-1:" + REAL + ")^k * ((1:" + REAL + ")/({m}:" + REAL + "))^(k+1) / (k+1)) = ({vn}:" + REAL + ")/({vd}:" + REAL + ") := by\n"
    "{i}  norm_num [Finset.sum_range_succ]\n"
    "{i}have hle : ({vn}:" + REAL + ")/({vd}:" + REAL + ") " + LE + " ({c}:" + REAL + ")/1000000000000000 := by norm_num\n"
    "{i}calc Real.log (({q}:" + REAL + ")/({m}:" + REAL + "))\n"
    "{i}    = Real.log (1 + (1:" + REAL + ")/({m}:" + REAL + ")) := by rw [hq]\n"
    "{i}  _ " + LE + " " + SUM + " k " + inmem + " Finset.range {n}, (-1:" + REAL + ")^k * ((1:" + REAL + ")/({m}:" + REAL + "))^(k+1) / (k+1) := hL\n"
    "{i}  _ = ({vn}:" + REAL + ")/({vd}:" + REAL + ") := hV\n"
    "{i}  _ " + LE + " ({c}:" + REAL + ")/1000000000000000 := hle"
)

def body(q, n, vn, vd, c, ind):
    m = q - 1
    i = " " * ind
    return BODY.format(i=i, q=q, m=m, n=n, vn=vn, vd=vd, c=c)

_ctr = [0]

def tree(sel, lo, w, ind, out):
    i = " " * ind
    if w == 1:
        q, n, vn, vd, c = sel[lo]
        out.append(i + "have hieq : i = " + str(lo) + " := by omega\n")
        out.append(i + "subst hieq\n")
        out.append(i + "show Real.log ((" + str(q) + ":" + REAL + ")/((" + str(q) + ":" + REAL + ") - 1)) " + LE + " (" + str(c) + ":" + REAL + ")/1000000000000000\n")
        out.append(i + "exact leaf" + str(lo).zfill(5) + "\n")
        return
    mid = lo + w // 2
    _ctr[0] += 1
    t = _ctr[0]
    out.append(i + "by_cases hbc" + str(t) + " : i < " + str(mid) + "\n")
    out.append(i + dot + "\n")
    tree(sel, lo, mid - lo, ind + 2, out)
    out.append(i + dot + " have hR" + str(t) + " : " + str(mid) + " " + LE + " i := by omega\n")
    tree(sel, mid, lo + w - mid, ind + 2, out)

def chunk_file(k, sel, total_note, ns=None):
    n = len(sel)
    # t69 split mode: ns overrides the namespace (OMA.SplitCKSj) so one logical
    # chunk can be sharded into <=400-leaf sub-files (canary v3 OOM: 3167
    # standalone leaves/file still accumulate ~57+ GB; probe400 = RC=0, 4m05s,
    # 7.1 GB peak, 22.8 MB olean - the calibrated unit).
    nsname = ns if ns is not None else "OMA.MasterC" + str(k)
    out = []
    out.append(lemma.rstrip("\n") + "\n\n")
    out.append("-- t57/v2 GENERATED (gen_bridge_master32_t57.py) chunk " + str(k) + "/" + str(N - 1) + ": "
               + str(n) + " instances (" + total_note + "). Named index-based master, balanced dispatch tree.\n"
               + "-- Bodies verbatim from gen_bridge_full32_t276.py (each RC=0 at t276).\n\n")
    out.append("namespace " + nsname + "\n\n")
    qs = ", ".join(str(p[0]) for p in sel)
    cs = ", ".join(str(p[4]) for p in sel)
    out.append("set_option maxRecDepth 4000000 in\n")
    out.append("def qslices : List " + NAT + " := [" + qs + "]\n\n")
    out.append("set_option maxRecDepth 4000000 in\n")
    out.append("def cslices : List " + NAT + " := [" + cs + "]\n\n")
    out.append("def dfltN : " + NAT + " := 0\n\n")
    out.append("def P (i : " + NAT + ") : Prop := Real.log ((qslices.getD i dfltN : " + REAL + ")/((qslices.getD i dfltN : " + REAL + ") - 1)) "
               + LE + " (cslices.getD i dfltN : " + REAL + ")/1000000000000000\n\n")
    # v3: standalone heavy leaf theorems (bounded per-declaration memory).
    # NOTE: loop vars must NOT shadow n (= len(sel)) - t66 r1 bug: `n` rebound
    # to the last instance's degree (3) and shrank the dispatch tree to range 3.
    for lo, (q, deg, vn, vd, c) in enumerate(sel):
        m = q - 1
        out.append("set_option maxRecDepth 4000000 in\nset_option maxHeartbeats 16000000 in\n")
        out.append("theorem leaf" + str(lo).zfill(5) + " : Real.log ((" + str(q) + ":" + REAL + ")/((" + str(q) + ":" + REAL + ") - 1)) "
                   + LE + " (" + str(c) + ":" + REAL + ")/1000000000000000 := by\n")
        out.append("  have hsub : ((" + str(q) + ":" + REAL + ") - 1) = (" + str(m) + ":" + REAL + ") := by norm_num\n")
        out.append("  rw [hsub]\n")
        out.append(body(q, deg, vn, vd, c, 2) + "\n")
    out.append("set_option maxRecDepth 4000000 in\n")
    out.append("set_option maxHeartbeats 32000000 in\n")
    out.append("theorem master : " + forall + " i " + inmem + " List.range " + str(n) + ", P i := by\n")
    out.append("  intro i hi\n")
    out.append("  simp only [List.mem_range] at hi\n")
    _ctr[0] = 0
    tree(sel, 0, n, 2, out)
    out.append("\nend " + nsname + "\n")
    return "".join(out)

mode = sys.argv[1] if len(sys.argv) > 1 else "smoke"
if mode == "probe":
    # t69: file-split sizing probe - canary v3 OOM'd at 3167 standalone leaves
    # (environment accumulates per declaration); N calibrates leaves/file.
    nn = int(sys.argv[2])
    sel = primes[:nn]
    txt = chunk_file(0, sel, "PROBE: first " + str(nn))
    open(STAGE + "/probe_master" + str(nn) + "_t69.lean", "w", encoding="utf-8").write(txt)
    print("wrote probe_master" + str(nn) + "_t69.lean", len(sel))
elif mode == "smoke":
    sel = primes[:3]
    txt = chunk_file(0, sel, "SMOKE: 3 hardest")
    open(STAGE + "/master_probe2_t57.lean", "w", encoding="utf-8").write(txt)
    print("wrote master_probe2_t57.lean", len(sel))
elif mode == "split":
    # t69: shard every logical chunk into <=400-leaf sub-files, global order
    # preserved: global index = k*per_chunk + j*blk + i (gate maps via plistAt).
    blk = 400
    per_chunk = (len(primes) + N - 1) // N
    total_files = 0
    for k in range(N):
        base = k * per_chunk
        chunk = primes[base:base + per_chunk]
        nsub = (len(chunk) + blk - 1) // blk
        for j in range(nsub):
            sel = chunk[j * blk:(j + 1) * blk]
            hard = sum(1 for p in sel if p[1] >= 5)
            ns = "OMA.SplitC" + str(k) + "S" + str(j)
            txt = chunk_file(k, sel, str(hard) + " hard, n>=5", ns=ns)
            out = STAGE + "/bridge_split_c" + str(k) + "_s" + str(j) + "_t276.lean"
            open(out, "w", encoding="utf-8").write(txt)
            total_files += 1
    print("split files:", total_files, "total nodes:", len(primes), "per_chunk:", per_chunk, "blk:", blk)
elif mode == "full":
    only = int(sys.argv[2]) if len(sys.argv) > 2 else None
    per = (len(primes) + N - 1) // N
    for k in range(N):
        if only is not None and k != only:
            continue
        sel = primes[k * per:(k + 1) * per]
        if not sel:
            continue
        hard = sum(1 for p in sel if p[1] >= 5)
        txt = chunk_file(k, sel, str(hard) + " hard, n>=5")
        out = S + "/bridge_full32_c" + str(k) + "_t276.lean"
        open(out, "w", encoding="utf-8").write(txt)
        print("chunk", k, len(sel), "hard", hard, "->", out.split("/")[-1], len(txt) // 1000000, "MB")
    print("TOTAL", len(primes))
