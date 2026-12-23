# t57/v2 GENERATED-MODE master files (t63 design fix): per-chunk NAMED index-based
# masters, balanced binary dispatch tree (depth <= 12, FLAT indent - the v1 cases-chain
# blew up quadratically: 133 MB/chunk from 2i-column nesting at 3167 levels).
#   theorem master : forall i in List.range n, Real.log (q/(q-1)) <= c/10^15
#   (q, c read via getD on the chunk's qslices/cslices data lists)
# Tree: by_cases i < mid splits [lo, lo+w); leaf w=1: i = lo by omega -> subst ->
# show (getD iota-reduces to the literal) -> hsub : (q:R)-1 = (m:R) by norm_num
# -> the VERBATIM t276 instance body (hq/hL/hV/hle/calc, all previously RC=0).
# Probes banked (t63): probe_induct3 RC=0 (cases mechanism), probe_depth2 RC=0 35s
# (3167-level depth OK w/ maxRecDepth 4e6 on BOTH def+theorem), master_probe RC=0 13s
# (real heavy bodies under show-defeq). Index-based form is what the gate's
# sum_le_sum step consumes directly (node indices, no pair extraction).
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
        m = q - 1
        out.append(i + "have hieq : i = " + str(lo) + " := by omega\n")
        out.append(i + "subst hieq\n")
        out.append(i + "show Real.log ((" + str(q) + ":" + REAL + ")/((" + str(q) + ":" + REAL + ") - 1)) " + LE + " (" + str(c) + ":" + REAL + ")/1000000000000000\n")
        out.append(i + "have hsub : ((" + str(q) + ":" + REAL + ") - 1) = (" + str(m) + ":" + REAL + ") := by norm_num\n")
        out.append(i + "rw [hsub]\n")
        out.append(body(q, n, vn, vd, c, ind) + "\n")
        return
    mid = lo + w // 2
    _ctr[0] += 1
    t = _ctr[0]
    out.append(i + "by_cases hbc" + str(t) + " : i < " + str(mid) + "\n")
    out.append(i + dot + "\n")
    tree(sel, lo, mid - lo, ind + 2, out)
    out.append(i + dot + " have hR" + str(t) + " : " + str(mid) + " " + LE + " i := by omega\n")
    tree(sel, mid, lo + w - mid, ind + 2, out)

def chunk_file(k, sel, total_note):
    n = len(sel)
    out = []
    out.append(lemma.rstrip("\n") + "\n\n")
    out.append("-- t57/v2 GENERATED (gen_bridge_master32_t57.py) chunk " + str(k) + "/" + str(N - 1) + ": "
               + str(n) + " instances (" + total_note + "). Named index-based master, balanced dispatch tree.\n"
               + "-- Bodies verbatim from gen_bridge_full32_t276.py (each RC=0 at t276).\n\n")
    out.append("namespace OMA.MasterC" + str(k) + "\n\n")
    qs = ", ".join(str(p[0]) for p in sel)
    cs = ", ".join(str(p[4]) for p in sel)
    out.append("set_option maxRecDepth 4000000 in\n")
    out.append("def qslices : List " + NAT + " := [" + qs + "]\n\n")
    out.append("set_option maxRecDepth 4000000 in\n")
    out.append("def cslices : List " + NAT + " := [" + cs + "]\n\n")
    out.append("def dfltN : " + NAT + " := 0\n\n")
    out.append("def P (i : " + NAT + ") : Prop := Real.log ((qslices.getD i dfltN : " + REAL + ")/((qslices.getD i dfltN : " + REAL + ") - 1)) "
               + LE + " (cslices.getD i dfltN : " + REAL + ")/1000000000000000\n\n")
    out.append("set_option maxRecDepth 4000000 in\n")
    out.append("set_option maxHeartbeats 32000000 in\n")
    out.append("theorem master : " + forall + " i " + inmem + " List.range " + str(n) + ", P i := by\n")
    out.append("  intro i hi\n")
    out.append("  simp only [List.mem_range] at hi\n")
    _ctr[0] = 0
    tree(sel, 0, n, 2, out)
    out.append("\nend OMA.MasterC" + str(k) + "\n")
    return "".join(out)

mode = sys.argv[1] if len(sys.argv) > 1 else "smoke"
if mode == "smoke":
    sel = primes[:3]
    txt = chunk_file(0, sel, "SMOKE: 3 hardest")
    open(STAGE + "/master_probe2_t57.lean", "w", encoding="utf-8").write(txt)
    print("wrote master_probe2_t57.lean", len(sel))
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
