# t74 PRE-CHECK: wmatch/chunkmatch lineage data verification (Python, no kernel).
# PURPOSE: de-risk the gate's 512 bounded decides - proves their statements are
#   data-true BEFORE the multi-hour gate compile:
#   (1) W table parsed from Lean sources (a2indivT56 + a2c00b + a2c001..a2c202,
#       recChunks order, 500/chunk) == 101,325 records;
#   (2) W[r] == bridge_data_t276.json primes[r][4] (c) for all r - 0 mismatches;
#   (3) all 256 generated split files' qslices/cslices reassemble to the global
#       (q, c) lists in (k,j,i) order - 0 mismatches.
# RESULT 2026-12-23: ALL CLEAR (101325/101325, 0/0/0).
# DELETE WHEN: gate compile has passed its 512 lineage decides (then re-runnable
#   value is exhausted); re-run after any regeneration of splits or tail data.
import re, json, sys
S = ".oma/scratch"
STAGE = "C:/fc/formal-conjectures/scratch_stage"
rec_re = re.compile(r"\((\d+),\[([\d,]*)\],(\d+)\)[,]?\s*$")
def parse_records(path, defname):
    txt = open(path, encoding="utf-8").read()
    m = re.search(r"def " + defname + r" : List \(Nat . List Nat . Nat\) := \[\n(.*?)\n\]", txt, re.S)
    if not m: return None
    return [int(rec_re.match(l.strip()).group(1)) for l in m.group(1).split("\n") if l.strip()]
fa2 = S + "/cert_fileA2_t52.lean"
tail = STAGE + "/h1_wire_tail_t56.lean"
W = parse_records(tail, "a2indivT56") + parse_records(fa2, "a2c00b")
for c in range(1, 203):
    W += parse_records(fa2, "a2c" + str(c).zfill(3))
d = json.load(open(S + "/bridge_data_t276.json"))
primes = d["primes"]; NQ = len(primes); ci = 4
assert len(W) == NQ and all(x is not None for x in W), "W table size/parse"
bad = sum(1 for r in range(NQ) if W[r] != primes[r][ci])
per_chunk = (NQ + 31) // 32
glob_q = [None]*NQ; glob_c = [None]*NQ; filled = 0
for k in range(32):
    base_k = k * per_chunk
    if base_k >= NQ: break
    nchunk = min(per_chunk, NQ - base_k)
    for j in range((nchunk + 399) // 400):
        txt = open(STAGE + "/bridge_split_c%d_s%d_t276.lean" % (k, j), encoding="utf-8").read()
        ql = [int(x) for x in re.search(r"def qslices : List \S+ := \[([\d,\s]+)\]", txt).group(1).replace(" ", "").split(",") if x]
        cl = [int(x) for x in re.search(r"def cslices : List \S+ := \[([\d,\s]+)\]", txt).group(1).replace(" ", "").split(",") if x]
        base = base_k + j*400; n = min(400, base_k + nchunk - base)
        assert len(ql) == n == len(cl)
        for i in range(n): glob_q[base+i], glob_c[base+i] = ql[i], cl[i]
        filled += n
mq = sum(1 for r in range(NQ) if glob_q[r] != primes[r][0])
mc = sum(1 for r in range(NQ) if glob_c[r] != primes[r][ci])
print("W-vs-c global mismatches:", bad, "| split q mismatches:", mq, "| split c mismatches:", mc, "| nodes:", filled)
print("VERDICT:", "ALL CLEAR" if not (bad or mq or mc) and filled == NQ else "MISMATCH")
sys.exit(0 if (not bad and not mq and not mc and filled == NQ) else 1)
