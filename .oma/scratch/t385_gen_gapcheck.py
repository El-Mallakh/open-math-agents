# t385: generate per-node gapCheck decide chunks (gen_t385_XXX.lean) + index sidecar.
# Usage: python t385_gen_gapcheck.py [smoke]   -- smoke = first 25 nodes only (timing test)
import json, sys, math
census = json.load(open("t381b_census.json"))
table = json.load(open("t381c_fac_table.json"))
TARGETS = {"13_7_3380195": (3380195, 1824768), "13_6_125067215": (125067215, 65691648)}
kmap = {}
for skel in TARGETS:
    for (i, lo, hi, w, P, Q, k) in census[skel]["gap_nodes"]:
        kmap[(skel, i, lo, hi, P, Q)] = k

def pe_lit(pe):
    return "[(%d, %d), %s]" % (pe[0][0], pe[0][1],
        ", ".join("(%d, %d)" % tuple(t) for t in pe[1:]))

keys = sorted(table.keys())
smoke = "smoke" in sys.argv
if smoke: keys = keys[:25]
CHUNK = 25 if smoke else 400
HDR = """import GapCheckBase

-- t385 gapCheck decide chunk: per-node kernel certificate
--   t385_gapCheckBool C D P Q lo hi k N0 pe = true
-- semantics validated by t385_gapcheck_precheck.py (14243/14243: prod==N0, k>0,
-- 0 AP survivors => Nat.Prime branch never forced) + probe_t385_gapcheck.lean (RC=0,
-- worst 8192-divisor node OK). maxRecDepth/Heartbeats raised file-wide: the 8192-elem
-- decide needs them (r2 lesson; 400000 was NOT enough for >10k .sum literals, 2e6 clears
-- bandEnumPow List.all at 8192).
set_option maxRecDepth 2000000
set_option maxHeartbeats 4000000

"""

# t22: defs MOVED to GapCheckBase.lean (single-def home; co-importable chunks).
# The base body is VERBATIM the old inline block (kept here in comments for provenance).
# def bandEnumPowAux / bandEnumPow / t385_cascadeBool / t385_gapCheckBool now live
# in GapCheckBase (staged olean). Chunks keep file-level set_options (decide depth).

index = {}
nchunks = math.ceil(len(keys) / CHUNK)
for ci in range(nchunks):
    part = keys[ci*CHUNK:(ci+1)*CHUNK]
    lines = [HDR]
    for gi, key in enumerate(part):
        idx = ci*CHUNK + gi
        skel, i, lo, hi, P, Q = key.split("|")
        i, lo, hi, P, Q = int(i), int(lo), int(hi), int(P), int(Q)
        C, D = TARGETS[skel]
        k = kmap[(skel, i, lo, hi, P, Q)]
        DQ = D * Q
        N0 = 4 * DQ * DQ - k * (2 * D * Q + 1)
        pe = table[key]
        prods = 1
        for p, e in pe: prods *= p ** e
        assert prods == N0 and N0 > 0 and k > 0, key
        index[str(idx)] = {"key": key, "C": C, "D": D, "P": P, "Q": Q,
                           "lo": lo, "hi": hi, "k": k, "N0": str(N0), "pe": pe}
        lines.append("-- node %d: %s\ntheorem t385_gc_%d :\n    t385_gapCheckBool %d %d %d %d %d %d %d %d %s = true := by\n  decide\n"
                     % (idx, key, idx, C, D, P, Q, lo, hi, k, N0, pe_lit(pe)))
    tag = "smoke" if smoke else "%03d" % ci
    fn = "gen/gen_t385_%s.lean" % tag  # t22: was CWD-relative -- the watcher globs gen/
    open(fn, "w").write("\n".join(lines))
    print("wrote", fn, len(part), "nodes")
json.dump(index, open("t385_gc_index.json", "w"))
print("index entries:", len(index), "chunks:", nchunks)
