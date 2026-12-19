# t386: namespace-wrapped primeP chunks for the fac primes (co-importable assembly).
# Why: the 88 t384 chunks each inline `prime_of_pocklington` at top level -> they cannot
# be co-imported (probe: "environment already contains 'prime_of_pocklington' from ...").
# Fix: re-emit primeP certs for ONLY the fac primes (union of `pe` over t385_gc_index),
# partitioned into CHUNK-sized chunks, each wrapped in `namespace FacP<j>` so kit lemma +
# depP/primeP decls are namespace-local => all chunks co-import cleanly.
# Cert logic VERBATIM t384_gen.emit_chunk (closure + emit_body from t384_emit).
import json, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from t384_emit import emit_body, INLINE_BITS

HERE = os.path.dirname(os.path.abspath(__file__))
T = 2 ** INLINE_BITS
CHUNK = 1000

d = json.load(open(os.path.join(HERE, "t383_pratt_certs.json")))
allprimes = set(int(k) for k in d if k != "__stats__")

idx = json.load(open(os.path.join(HERE, "t385_gc_index.json")))
facset = set()
for i in idx:
    for (q, _e) in idx[i]["pe"]:
        facset.add(q)
missing = facset - allprimes
assert not missing, "fac primes missing from pratt certs: %s" % sorted(missing)[:5]
plist = sorted(facset)
print("fac primes: %d (all in the %d-prime certified closure)" % (len(plist), len(allprimes)))

# kit body WITHOUT the import line (import goes to the top of each chunk file)
kit = open(os.path.join(HERE, "probe_t384_kit.lean")).read().split("-- ===== tests =====")[0]
kit_lines = [l for l in kit.splitlines() if not l.startswith("import ")]
kit_body = "\n".join(kit_lines).strip() + "\n"

def closure(ps):
    need = set(); frontier = set()
    for p in ps:
        for q, _ in d[str(p)]["f"]:
            if q >= T: frontier.add(q)
    while frontier:
        q = frontier.pop()
        if q in need: continue
        need.add(q)
        for r, _ in d[str(q)]["f"]:
            if r >= T: frontier.add(r)
    return need

def emit_chunk(chunk):
    out = []
    inrange = set(chunk)
    for q in sorted(closure(chunk)):
        inf = {r for r, _ in d[str(q)]["f"] if r < T}
        out.append(emit_body(q, d[str(q)], "depP", True, inf, lambda r: "depP%d" % r))
    for p in chunk:
        inf = {q for q, _ in d[str(p)]["f"] if q < T or (q in inrange and q < p)}
        def mkref(p):
            def ref(q):
                if q in inrange and q < p: return "primeP%d" % q
                return "depP%d" % q
            return ref
        out.append(emit_body(p, d[str(p)], "primeP", False, inf, mkref(p)))
    return "\n".join(out)

def selfcheck(text, chunk, jn):
    assert text.startswith("import Mathlib"), "import must be first"
    assert "\nnamespace FacP%d\n" % jn in text, "missing namespace open"
    assert text.rstrip().endswith("end FacP%d" % jn), "missing namespace close"
    for p in chunk:
        n = len(re.findall(r"theorem primeP%d : Nat.Prime %d :=" % (p, p), text))
        assert n == 1, "primeP%d count %d" % (p, n)
    assert "depP_" not in text, "stale depP_ ref"
    decls = re.findall(r"(?:private )?theorem (depP|primeP)(\d+)", text)
    assert decls, "no declarations"
    return len(decls)

gdir = os.path.join(HERE, "gen")
os.makedirs(gdir, exist_ok=True)
nchunks = (len(plist) + CHUNK - 1) // CHUNK
total = 0
for j in range(nchunks):
    chunk = plist[j * CHUNK:(j + 1) * CHUNK]
    hdr = ("-- t386 facP chunk %02d: %d fac primes [%d..%d] ascending, namespace-wrapped.\n"
           "-- Certs identical to t384 (pratt json + Pocklington kit); namespace makes all\n"
           "-- chunks co-importable into the bandCRecDiv assembly.\n\n" % (j, len(chunk), chunk[0], chunk[-1]))
    text = ("import Mathlib\n\n" + hdr + "namespace FacP%d\n\n" % j
            + kit_body + "\n" + emit_chunk(chunk) + "\n\nend FacP%d\n" % j)
    path = os.path.join(gdir, "gen_t386_facp_%02d.lean" % j)
    open(path, "w").write(text)
    nd = selfcheck(text, chunk, j)
    total += nd
    print("chunk %02d: %d primes, %d decls, %.1f MB" % (j, len(chunk), nd, len(text) / 1e6), flush=True)
print("DONE: %d chunks, %d fac primes, %d decls total" % (nchunks, len(plist), total))
