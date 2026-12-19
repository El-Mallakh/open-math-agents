# t384_gen.py -- production chunk generator for the 87,465-prime Pocklington closure.
# Usage:
#   python t384_gen.py probe <N>            -- first N primes (ascending) -> gen_t384_probe.lean
#   python t384_gen.py all <CHUNK>          -- all chunks -> gen/gen_t384_%03d.lean
#   python t384_gen.py mixed <N> <SEED>     -- N random primes -> gen_t384_mixed.lean
# Chunk = kit preamble + private depP closures (ascending) + public primeP (ascending).
# Self-contained: each chunk compiles independently (parallel-safe).
import json, os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from t384_emit import emit_body, INLINE_BITS

HERE = os.path.dirname(os.path.abspath(__file__))
T = 2 ** INLINE_BITS

def load():
    d = json.load(open(os.path.join(HERE, "t383_pratt_certs.json")))
    primes = sorted(int(k) for k in d if k != "__stats__")
    return d, primes

def kit_head():
    src = open(os.path.join(HERE, "probe_t384_kit.lean")).read()
    kit = src.split("-- ===== tests =====")[0]
    return kit.rstrip() + "\n\n"

def closure(d, ps):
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

def emit_chunk(d, plist):
    out = []
    inrange = set(plist)
    for q in sorted(closure(d, plist)):
        inf = {r for r, _ in d[str(q)]["f"] if r < T}
        out.append(emit_body(q, d[str(q)], "depP", True, inf, lambda r: "depP%d" % r))
    for p in plist:
        inf = {q for q, _ in d[str(p)]["f"] if q < T or (q in inrange and q < p)}
        def mkref(p):
            def ref(q):
                if q in inrange and q < p: return "primeP%d" % q
                return "depP%d" % q
            return ref
        out.append(emit_body(p, d[str(p)], "primeP", False, inf, mkref(p)))
    return "\n".join(out)

def selfcheck(text, plist, d):
    import re
    decls = re.findall(r"(?:private )?theorem (depP|primeP)(\d+)", text)
    assert decls, "no declarations found"
    assert not text.startswith("--") or "\n\n" in text[:400], "header glue bug"
    # every public prime present exactly once
    for p in plist:
        n = len(re.findall(r"theorem primeP%d : Nat.Prime %d :=" % (p, p), text))
        assert n == 1, "primeP%d count %d" % (p, n)
    # no stale underscore refs
    assert "depP_" not in text, "stale depP_ ref"
    return len(decls)

def main():
    mode = sys.argv[1]
    d, primes = load()
    head = kit_head()
    if mode == "probe":
        n = int(sys.argv[2])
        plist = primes[:n]
        text = head + "-- chunk: first %d primes (ascending)\n\n" % n + emit_chunk(d, plist)
        path = os.path.join(HERE, "gen_t384_probe.lean")
        open(path, "w").write(text)
        print("wrote", path, len(text), "bytes;", selfcheck(text, plist, d), "decls")
    elif mode == "mixed":
        n, seed = int(sys.argv[2]), int(sys.argv[3])
        rnd = random.Random(seed)
        plist = sorted(rnd.sample(primes, n))
        text = head + "-- chunk: %d random primes (seed %d)\n\n" % (n, seed) + emit_chunk(d, plist)
        path = os.path.join(HERE, "gen_t384_mixed.lean")
        open(path, "w").write(text)
        print("wrote", path, len(text), "bytes;", selfcheck(text, plist, d), "decls")
    elif mode == "all":
        chunk = int(sys.argv[2])
        gdir = os.path.join(HERE, "gen")
        os.makedirs(gdir, exist_ok=True)
        total = 0
        for i in range(0, len(primes), chunk):
            plist = primes[i:i + chunk]
            text = head + "-- chunk %03d: primes [%d..%d) ascending\n\n" % (i // chunk, plist[0], plist[-1]) + emit_chunk(d, plist)
            path = os.path.join(gdir, "gen_t384_%03d.lean" % (i // chunk))
            open(path, "w").write(text)
            nd = selfcheck(text, plist, d)
            total += 1
            if i % (chunk * 10) == 0:
                print("chunk %03d: %d primes, %d decls, %.1f MB" % (i // chunk, len(plist), nd, len(text) / 1e6), flush=True)
        print("DONE: %d chunks, %d primes" % (total, len(primes)))
    else:
        raise SystemExit("unknown mode " + mode)

if __name__ == "__main__":
    main()
