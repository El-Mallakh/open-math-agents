#!/usr/bin/env python3
"""T91 k6 SHARDED CENSUS -- resume-safe, per-i1 JSONL append (kill-proof after the 21:47-22:16Z
external kill of the monolithic k6census_t91.py run, which had banked N_D6(i1 0..160) = 769,138,729
exactly; shard A [0,161) must reproduce that aggregate as a cross-check).

Usage: python k6shard_t91.py <TAG A|B|C> <i1_start inclusive> <i1_end exclusive>
Per-i1 results appended (flush+fsync-ish) to k6shard<TAG>_t91.jsonl: {"i1","r1","feasible","count"}.
Resume: i1's already in the JSONL are skipped. GUARD 14400s -> clean partial exit (resumable).
Summary: k6shard<TAG>_t91_summary.json at completion (or partial marker).
Gates replicate k6census_t91.py Phase A exactly (hexa_ok; i1 top5 / i2 top4 / i3 (s3,s2,top_last) /
i4 (s2,top_last) / i5 top_last constant / i6 binary search monotone).
KEPT as equation-core child evidence; delete when the child resolves.
"""
import json, sys, time
from fractions import Fraction

TAG = sys.argv[1]; I1S = int(sys.argv[2]); I1E = int(sys.argv[3])
T0 = time.time()
GUARD = 14400.0
JSONL = "k6shard%s_t91.jsonl" % TAG
SUMMARY = "k6shard%s_t91_summary.json" % TAG
def log(msg): print("[%6.1fs] shard%s i1[%d,%d): %s" % (time.time()-T0, TAG, I1S, I1E, msg), flush=True)

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

res63 = json.load(open("cnf_bound2_t63_results.json"))
B = Fraction(res63["provenB"])
small97 = [p for p in sieve(541) if 7 <= p <= 541]
assert len(small97) == 97
m97 = Fraction(1)
for p in small97: m97 *= Fraction(p-1,p)
PRIMES = sieve(200000)
largeU = [p for p in PRIMES if p > 541]
Fmin = largeU[:845]
assert Fmin[-1] == 7459
def PminU(k):
    r = Fraction(1)
    for p in largeU[:k]: r *= Fraction(p-1,p)
    return r
def M_of(k):
    r = 1
    for p in largeU[:k]: r *= p
    return r
num845 = Fraction(1,3) + Fraction(1, 3*M_of(845))
P0 = PminU(845); C = num845/(m97*B); R = C/P0
pool_hi = [p for p in largeU if 7459 < p <= 14593]
assert len(pool_hi) == 765
swapp = [r for r in Fmin if r >= 5021]
assert len(swapp) == 273
bottom6 = pool_hi[:6]
n_sw = len(swapp)

Pconst6 = 1
for q in bottom6: Pconst6 *= (q-1)
Pconst6 *= R.denominator
Qconst6 = 1
for q in bottom6: Qconst6 *= q
Qconst6 *= R.numerator
def hexa_ok(r1,r2,r3,r4,r5,r6):
    return (r1*r2*r3*r4*r5*r6) * Pconst6 <= ((r1-1)*(r2-1)*(r3-1)*(r4-1)*(r5-1)*(r6-1)) * Qconst6

# resume: load completed i1's
done = {}
try:
    with open(JSONL) as f:
        for line in f:
            line = line.strip()
            if not line: continue
            try:
                o = json.loads(line)
                done[o["i1"]] = o["count"]
            except Exception:
                pass
except FileNotFoundError:
    pass
log("resume: %d i1's already done" % len(done))

s2, s3 = swapp[-2], swapp[-3]
top_last = swapp[-1]
total = 0
feas_r1 = []
guard = False
jf = open(JSONL, "a")
for i1 in range(I1S, I1E):
    if i1 in done:
        total += done[i1]
        if done[i1] > 0: feas_r1.append(swapp[i1])
        continue
    r1 = swapp[i1]
    rest = [x for j,x in enumerate(swapp) if j != i1]
    top5 = rest[-5:]
    if not hexa_ok(r1, *top5):
        jf.write(json.dumps({"i1": i1, "r1": r1, "feasible": False, "count": 0}) + "\n"); jf.flush()
        continue
    feas_r1.append(r1)
    tot = 0
    for i2 in range(i1+1, n_sw):
        r2 = swapp[i2]
        rest2 = [x for j,x in enumerate(swapp) if j not in (i1,i2)]
        top4 = rest2[-4:]
        if not hexa_ok(r1, r2, *top4): continue
        for i3 in range(i2+1, n_sw-1):
            r3 = swapp[i3]
            if not hexa_ok(r1, r2, r3, s3, s2, top_last): continue
            for i4 in range(i3+1, n_sw-1):
                r4 = swapp[i4]
                if not hexa_ok(r1, r2, r3, r4, s2, top_last): continue
                for i5 in range(i4+1, n_sw-1):
                    r5 = swapp[i5]
                    if not hexa_ok(r1, r2, r3, r4, r5, top_last): continue
                    lo, hi = i5+1, n_sw-1; found = None
                    while lo <= hi:
                        mid = (lo+hi)//2
                        if hexa_ok(r1, r2, r3, r4, r5, swapp[mid]): found = mid; hi = mid-1
                        else: lo = mid+1
                    if found is None: continue
                    tot += n_sw - found
    jf.write(json.dumps({"i1": i1, "r1": r1, "feasible": True, "count": tot}) + "\n"); jf.flush()
    total += tot
    if (i1 - I1S) % 10 == 0:
        log("progress i1=%d (r1=%d) shard_total=%d elapsed=%.0fs" % (i1, r1, total, time.time()-T0))
    if time.time()-T0 > GUARD:
        guard = True
        log("GUARD hit at i1=%d (total so far %d); partial summary written (resumable)" % (i1, total))
        break
jf.close()
out = {"tag": TAG, "range": [I1S, I1E], "shard_total": total, "complete": not guard,
       "feasible_r1_in_range": feas_r1, "n_done": len(done) + (0 if guard else (I1E-I1S-len([d for d in done if I1S<=d<I1E]))),
       "t": round(time.time()-T0,1)}
with open(SUMMARY, "w") as f: json.dump(out, f, indent=1)
log("DONE -> %s (total=%d, complete=%s)" % (SUMMARY, total, not guard))
