# t360: EXACT combinatorial census - which orbit-type pairs of 4-families
# can be DISJOINT (no shared triple) on a 5-point set?
# If the 3 residual pairs (orbit4xorbit4, orbit4xspreadB, spreadBxspreadB)
# admit NO disjoint pair at all, the coexistence kills are pure Finset
# combinatorics - no geometry, kernelizable by decide.
import itertools, json
from collections import Counter

UNIV = list(itertools.combinations(range(5), 3))
FAMS = list(itertools.combinations(UNIV, 4))
assert len(FAMS) == 210
PERMS = list(itertools.permutations(range(5)))

def apply_perm(fam, p):
    return tuple(sorted(tuple(sorted(p[x] for x in t)) for t in fam))

def orbit_key(fam):
    return min(apply_perm(fam, p) for p in PERMS)

def invariants(fam):
    pairc = Counter(); ptdeg = Counter()
    for t in fam:
        for x in t: ptdeg[x] += 1
        for pr in itertools.combinations(sorted(t), 2): pairc[pr] += 1
    return dict(maxpair=max(pairc.values()), span=len(set(x for t in fam for x in t)),
                pairstar=any(m >= 3 for m in pairc.values()),
                pstar4=any(d == 4 for d in ptdeg.values()),
                starpt=[x for x,d in ptdeg.items() if d == 4])

def classify(fam):
    inv = invariants(fam)
    if inv["pairstar"]: return "pairstar"
    if inv["span"] == 4: return "complete"
    if inv["pstar4"]: return "orbit4"
    return "spread"   # split into A/B below by structure

# spread split (t359): spread-A {012,013,023,124} = triangle-star pattern:
# triple of points all pairwise... structural test: A contains 3 triples on a
# 3-subset? {012,013,023} span {0,1,2,3} no. t359 rep A={012,013,023,124}:
# pairs {0,1}x2,{0,2}x2,{0,3}x2,{1,2}x1,{2,4}x1,{1,4}x1,{3,4}x1.
# B={012,013,024,134}: {0,1}x2 others x1. Distinguish: A has 3 pairs x2.
def spread_sub(fam):
    pairc = Counter()
    for t in fam:
        for pr in itertools.combinations(sorted(t), 2): pairc[pr] += 1
    m2 = sum(1 for v in pairc.values() if v == 2)
    return "spreadA" if m2 >= 3 else "spreadB"

# group by orbit, classify reps
orbits = {}
for fam in FAMS:
    orbits.setdefault(orbit_key(fam), []).append(fam)
reps = {}
for k, v in orbits.items():
    t = classify(k)
    if t == "spread": t = spread_sub(k)
    reps[k] = (t, len(v))
print("orbit sizes + types:", [(t, n) for t, n in sorted(reps.values(), key=lambda x:-x[1])])

def type_of(fam):
    t = classify(fam)
    if t == "spread": t = spread_sub(fam)
    return t

TYPES = ["pairstar", "complete", "orbit4", "spreadA", "spreadB"]
famset = [set(f) for f in FAMS]
types = [type_of(f) for f in FAMS]

# disjointness existence matrix
res = {}
for i, t1 in enumerate(TYPES):
    for t2 in TYPES[i:]:
        I1 = [j for j in range(210) if types[j] == t1]
        I2 = [j for j in range(210) if types[j] == t2]
        found = None
        cnt = 0
        for j in I1:
            sj = famset[j]
            for k in I2:
                if t1 == t2 and k <= j: continue
                if not (sj & famset[k]):
                    cnt += 1
                    if found is None: found = (FAMS[j], FAMS[k])
        res[f"{t1}x{t2}"] = {"disjoint_pairs": cnt, "witness": found}
        print(f"{t1:9s} x {t2:9s}: disjoint pairs = {cnt:5d}" +
              (f"  witness {found[0]} | {found[1]}" if found else "  [COMBINATORIAL KILL]"))

# orbit4 x orbit4 structural check: all 15x15
I4 = [j for j in range(210) if types[j] == "orbit4"]
print("orbit4 count:", len(I4))
# also: star-center analysis for orbit4 pairs sharing centers?
json.dump({k: {"disjoint_pairs": v["disjoint_pairs"],
               "witness": [list(map(list, v["witness"][0])), list(map(list, v["witness"][1]))] if v["witness"] else None}
           for k, v in res.items()}, open("t360_disjoint_result.json", "w"), indent=1)
print("saved t360_disjoint_result.json")
