# t360 CORRECTED census. Orbit signatures (verified homogeneous):
#   pairstar60: maxpair 3, m2 2 | pairstar10: maxpair 3, m2 0
#   orbit4 (15): maxpair 2, m2 4, star4 | spreadA (60): maxpair 2, m2 4, no star
#   spreadB (60): maxpair 2, m2 3 | complete (5): maxpair 2, m2 6, span 4
import itertools, json
from collections import Counter
UNIV = list(itertools.combinations(range(5), 3))
FAMS = list(itertools.combinations(UNIV, 4))
def pairs_of(t): return list(itertools.combinations(sorted(t), 2))
def stats(fam):
    pairc = Counter()
    for t in fam:
        for pr in pairs_of(t): pairc[pr] += 1
    deg = Counter(x for t in fam for x in t)
    return (max(pairc.values()), sum(1 for v in pairc.values() if v == 2),
            len(set(x for t in fam for x in t)), any(d == 4 for d in deg.values()))
def type_of(fam):
    mp, m2, span, star = stats(fam)
    if mp >= 3: return "pairstar"
    if span == 4: return "complete"
    if star: return "orbit4"
    return "spreadA" if m2 == 4 else "spreadB"
types = [type_of(f) for f in FAMS]
cnt = Counter(types); print("family counts:", dict(cnt)); assert sum(cnt.values()) == 210
famset = [set(f) for f in FAMS]
TYPES = ["pairstar", "complete", "orbit4", "spreadA", "spreadB"]
res = {}
for i, t1 in enumerate(TYPES):
    for t2 in TYPES[i:]:
        I1 = [j for j in range(210) if types[j] == t1]
        I2 = [j for j in range(210) if types[j] == t2]
        found = None; c = 0
        for j in I1:
            for k in I2:
                if t1 == t2 and k <= j: continue
                if not (famset[j] & famset[k]):
                    c += 1
                    if found is None: found = (FAMS[j], FAMS[k])
        res[f"{t1}x{t2}"] = c
        print(f"{t1:9s} x {t2:9s}: {c:5d}" + ("  [COMBINATORIAL KILL]" if c == 0 else
              (f"  witness {found[0]} | {found[1]}" if found else "")))
# good list = orbit4 + spreadB (residual A2 types)
good = [f for f, t in zip(FAMS, types) if t in ("orbit4", "spreadB")]
gl = [set(f) for f in good]
bad = [(good[i], good[j]) for i in range(len(good)) for j in range(i+1, len(good)) if not (gl[i] & gl[j])]
print("good =", len(good), "(15 orbit4 + 60 spreadB); good x good disjoint:", len(bad))
for b in bad[:5]: print("  DISJOINT:", b)
json.dump({"matrix": res, "good_count": len(good)}, open("t360_census2_result.json", "w"), indent=1)
json.dump([list(map(list, f)) for f in good], open("t360_good_list.json", "w"))
print("saved t360_census2_result.json + t360_good_list.json")
