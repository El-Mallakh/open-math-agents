# verify: per-orbit homogeneity of (m2 = #pairs-with-mult-2) and the label split
import itertools, json
from collections import Counter
UNIV = list(itertools.combinations(range(5), 3))
FAMS = list(itertools.combinations(UNIV, 4))
PERMS = list(itertools.permutations(range(5)))
def apply_perm(fam, p): return tuple(sorted(tuple(sorted(p[x] for x in t)) for t in fam))
def orbit_key(fam): return min(apply_perm(fam, p) for p in PERMS)
def m2(fam):
    pairc = Counter()
    for t in fam:
        for pr in itertools.combinations(sorted(t), 2): pairc[pr] += 1
    return sum(1 for v in pairc.values() if v == 2)
def maxpair(fam):
    pairc = Counter()
    for t in fam:
        for pr in itertools.combinations(sorted(t), 2): pairc[pr] += 1
    return max(pairc.values())
orbits = {}
for fam in FAMS: orbits.setdefault(orbit_key(fam), []).append(fam)
print("orbit | size | m2 histogram | maxpair histogram")
hist_all = Counter()
for k, v in sorted(orbits.items(), key=lambda kv: -len(kv[1])):
    h2 = Counter(m2(f) for f in v); hp = Counter(maxpair(f) for f in v)
    hist_all.update(h2)
    print(len(v), "|", dict(h2), "|", dict(hp), "| rep", k)
print("global m2 histogram:", dict(hist_all))
# t359 anchors
A = ((0,1,2),(0,1,3),(0,2,3),(1,2,4))   # spread-A rep (no_spread_A_fiber)
B = ((0,1,2),(0,1,3),(0,2,4),(1,3,4))   # spread-B rep
print("A m2 =", m2(A), "orbit size", len(orbits[orbit_key(A)]))
print("B m2 =", m2(B), "orbit size", len(orbits[orbit_key(B)]))
# is the B-orbit = the t359 spread-B? confirm B's orbit rep under min-canon
print("B orbit rep:", orbit_key(B))
# good = orbit4 (star+cycle) u spreadB(m2=1): counts
def is_good(fam):
    if maxpair(fam) >= 3: return False        # pairstar
    span = len(set(x for t in fam for x in t))
    if span == 4: return False                # complete
    deg = Counter(x for t in fam for x in t)
    if any(d == 4 for d in deg.values()): return True   # orbit4 star
    return m2(fam) == 1                        # spreadB (m2=1); spreadA m2=3 excluded
good = [f for f in FAMS if is_good(f)]
print("good families:", len(good), "(expect orbit4 15 + spreadB", len(orbits[orbit_key(B)]), ")")
# re-run disjointness on good x good ONLY, and good vs spreadA/pairstar/complete sanity
gl = [set(f) for f in good]
bad = 0
for i in range(len(good)):
    for j in range(i+1, len(good)):
        if not (gl[i] & gl[j]): bad += 1; print("DISJOINT!", good[i], good[j])
print("good x good disjoint pairs:", bad)
json.dump([list(map(list, f)) for f in good], open("t360_good_list.json", "w"))
print("saved t360_good_list.json")
