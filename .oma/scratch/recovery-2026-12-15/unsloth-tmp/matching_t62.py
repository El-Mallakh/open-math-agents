#!/usr/bin/env python3
"""T62: maximum matching in the witness graph on smallPrimes97 (edge q-w iff q | w-1).
Matching of size M => every independent set A misses >= M vertices => |A| <= 97 - M
=> b = 97 - |A| >= M. Kernel-bankable as an explicit disjoint-edge-pairs Bool certificate.
Purpose: bound open core of omega=97 (Lean-side unconditional reduction); delete when
E submission filed/resolved. NOTE: max matching (22) < min VC (27 = 97 - maxIS 70):
non-bipartite gaps, so the matching bound is b >= 22 while the exact bound is b >= 27."""
import json, random, sys
sys.setrecursionlimit(10000)
def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
small97 = [p for p in sieve(541) if 7 <= p <= 541]

def build_adj(seed=None):
    rng = random.Random(seed)
    adj = {q: [w for w in small97 if w != q and w % q == 1] for q in small97}
    # symmetrize: B&B neighbor removal must be undirected (edge q-w iff q | w-1)
    und = {q: set() for q in small97}
    for q in small97:
        for w in adj[q]:
            und[q].add(w); und[w].add(q)
    adj = {q: sorted(und[q]) for q in small97}
    if seed is not None:
        for q in adj: rng.shuffle(adj[q])
    return adj

def components(adj):
    seen = set(); comps = []
    for q in small97:
        if q in seen: continue
        stack = [q]; comp = set()
        while stack:
            x = stack.pop()
            if x in comp: continue
            comp.add(x)
            stack.extend(y for y in small97 if y != x and (y % x == 1 or x % y == 1) and y not in comp)
        seen |= comp; comps.append(sorted(comp))
    return comps

def max_is_exact(vertices, adj, rng=None):
    best = [0, []]
    V = set(vertices)
    def rec(V, acc):
        if not V:
            if len(acc) > best[0]: best[0], best[1] = len(acc), sorted(acc)
            return
        if len(acc) + len(V) <= best[0]: return
        if rng:
            v = rng.choice(list(V))
        else:
            v = max(V, key=lambda x: len(set(adj[x]) & V))
        nb = set(adj[v]) & V
        acc.append(v); rec(V - {v} - nb, acc); acc.pop()
        rec(V - {v}, acc)
    rec(V, [])
    return best[0]

def max_matching(adj):
    match = {}
    def aug(v, seen):
        for w in adj[v]:
            if w in seen: continue
            seen.add(w)
            if w not in match or aug(match[w], seen):
                match[v] = w; match[w] = v; return True
        return False
    for q in small97:
        if q not in match: aug(q, set())
    return match

adj = build_adj()
comps = components(adj)
tot  = sum(max_is_exact(c, adj) for c in comps)
print("maxIS (deterministic):", tot)
rng = random.Random(62)
adj2 = build_adj(62)
tot2 = sum(max_is_exact(c, adj2, rng) for c in components(adj2))
print("maxIS (shuffled B&B):", tot2)

match = max_matching(adj)
M = len(match) // 2
pairs = sorted((min(a, match[a]), max(a, match[a])) for a in match if a < match[a])
vs = [x for p in pairs for x in p]
assert len(set(vs)) == len(vs) == 2 * M, "not disjoint"
for q, w in pairs: assert w % q == 1 or q % w == 1, f"not an edge: {q},{w}"
print("maximum matching M =", M, "(verified: disjoint witness edges)")
print("=> |A| <= 97 -", M, "=", 97 - M, "=> b >=", M)
print("pairs =", pairs)
with open("matching_t62_results.json", "w") as f:
    json.dump({"matching_size": M, "pairs": pairs,
               "bound": f"|A| <= {97-M}; b >= {M}",
               "maxIS_recheck_deterministic": tot, "maxIS_recheck_shuffled": tot2}, f, indent=1)
