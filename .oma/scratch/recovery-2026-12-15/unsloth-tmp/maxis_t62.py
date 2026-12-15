#!/usr/bin/env python3
"""T62: EXACT max independent set of the witness DAG on smallPrimes97 (q -> w iff q | w-1).
Method: connected components (undirected); exact max-IS per component by branch & bound
(components are tiny); total = sum. Feasible omission sets L (|L|=b) <=> A = small97\L
independent <=> b >= 97 - maxIS. Confirms/refutes the closure result (b >= 51).
Purpose: bound the open core of omega=97; delete when E submission filed/resolved."""
import json, sys
sys.setrecursionlimit(10000)
def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
small97 = [p for p in sieve(541) if 7 <= p <= 541]
n = len(small97)
adj = {q: set() for q in small97}
edges = 0
for i,q in enumerate(small97):
    for w in small97:
        if w != q and w % q == 1:
            adj[q].add(w); adj[w].add(q); edges += 1
# components
seen = set(); comps = []
for q in small97:
    if q in seen: continue
    stack=[q]; comp=set()
    while stack:
        x=stack.pop()
        if x in comp: continue
        comp.add(x); stack.extend(adj[x]-comp)
    seen |= comp; comps.append(sorted(comp))
comps.sort(key=len, reverse=True)
print("nodes:",n,"directed-edge hits:",edges,"components:",len(comps),"sizes:",[len(c) for c in comps][:12])

def max_is_exact(vertices, adj):
    # branch & bound: pick max-degree vertex; include (drop neighbors) or exclude
    best = [0, []]
    V = set(vertices)
    def rec(V, acc):
        if not V:
            if len(acc) > best[0]: best[0], best[1] = len(acc), list(acc)
            return
        if len(acc) + len(V) <= best[0]: return
        # choose vertex with max degree within V
        v = max(V, key=lambda x: len(adj[x] & V))
        # include v
        nb = adj[v] & V
        acc.append(v); rec(V - {v} - nb, acc); acc.pop()
        # exclude v
        rec(V - {v}, acc)
    rec(V, [])
    return best[0], sorted(best[1])

total = 0; allsel = []
sizes = []
for c in comps:
    m, sel = max_is_exact(c, adj)
    sizes.append((len(c), m))
    total += m; allsel += sel
print("per-component (size, maxIS):", sizes)
print("EXACT maxIS =", total, "of", n, "nodes")
sel = set(allsel)
ok = all(w % q != 1 for q in sel for w in sel if w != q)
print("verified independent:", ok)
closure_rescued = [23,29,43,53,67,71,79,83,89,103,113,127,131,137,149,157,191,197,199,211,223,229,239,281,283,293,307,311,313,331,337,347,353,359,367,373,379,389,397,409,419,421,439,443,449,457,463,467,491,503,521]
rescued = [q for q in small97 if q not in set(closure_rescued)]
print("closure rescued size:", len(rescued), "| subset of maxIS set:", set(rescued) <= sel)
print("maxIS set:", sorted(sel))
print("=> feasible b range: b >=", 97 - total)
with open("maxis_t62_results.json","w") as f:
    json.dump({"maxIS": total, "n": n, "edges_hits": edges, "components": len(comps),
               "maxIS_set": sorted(sel), "verified": ok,
               "closure_rescued_size": len(rescued),
               "rescued_subset_of_maxIS": set(rescued) <= sel,
               "feasible_b_min": 97 - total}, f, indent=1)
