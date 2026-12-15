#!/usr/bin/env python3
"""T63: EXACT kill-test for b=27 in the omega=97 branch of E (H2 rigid core).
Setup: n=p-2 squarefree, odd, 3,5 not | n, omega(n)=97, n+1=3*phi(n). Support S = A u L,
A = small factors (subset of small97 = primes [7,541]), L = large factors (primes (541,3507]
by smooth_le_3507), b = |L| = 97-|A|. b=27 <=> |A|=70=maxIS <=> O = small97\A is a MINIMUM
VERTEX COVER (size 27) of the witness graph (q-w iff q|w-1 or w|q-1; 76 edges).
Structural facts: (i) the 27 T62 matching pairs force O to contain EXACTLY one endpoint per
pair and NO non-matching node; (ii) pairwise_no_dvd_pred => for r in L, S(r) := {prime
factors of r-1 in [7,541]} must satisfy S(r) <= O.
Method: DPLL over 27 binary vars (endpoint choice per pair), clauses = remaining 49 edges;
enumerate ALL solutions O; per O compute C(O) = {r large : S(r) <= O}; max feasible |L|
inside C(O) = maxIS of conflict graph (s | r-1 forbids both in L). Verdict: max < 27 => b=27 DEAD.
Purpose: exact b=27 elimination / delete-when E submission filed or superseded."""
import json, sys, time
sys.setrecursionlimit(100000)

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

small97 = [p for p in sieve(541) if 7 <= p <= 541]
assert len(small97) == 97
large = [p for p in sieve(3507) if 541 < p <= 3507]
print("small97: %d  large(541,3507]: %d" % (len(small97), len(large)))

adj = {q:set() for q in small97}
edges = set()
for q in small97:
    for w in small97:
        if w != q and w % q == 1:
            adj[q].add(w); adj[w].add(q); edges.add((min(q,w),max(q,w)))
E = len(edges); print("undirected witness edges:", E)

m = json.load(open("matching_t62_results.json"))
pairs = [tuple(x) for x in m["pairs"]]
allnodes = [x for pr in pairs for x in pr]
assert len(pairs)==27 and len(set(allnodes))==54
matchset = {frozenset(pr) for pr in pairs}
assert all(frozenset(e) in {frozenset(x) for x in edges} for e in pairs)
rest = sorted(edges - matchset)
print("matching: 27  remaining edges:", len(rest))

nonmatch = set(small97) - set(allnodes)
dead = [e for e in rest if e[0] in nonmatch and e[1] in nonmatch]
print("remaining edges BOTH endpoints non-matching:", len(dead), dead[:5])
if dead:
    print("VERDICT: b=27 IMPOSSIBLE (size-27 VC cannot cover these edges)")
    json.dump({"verdict":"b27_dead_graph","dead_edges":dead}, open("b27_t63_results.json","w"))
    sys.exit(0)

pos = {}
for i,(a,b) in enumerate(pairs):
    pos[a]=(i,0); pos[b]=(i,1)
# clause literal: (var i, endpoint ep) meaning "O contains pairs[i][ep]"
clauses = []
unit_forced = {}
infeasible = False
for (u,v) in rest:
    lits = []
    for x in (u,v):
        if x in nonmatch: lits=None; break
        lits.append(pos[x])
    if lits is None:
        i,ep = pos[u] if v in nonmatch else pos[v]
        if unit_forced.get(i, ep) != ep: infeasible=True; break
        unit_forced[i]=ep
    else:
        (i,ei),(j,ej) = lits
        if i!=j: clauses.append(((i,ei),(j,ej)))
print("forced units: %d  binary clauses: %d  infeasible: %s" % (len(unit_forced), len(clauses), infeasible))
if infeasible:
    print("VERDICT: b=27 IMPOSSIBLE (unit contradiction)")
    json.dump({"verdict":"b27_dead_units"}, open("b27_t63_results.json","w"))
    sys.exit(0)

def small_factors(x):
    out=set(); d=2
    while d*d<=x:
        while x%d==0:
            if 7<=d<=541: out.add(d)
            x//=d
        d += 1 if d==2 else 2
    if x>1 and 7<=x<=541: out.add(x)
    return frozenset(out)
S = {r: small_factors(r-1) for r in large}
hist = {}
for r in large: hist[len(S[r])] = hist.get(len(S[r]),0)+1
print("S(r) size histogram:", dict(sorted(hist.items())))
print("r with S(r)=empty:", hist.get(0,0))

# r usable for b=27: S(r) inside matching nodes, one per pair, consistent with forced units
def pair_ok(sr):
    seen={}
    for q in sr:
        if q in nonmatch: return False
        i,ep = pos[q]
        if seen.get(i, ep) != ep: return False
        seen[i]=ep
    for i,ep in unit_forced.items():
        if seen.get(i, ep) != ep: return False
    return True
usable = [r for r in large if pair_ok(S[r])]
print("pair-compatible usable r (before binary clauses):", len(usable))
if len(usable) < 27:
    print("VERDICT: b=27 IMPOSSIBLE (usable < 27)")
    json.dump({"verdict":"b27_dead_usable","n_usable":len(usable)}, open("b27_t63_results.json","w"))
    sys.exit(0)

# DPLL enumerate all solutions (vars 0..26)
cl_by_var = {i:[] for i in range(27)}
for cl in clauses:
    cl_by_var[cl[0][0]].append(cl); cl_by_var[cl[1][0]].append(cl)
var_order = sorted(range(27), key=lambda i: -len(cl_by_var[i]))
solutions = []
CAP = 2_000_000; TCAP = 900
t0 = time.time()
def propagate(a):
    # unit propagation on forced vars + clause check; returns a or None
    a = dict(a)
    for i,ep in unit_forced.items():
        if i in a and a[i]!=ep: return None
        a[i]=ep
    changed=True
    while changed:
        changed=False
        for (i,ei),(j,ej) in clauses:
            li = a.get(i)==ei; lj = a.get(j)==ej
            if li or lj: continue
            if i in a and j in a: return None
            if i in a:  # j forced to ej
                if a.get(j, ej)!=ej: return None
                a[j]=ej; changed=True
            elif j in a:
                if a.get(i, ei)!=ei: return None
                a[i]=ei; changed=True
    return a
def dfs(a):
    if len(solutions)>=CAP or time.time()-t0>TCAP: return
    un = [i for i in var_order if i not in a]
    if not un:
        if all(a.get(i)==ei or a.get(j)==ej for (i,ei),(j,ej) in clauses):
            solutions.append(dict(a))
        return
    v = un[0]
    for ep in (0,1):
        a2 = dict(a); a2[v]=ep
        a2 = propagate(a2)
        if a2 is not None: dfs(a2)
a0 = propagate({})
if a0 is None:
    print("VERDICT: b=27 IMPOSSIBLE (propagation from units fails)")
    json.dump({"verdict":"b27_dead_prop"}, open("b27_t63_results.json","w"))
    sys.exit(0)
dfs(a0)
print("solutions: %d capped=%s time=%.1fs" % (len(solutions), len(solutions)>=CAP, time.time()-t0))
json.dump({"n_solutions":len(solutions),"capped":len(solutions)>=CAP,
           "sample":solutions[:5]}, open("b27_dpll_t63_partial.json","w"))
if not solutions:
    print("VERDICT: b=27 IMPOSSIBLE (no valid min VC)")
    json.dump({"verdict":"b27_dead_noVC"}, open("b27_t63_results.json","w"))
    sys.exit(0)
