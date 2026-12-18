# t349_992b.py - refine the characterization of the 992 conv counterexamples.
# Stage-1 facts (t349_992.py, EXACT repro of the t348c 40k prefix):
#   * decomposes <=> G-bipartite verified: 0 mismatches / 1000 stratified sample
#     (exhaustive exact-cover backtracking), and no odd-link-cycle design was
#     G-bipartite in all 40k.
#   * ALL 992 conv counterexamples have EXACTLY 4 doubled blocks and 5 G-components.
# Stage-1 odd-cycle witness was a same-edge wraparound artifact (length-2 "cycles").
# This script: (a) genuine odd SIMPLE cycles (BFS parity avoiding the conflict
# edge), (b) is "4 doubled blocks" necessary AND what distinguishes the 992 from
# other 4-doubled designs (if any), (c) anchor structure of the odd cycles:
# points common to all cycle items, doubled-block participation, pairwise
# intersection pattern along the cycle.
import itertools, json, time
from collections import Counter, deque

V = 9
PAIRS = [(a, b) for a in range(V) for b in range(a+1, V)]
ALL_BLOCKS = [bl for bl in itertools.combinations(range(V), 3)]

def conflict_graph(blocks):
    items = []
    cnt = Counter(frozenset(bl) for bl in blocks)
    for bl, c in cnt.items():
        items.extend([frozenset(bl)] * c)
    cover = {p: [i for i, it in enumerate(items) if p[0] in it and p[1] in it] for p in PAIRS}
    adj = {i: set() for i in range(len(items))}
    for p, (i, j) in cover.items():
        adj[i].add(j); adj[j].add(i)
    return items, adj, cover

def bipartite_color(adj):
    # FULL per-component BFS 2-coloring; returns (bipartite, color, parent,
    # conflict_edge). No early return - parents cover every component so the
    # fundamental-cycle extraction below is valid.
    color = {}; parent = {}; conflict = None
    for s in range(len(adj)):
        if s in color: continue
        color[s] = 0; parent[s] = None
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if w not in color:
                    color[w] = 1 - color[u]; parent[w] = u; q.append(w)
                elif color[w] == color[u] and conflict is None:
                    conflict = (u, w)
    return (conflict is None), color, parent, conflict

def tree_path(parent, a, b):
    # path a->lca->b in the BFS tree
    da = set(); x = a
    while x is not None:
        da.add(x); x = parent[x]
    path_b = []; x = b
    while x not in da:
        path_b.append(x); x = parent[x]
    lca = x
    pa = []
    x = a
    while x != lca:
        pa.append(x); x = parent[x]
    pa.append(lca)
    return pa + path_b  # a..lca..b

def odd_simple_cycle(adj, color, parent, conflict):
    # fundamental cycle of the conflict edge in the BFS tree: tree path
    # (even - same colors) + edge = odd simple cycle
    u, w = conflict
    if color[u] != color[w]:
        return None
    cyc = tree_path(parent, u, w)
    return cyc

def is_odd_cycle(cyc):
    return len(cyc) % 2 == 1  # nodes = edges for a simple cycle; must be odd

# ---- enumeration (verbatim rec(), 150s cap; prefix stable vs t348c/t349 stage1) ----
t0 = time.time()
designs = []
pair_use = Counter()
chosen = []
def rec():
    target = None
    for p in PAIRS:
        if pair_use[p] < 2:
            target = p; break
    if target is None:
        designs.append(tuple(sorted(frozenset(bl) for bl in chosen)))
        return
    a, b = target
    for bl in ALL_BLOCKS:
        if target not in [(x, y) for x in bl for y in bl if x < y]:
            continue
        ps = [(x, y) for x in bl for y in bl if x < y]
        if any(pair_use[p] + 1 > 2 for p in ps): continue
        if sum(1 for bl2 in chosen if bl2 == bl) >= 2: continue
        for p in ps: pair_use[p] += 1
        chosen.append(bl)
        rec()
        chosen.pop()
        for p in ps: pair_use[p] -= 1
        if len(designs) > 500000 or time.time() - t0 > 150: return
    return
rec()
designs = list(dict.fromkeys(designs))
prefix = designs[:40000]
assert len(prefix) >= 40000
print('enumerated:', len(designs), 'prefix 40000 ready %.0fs' % (time.time()-t0), flush=True)

doubled_hist_all = Counter()      # doubled-block count over ALL prefix designs
doubled_by_bip = Counter()        # (n_doubled, bipartite)
conv = []
for idx, d0 in enumerate(prefix):
    d = [tuple(sorted(bl)) for bl in d0]
    cnt = Counter(frozenset(bl) for bl in d)
    nd = sum(1 for c in cnt.values() if c == 2)
    doubled_hist_all[nd] += 1
    items, adj, cover = conflict_graph(d)
    bip, color, parent, conflict = bipartite_color(adj)
    doubled_by_bip[(nd, bip)] += 1
    if not bip:
        cyc = odd_simple_cycle(adj, color, parent, conflict)
        assert cyc is not None and is_odd_cycle(cyc), (idx, cyc)
        conv.append((idx, d, items, adj, cover, cyc, nd))
print('odd cycles found:', len(conv), flush=True)
print('doubled_hist_all:', dict(sorted(doubled_hist_all.items())))
print('doubled x bipartite:', dict(sorted(doubled_by_bip.items())), flush=True)

# ---- characterize the odd cycles ----
len_hist = Counter(); common_hist = Counter(); dbl_in_cycle_hist = Counter()
shared_hist = Counter(); examples = []
for (idx, d, items, adj, cover, cyc, nd) in conv:
    L = len(cyc)
    len_hist[L] += 1
    inter = set(items[cyc[0]])
    for i in cyc[1:]:
        inter &= items[i]
    common_hist[len(inter)] += 1
    # how many distinct doubled BLOCK SETS participate (via their copies)
    cnt = Counter(items)
    dbl_sets = {fs for fs, c in cnt.items() if c == 2}
    involved = {items[i] for i in cyc}
    dbl_in_cycle_hist[len(involved & dbl_sets)] += 1
    shared = [len(items[cyc[k]] & items[cyc[(k+1) % L]]) for k in range(L)]
    shared_hist[tuple(sorted(Counter(shared).items()))] += 1
    if len(examples) < 4:
        examples.append({'idx': idx, 'blocks': sorted(map(sorted, d)),
            'odd_cycle': [sorted(items[i]) for i in cyc],
            'shared_along': shared, 'common_points': sorted(inter),
            'doubled_sets_in_cycle': len(involved & dbl_sets), 'n_doubled': nd})
summary = {'n_odd': len(conv),
    'doubled_hist_all': dict(sorted(doubled_hist_all.items())),
    'doubled_x_bip': {str(k): v for k, v in sorted(doubled_by_bip.items())},
    'odd_cycle_length_hist': dict(sorted(len_hist.items())),
    'common_points_hist': dict(sorted(common_hist.items())),
    'doubled_sets_in_cycle_hist': dict(sorted(dbl_in_cycle_hist.items())),
    'shared_pattern_hist': {str(k): v for k, v in sorted(shared_hist.items())},
    'examples': examples}
print(json.dumps({k: v for k, v in summary.items() if k != 'examples'}, indent=1))
json.dump(summary, open('t349_992b_characterization.json', 'w'), indent=1)
print('DONE t349_992b')
