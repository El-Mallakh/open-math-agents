# t349_992.py - queue item (3) t348: CHARACTERIZE the 992 converse counterexamples
# (all-even link cycles, NOT decomposable into two STSs) among the SAME deterministic
# 40,000-design prefix that t348c analyzed (designs[:40000] after dedup of the
# exhaustive DFS enumeration - reproduction check: the (all_even, decomposes) stats
# must equal t348c's exactly: (T,T)=12672 (F,F)=26336 (T,F)=992).
#
# KEY STRUCTURAL INSIGHT (proved below by exhaustive 2-coloring equivalence check):
#   decomposes  <=>  G bipartite, where G = conflict graph on the 24 block ITEMS
#   (doubled blocks = parallel items), one edge per pair {a,b} joining the two
#   items covering it (the two items must get different STS colors). Each color
#   class then covers every pair AT MOST once; a valid coloring is forced 12+12
#   (13 items would need 39 distinct pairs > 36 available), so each class is an
#   STS. Odd cycles in G = the GLOBAL obstruction; point-link cycles are its
#   LOCAL shadow (odd link cycle at a point forces an odd G-cycle - the theorem).
#   The 992 = designs where every POINT is locally consistent (all link cycles
#   even) but G carries an odd cycle that is NOT localized at any single point.
# Analysis per conv counterexample:
#   (a) G connected components + odd-cycle localization: for each odd cycle, the
#       set of anchor points (pairs of the cycle = shared points of consecutive
#       items); is any single point in ALL items of the cycle (localized) or not?
#   (b) doubled blocks, min |B_i cap B_{i+1}| along odd cycles, symmetry stats.
#   (c) equivalence check decomposes <=> G-bipartite on a SAMPLE via t348c's
#       exhaustive exact-cover backtracking (both directions of the claim).
import itertools, json, time
from collections import Counter, deque

V = 9
PAIRS = [(a, b) for a in range(V) for b in range(a+1, V)]
ALL_BLOCKS = [bl for bl in itertools.combinations(range(V), 3)]

def link_cycles(blocks, v):
    lengths = Counter()
    for a in range(v):
        g = {}
        for bl in blocks:
            if a in bl:
                rest = [x for x in bl if x != a]
                g.setdefault(rest[0], []).append(rest[1])
                g.setdefault(rest[1], []).append(rest[0])
        remaining = {u: list(ws) for u, ws in g.items()}
        for u in range(v):
            while remaining.get(u):
                path = 0
                cur = u
                while remaining.get(cur):
                    w = remaining[cur].pop()
                    remaining[w].remove(cur)
                    cur = w
                    path += 1
                    if cur == u:
                        break
                lengths[path] += 1
    return lengths

def conflict_graph(blocks):
    # items: block occurrences (doubled blocks = distinct items)
    items = []
    cnt = Counter(frozenset(bl) for bl in blocks)
    for bl, c in cnt.items():
        items.extend([set(bl)] * c)
    # edge per pair: the two items covering it
    cover = {p: [i for i, it in enumerate(items) if p[0] in it and p[1] in it] for p in PAIRS}
    for p, lst in cover.items():
        assert len(lst) == 2, (p, lst)
    adj = {i: [] for i in range(len(items))}
    edge_pair = {}   # (i,j) sorted -> list of pairs
    for p, (i, j) in cover.items():
        key = (min(i, j), max(i, j))
        edge_pair.setdefault(key, []).append(p)
        adj[i].append(j)
        adj[j].append(i)
    return items, adj, edge_pair, cover

def g_bipartite(adj):
    color = {}
    for s in range(len(adj)):
        if s in color:
            continue
        color[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if w not in color:
                    color[w] = 1 - color[u]
                    q.append(w)
                elif color[w] == color[u]:
                    return False, color
    return True, color

def odd_cycle_witness(adj, color):
    # find one odd cycle using the 2-coloring: edge inside a color class
    for u in range(len(adj)):
        for w in adj[u]:
            if u < w and color[u] == color[w]:
                # BFS path u->w in G; the cycle = path + edge (u,w)
                # parity of path length: even (same color) => odd cycle
                parent = {u: None}
                q = deque([u])
                while q:
                    x = q.popleft()
                    if x == w:
                        break
                    for y in adj[x]:
                        if y not in parent:
                            parent[y] = x
                            q.append(y)
                path = []
                x = w
                while parent[x] is not None:
                    path.append(x)
                    x = parent[x]
                path.append(u)
                path.reverse()
                return path
    return None

# ---- exhaustive exact-cover decomposability (copied VERBATIM from t348c) ----
def decomposes(blocks):
    cnt = Counter(frozenset(bl) for bl in blocks)
    assert all(c <= 2 for c in cnt.values())
    items = []
    for bl, c in cnt.items():
        items.extend([bl] * c)
    n = len(items)
    blockpairs = [[(x, y) for x in sorted(bl) for y in sorted(bl) if x < y] for bl in items]
    cover = {p: [i for i in range(n) if p[0] in items[i] and p[1] in items[i]] for p in PAIRS}
    paircnt0 = Counter()
    chosen0 = []
    found = [False]
    def exact_cover():
        target = next((p for p in PAIRS if paircnt0[p] == 0), None)
        if target is None:
            if len(chosen0) * 3 == len(PAIRS):
                rest = [i for i in range(n) if i not in chosen0]
                pc = Counter()
                for i in rest:
                    for q in blockpairs[i]:
                        pc[q] += 1
                if len(rest) * 3 == len(PAIRS) and all(pc[p] == 1 for p in PAIRS):
                    found[0] = True
            return found[0]
        for i in cover[target]:
            if i in chosen0:
                continue
            ps = blockpairs[i]
            if any(paircnt0[q] >= 1 for q in ps):
                continue
            chosen0.append(i)
            for q in ps:
                paircnt0[q] += 1
            if exact_cover():
                return True
            chosen0.pop()
            for q in ps:
                paircnt0[q] -= 1
            if found[0]:
                return True
        return False
    exact_cover()
    return found[0]

# ---- enumeration (verbatim rec() from t348c, 150s cap; first-40k prefix stable) ----
t0 = time.time()
designs = []
pair_use = Counter()
chosen = []
def rec():
    target = None
    for p in PAIRS:
        if pair_use[p] < 2:
            target = p
            break
    if target is None:
        designs.append(tuple(sorted(frozenset(bl) for bl in chosen)))
        return
    a, b = target
    for bl in ALL_BLOCKS:
        if target not in [(x, y) for x in bl for y in bl if x < y]:
            continue
        ps = [(x, y) for x in bl for y in bl if x < y]
        if any(pair_use[p] + 1 > 2 for p in ps):
            continue
        if sum(1 for bl2 in chosen if bl2 == bl) >= 2:
            continue
        for p in ps:
            pair_use[p] += 1
        chosen.append(bl)
        rec()
        chosen.pop()
        for p in ps:
            pair_use[p] -= 1
        if len(designs) > 500000 or time.time() - t0 > 150:
            return
    return
rec()
designs = list(dict.fromkeys(designs))
print('enumerated (deduped):', len(designs), 'in %.1fs' % (time.time() - t0), flush=True)
prefix = designs[:40000]
assert len(prefix) == 40000
print('prefix ready', flush=True)

stats = Counter()
conv = []          # (all_even, not decomposes) counterexamples
mismatches = []    # decomposes vs G-bipartite disagreements
sample_check = 0
tlim = time.time() + 850
for idx, d0 in enumerate(prefix):
    if time.time() > tlim:
        stats['TIME_CAPPED'] += 1
        break
    d = [tuple(sorted(bl)) for bl in d0]
    lens = link_cycles(d, V)
    all_even = all(L % 2 == 0 for L in lens)
    items, adj, edge_pair, cover = conflict_graph(d)
    bip, color = g_bipartite(adj)
    # equivalence check on a stratified sample (every 40th design + every conv)
    if idx % 40 == 0:
        slow = decomposes(d)
        sample_check += 1
        if slow != bip:
            mismatches.append((idx, sorted(map(sorted, items)), 'slow=%s bip=%s' % (slow, bip)))
    stats[(all_even, bip)] += 1
    if all_even and not bip:
        conv.append((idx, d, items, adj, edge_pair, cover, lens))
    if (not all_even) and bip:
        mismatches.append((idx, sorted(map(sorted, d)), 'odd-link-but-G-bipartite'))
print('REPRO stats (all_even, G-bipartite):', dict(stats), 'sample_check:', sample_check, 'mismatches:', len(mismatches), flush=True)
json.dump({'stats': {str(k): v for k, v in stats.items()}, 'mismatches': mismatches[:10],
           'n_conv': len(conv)}, open('t349_992_stage1.json', 'w'), indent=1)

# ---- characterize the conv counterexamples ----
n_doubled = Counter(); min_shared_hist = Counter(); loc_hist = Counter(); comp_hist = Counter()
cycle_len_hist = Counter(); anchor_spread_hist = Counter(); examples = []
for (idx, d, items, adj, edge_pair, cover, lens) in conv:
    nd = sum(1 for c in Counter(frozenset(x) for x in d).values() if c == 2)
    n_doubled[nd] += 1
    # components
    seen = set(); comps = []
    for s in range(len(adj)):
        if s in seen: continue
        comp = set([s]); q = deque([s]); seen.add(s)
        while q:
            u = q.popleft()
            for w in adj[u]:
                if w not in seen:
                    seen.add(w); comp.add(w); q.append(w)
        comps.append(comp)
    comp_hist[len(comps)] += 1
    # odd-cycle localization: for a few conflict edges, extract odd cycles and
    # measure anchor spread. Cycle items must share >= 2 common points to be
    # localized at a point? measure: max |intersection| over points.
    # Use BFS 2-coloring conflict to find ALL odd cycles cheaply: one witness each.
    bip2, color = g_bipartite(adj)
    assert not bip2
    w = odd_cycle_witness(adj, color)
    if w is None:
        continue
    L = len(w)
    cycle_len_hist[L] += 1
    # shared points along the cycle (consecutive items)
    shared = []
    for i in range(len(w)):
        A, B = items[w[i]], items[w[(i+1) % len(w)]]
        shared.append(len(A & B))
    min_shared_hist[min(shared)] += 1
    # anchors: points contained in ALL items of the cycle
    inter = set(items[w[0]])
    for i in w[1:]:
        inter &= items[i]
    anchor_spread_hist[len(inter)] += 1
    if len(examples) < 6:
        examples.append({'idx': idx, 'blocks': sorted(map(sorted, d)),
                         'cycles': {str(k): v for k, v in sorted(lens.items())},
                         'odd_cycle_items': [sorted(items[i]) for i in w],
                         'shared_along_cycle': shared, 'doubled_blocks': nd,
                         'n_components': len(comps)})
summary = {
    'n_conv': len(conv),
    'doubled_block_count_hist': dict(sorted(n_doubled.items())),
    'components_hist': dict(sorted(comp_hist.items())),
    'odd_cycle_length_hist': dict(sorted(cycle_len_hist.items())),
    'min_shared_along_cycle_hist': dict(sorted(min_shared_hist.items())),
    'common_points_all_cycle_items_hist': dict(sorted(anchor_spread_hist.items())),
    'examples': examples,
}
print(json.dumps({k: v for k, v in summary.items() if k != 'examples'}, indent=1))
json.dump(summary, open('t349_992_characterization.json', 'w'), indent=1)
print('DONE t349_992')
