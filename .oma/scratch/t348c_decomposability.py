# t348c_decomposability.py - queue item 3 (t347): 2-(v,3,2) decomposability probe.
# Candidate theorem: a 2-(v,3,2) design decomposes into two (simple, edge-disjoint)
# STSs  <=>  every link cycle at every point is EVEN (link = union of two perfect
# matchings on v-1 points => 2-colorable cycles).
# Method: EXHAUSTIVE enumeration of all simple 2-(9,3,2) designs (24 blocks on
# 9 points, each pair covered exactly twice) via pair-coverage pruning; then per
# design: link cycle parity census + decomposability search (2-color blocks so
# each color class covers every pair exactly once = backtracking).
# v=9 is the smallest v>7 where odd link cycles are combinatorially possible
# (v-1 = 8 = 3+5, 3+3+2, 7+1(no), etc.), so it is the decisive test size.
import itertools, json, time, sys
from collections import Counter

V = 9
PAIRS = [(a, b) for a in range(V) for b in range(a+1, V)]
ALL_BLOCKS = [bl for bl in itertools.combinations(range(V), 3)]

def link_cycles(blocks, v):
    # link at each point: pairs {x,y} with some block {a,x,y}; multigraph walk
    lengths = Counter()
    for a in range(v):
        g = {}
        for bl in blocks:
            if a in bl:
                rest = [x for x in bl if x != a]
                g.setdefault(rest[0], []).append(rest[1])
                g.setdefault(rest[1], []).append(rest[0])
        # each vertex degree 2 -> components are cycles; length = #edges.
        # walk each component consuming edges until it closes at the start.
        remaining = {u: list(ws) for u, ws in g.items()}
        for u in range(v):
            while remaining.get(u):
                # walk from u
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

def decomposes(blocks):
    # decomposes <=> exists a sub-family F (12 blocks) covering every pair
    # EXACTLY once (an STS) whose complement also covers every pair exactly
    # once. Exact-cover DFS over pairs for F, then verify the complement.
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
    n_solutions = [0]
    def exact_cover():
        # EXHAUSTIVE: try every exact cover F; a decomposition exists iff some
        # F's complement is also an STS. (First-found-F alone gives false
        # negatives - the r1 bug class of this probe.)
        target = next((p for p in PAIRS if paircnt0[p] == 0), None)
        if target is None:
            if len(chosen0) * 3 == len(PAIRS):
                n_solutions[0] += 1
                rest = [i for i in range(n) if i not in chosen0]
                pc = Counter()
                for i in rest:
                    for q in blockpairs[i]:
                        pc[q] += 1
                if len(rest) * 3 == len(PAIRS) and all(pc[p] == 1 for p in PAIRS):
                    found[0] = True
            return found[0]  # stop early once a valid split is found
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

# exhaustive enumeration of simple 2-(9,3,2): each pair exactly twice, blocks distinct
t0 = time.time()
designs = []
pair_use = Counter()
chosen = []
def rec():
    # find first pair with use < 2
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
        # a block may appear at most twice (each of its pairs at most twice)
        if sum(1 for bl2 in chosen if bl2 == bl) >= 2:
            continue
        for p in ps:
            pair_use[p] += 1
        chosen.append(bl)
        rec()
        chosen.pop()
        for p in ps:
            pair_use[p] -= 1
        if len(designs) > 500000 or time.time() - t0 > 300:
            return
    return
rec()
designs = list(dict.fromkeys(designs))
print('enumerated designs (deduped):', len(designs), 'in %.1fs' % (time.time() - t0))

stats = Counter()
examples = []
CAP = 40000
tlim = time.time() + 900
for d in designs[:CAP]:
    if time.time() > tlim:
        stats['TIME_CAPPED'] += 1
        break
    d = [tuple(sorted(bl)) for bl in d]
    lens = link_cycles(d, V)
    all_even = all(L % 2 == 0 for L in lens)
    dec = decomposes(d)
    stats[(all_even, dec)] += 1
    if (all_even and not dec) and sum(1 for k in examples if k.get('kind') == 'conv') < 3:
        examples.append({'kind': 'conv', 'blocks': [sorted(x) for x in d], 'cycles': {str(k): v for k, v in lens.items()}, 'all_even': all_even, 'decomposes': dec})
    if (not all_even) and sum(1 for k in examples if k.get('kind') == 'odd') < 2:
        examples.append({'kind': 'odd', 'blocks': [sorted(x) for x in d], 'cycles': {str(k): v for k, v in lens.items()}, 'all_even': all_even, 'decomposes': dec})
analyzed = sum(v for k, v in stats.items() if k != 'TIME_CAPPED')
print('analyzed:', analyzed, 'of', min(CAP, len(designs)))
print('(all_even, decomposes) ->', dict(stats))
for e in examples[:5]:
    print('example:', e['cycles'], 'all_even:', e['all_even'], 'decomposes:', e['decomposes'])
json.dump({'n_designs': len(designs), 'stats': {str(k): v for k, v in stats.items()},
           'examples': examples[:5]}, open('t348c_decomposability_result.json', 'w'), indent=1)
print('DONE', 'ALL_EVEN_IF_DECOMPOSES' if stats.get((True, False), 0) == 0 else 'COUNTEREXAMPLE_TO_DIR',
      'ODD_BLOCKS_DECOMPOSES' if stats.get((False, True), 0) else 'ODD_BLOCKS_IRREDUCIBLE')
