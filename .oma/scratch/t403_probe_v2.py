# t403 probe v2: gated-twin hunt for the bare 2029^2 world.
# B = 2029^k * 13^e * 157^f (k=2..4, e=0..4, f=0..2), single gate from
# G = {2,3,7,43,1873,24337,342733}. Record every twin + its gate set.
from sympy import factorint, isprime


def phi(n):
    r = n
    for p, e in factorint(n).items():
        r = r // p * (p - 1)
    return r


def controlled_twins(target, allowed, exclude):
    sols = []
    def dfs(i, t, n):
        if t == 1:
            if n != exclude:
                sols.append(n)
            return
        if i == len(allowed):
            return
        p = allowed[i]
        dfs(i + 1, t, n)
        if t % (p - 1) == 0:
            dfs(i + 1, t // (p - 1), n * p)
        pk, cur = p - 1, p
        while t % (pk * p) == 0:
            pk *= p
            cur *= p
            dfs(i + 1, t // pk, n * cur)
    dfs(0, target, 1)
    return sorted(set(sols))


assert 27 in controlled_twins(18, [3, 19], exclude=19)  # sanity

G = [2, 3, 7, 43, 1873, 24337, 342733]
found = []
for k in (2, 3, 4):
    for e in (0, 1, 2, 3, 4):
        for f in (0, 1, 2):
            B = 2029**k * 13**e * 157**f
            pb = sorted(set(factorint(B)))
            t = phi(B)
            for g in G:
                if g in pb:
                    continue
                tw = controlled_twins(t, pb + [g], exclude=B)
                for T in tw:
                    gates = sorted(set(factorint(T)) - set(pb))
                    found.append((B, g, T, gates))
                    print(f"B={B}  gate={g}  T={T}  gates(T)={gates}  phi={phi(T)}")
            if not any(g == gg for (_, gg, _, _) in found if _ == B or True):
                pass
print()
print(f"total gated twins: {len(found)}")
# summarize minimal gate sets
from collections import defaultdict
agg = defaultdict(list)
for B, g, T, gates in found:
    agg[tuple(gates)].append((B, T))
for gs, lst in sorted(agg.items(), key=lambda kv: len(kv[1])):
    print(f"gate set {list(gs)}: {len(lst)} twins, e.g. {lst[0]}")
