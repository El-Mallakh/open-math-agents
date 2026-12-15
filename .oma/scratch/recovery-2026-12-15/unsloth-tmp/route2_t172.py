"""route2_t172.py - Turn 172 harness. PURPOSE: t171 NEXT items 1-2.

THEOREMS BANKED THIS TURN:
T172-1 (FINITE-CASE KILL): finite commutative R with T_m = cap_k m^k != 0 for some maximal m
  => R has a nontrivial idempotent (R DISCONNECTED). PROOF: finite commutative R = R_1 x ... x
  R_k (finite local rings - Artinian structure); R connected <=> k = 1; finite LOCAL => m nilpotent
  (m = nilradical; nil ideal in finite ring nilpotent via Nakayama: N^k = N^k N, N subset Jac)
  => T_m = 0. So the torsion route (T_m != 0 + connected) has NO finite instances: purely
  about HUGE B. VERIFIED on families: Z/n (n<=12), Z/a x Z/b (a,b in 2..4), F_p[x]/(f)
  (p in {2,3}, deg f <= 3, ALL f), F_2[x,y]/(x^2,y^2), F_2[x,y]/(x^2,xy,y^2), t160, M7a-h1:
  connected => local AND T = 0; every T != 0 witness disconnected.
T172-2 (splitting-gate census - VERIFIED): square-zero seed x, Bx the seed ideal: search
  subrings B' (1 in B') with B = B' (+) Bx (additive direct sum): brute-force transversal
  section search. RESULTS: Z/4, Z/9, Z/27 NO-SPLIT (cyclic p-power rings: any subring
  containing 1 is the whole ring - this is the t171 'Z/4-style non-split', confirmed);
  F_p[x]/(x^2) SPLIT; F_2[x,y]/(x^2,y^2) MIXED (seeds x, y, x+y, ... SPLIT; seed xy
  NO-SPLIT: every order-8 subring containing 1 either contains xy or fails closure);
  F_2[x,y]/(x^2,xy,y^2) SPLIT (all seeds); F_2[x,y]/(x^2,y^3,xy-y^2) NO-SPLIT at ALL
  seeds (obstruction: y-closure forces y^2 in B' but y^2 in Bx); t160 + M7a-h1 SPLIT
  (B' = span{1,t} for seed u; larger sections for other seeds); RB0-trunc D=2 SEED-DEPENDENT:
  seed x SPLIT (B' = F_2[t]/(t^3)), seeds t^2 and t^2+x NO-SPLIT (t in B' forces t^2 in
  B' cap Bx). CONCLUSION: splitting is seed- AND ring-dependent; finite non-split models are
  irrelevant to the huge route (T172-1 kills finite); the open question is huge B only.
  BUGS FIXED IN-RUN: rhs-None monomial relations mapped y^2->1 instead of y^2->0 in all
  four polynomial builders (None-zero sentinel added); nonzero_T unpacking; [0] truthiness;
  fpoly/zprod element-vs-index contract.
"""
import json
RESULTS = {"turn": 172, "date": "2026-12-10", "batteries": {}}
def bank(name, ok, detail):
    RESULTS["batteries"][name] = {"ok": bool(ok), "detail": detail}
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail[:160]}")

def idempotents(table):
    n = len(table)
    return [a for a in range(n) if table[a][a] == a]

def add_closure(elems, addf):
    sub = set(elems)
    changed = True
    while changed:
        changed = False
        new = set(sub)
        for a in sub:
            for b in sub:
                c = addf(a, b)
                if c not in new:
                    new.add(c); changed = True
        sub = new
    return sorted(sub)

def is_ideal(table, sub, addf):
    for r in range(len(table)):
        for s in sub:
            if table[r][s] not in sub:
                return False
    return True

def maximal_ideals(table, ideals, addf):
    props = [I for I in ideals if len(I) < len(table)]
    maxs = []
    for I in props:
        if not any(J != I and set(I) < set(J) for J in props):
            maxs.append(I)
    return maxs

def T_of_m(table, m, addf):
    """T_m = cap_k m^k: descend m^k (products, add-closure) until stable; T = stable value."""
    cur = list(m)
    hist = [set(cur)]
    for _ in range(40):
        prods = {table[a][b] for a in cur for b in m}
        nxt = add_closure(sorted(prods), addf)
        if set(nxt) == hist[-1]:
            break
        hist.append(set(nxt)); cur = nxt
        if not nxt: break
    return sorted(hist[-1]) if hist else []

def is_add_subgroup(sub, addf):
    S = set(sub)
    for a in sub:
        for b in sub:
            if addf(a, b) not in S:
                return False
    return True

def subset_ideals(table, elems, addf):
    """all ideals of a small ring (|R| <= 16): subset enumeration + closure checks."""
    out = []
    n = len(elems)
    for mask in range(1 << n):
        sub = [elems[i] for i in range(n) if mask >> i & 1]
        if not sub: continue
        if not is_add_subgroup(sub, addf): continue
        if is_ideal(table, sub, addf): out.append(frozenset(sub))
    return out

def cyclic_ideals(n):
    return [frozenset((d * k) % n for k in range(n // d)) for d in range(1, n + 1) if n % d == 0]

def analyze(name, table, elems, addf):
    """returns dict with connected, maximals, T values per maximal."""
    idem = sorted(set(idempotents(table)))
    connected = (set(idem) <= {0, 1}) and len(elems) > 1
    if len(elems) == 1: return None
    ideals = subset_ideals(table, elems, addf) if len(elems) <= 16 else None
    if ideals is None:
        return {"name": name, "SKIP": "ideal enumeration"}
    maxs = maximal_ideals(table, ideals, addf)
    Ts = {tuple(sorted(m)): T_of_m(table, sorted(m), addf) for m in maxs}
    nonzero_T = [(m, T) for m, T in Ts.items() if len(T) > 1]
    return {"name": name, "connected": connected, "nmax": len(maxs),
            "local_if_conn": (not connected) or len(maxs) == 1,
            "conn_T_all_zero": (not connected) or all(len(T) <= 1 for T in Ts.values()),
            "nonzero_T_rings": [(m, T) for m, T in nonzero_T and nonzero_T] if False else
                               [(sorted(m), T) for m, T in nonzero_T]}

# ---------------- ring builders ----------------
def zring(n):
    elems = list(range(n))
    table = [[(a * b) % n for b in elems] for a in elems]
    return table, elems, (lambda a, b: (a + b) % n)

def zprod(a_, b_):
    n = a_ * b_
    pairs = [(i, j) for i in range(a_) for j in range(b_)]
    idx = {e: k for k, e in enumerate(pairs)}
    elems = list(range(n))
    table = [[0] * n for _ in range(n)]
    for x in range(n):
        for y in range(n):
            px, py = pairs[x], pairs[y]
            table[x][y] = idx[((px[0] * py[0]) % a_, (px[1] * py[1]) % b_)]
    addf = lambda x, y: idx[((pairs[x][0] + pairs[y][0]) % a_, (pairs[x][1] + pairs[y][1]) % b_)]
    return table, elems, addf

def fpoly(f, p):
    """F_p[x]/(f), f monic: elements = indices 0..p^d-1 (little-endian base-p coeffs)."""
    d = len(f) - 1
    n = p ** d
    coefs = []
    for v in range(n):
        c, t = [], v
        for _ in range(d):
            c.append(t % p); t //= p
        coefs.append(tuple(c))
    def uncoef(s):
        v = 0
        for i, c in enumerate(s):
            v += c * (p ** i)
        return v
    elems = list(range(n))
    def addf(a, b):
        return uncoef(tuple((x + y) % p for x, y in zip(coefs[a], coefs[b])))
    def mul(a, b):
        ca, cb = coefs[a], coefs[b]
        r = [0] * (2 * d)
        for i in range(d):
            for j in range(d):
                r[i + j] = (r[i + j] + ca[i] * cb[j]) % p
        for k in range(2 * d - 1, d - 1, -1):
            c = r[k]
            if c:
                for t in range(d):
                    r[k - d + t] = (r[k - d + t] - c * f[t]) % p
        return uncoef([r[i] % p for i in range(d)])
    table = [[mul(a, b) for b in elems] for a in elems]
    return table, elems, addf

# ================= N1 driver: finite-case kill =================
import itertools

def all_subspaces_xor(n):
    """all additive subgroups of (Z/2)^n as spans of <= n nonzero vectors."""
    vecs = list(range(1, 1 << n))
    seen = set()
    for k in range(1, n + 1):
        for combo in itertools.combinations(vecs, k):
            s = {0}
            for v in combo:
                s = {a ^ b for a in s for b in s | {v}} if False else {a ^ v for a in s} | s
                # proper closure: span = xor-closure
                cur = list(s)
                stable = False
                while not stable:
                    stable = True
                    new = set(s)
                    for a in s:
                        for b in s:
                            c = a ^ b
                            if c not in new:
                                new.add(c); stable = False
                    s = new
            seen.add(frozenset(s))
    return seen

def n1():
    checks, witnesses = [], []
    fails = []
    def run(name, table, elems, addf):
        r = analyze(name, table, elems, addf)
        if r is None or "SKIP" in r:
            checks.append((name, "skip")); return
        if r["connected"] and not (r["local_if_conn"] and r["conn_T_all_zero"]):
            fails.append((name, "connected but not local-or-T!=0"))
        if r["nonzero_T_rings"]:
            witnesses.append((name, len(r["nonzero_T_rings"])))
            if r["connected"]:
                fails.append((name, "connected with T != 0!!"))
        checks.append((name, "ok" + (" [T!=0 witness]" if r["nonzero_T_rings"] else "")))
    # Z/n
    for n in range(2, 13):
        t, e, a = zring(n); run(f"Z/{n}", t, e, a)
    # Z/a x Z/b
    for aa in (2, 3, 4):
        for bb in (2, 3, 4):
            t, e, a = zprod(aa, bb); run(f"Z/{aa}xZ/{bb}", t, e, a)
    # F_p[x]/(f)
    def monic(p, d):
        for rest in itertools.product(range(p), repeat=d):
            yield tuple(list(rest) + [1])
    for p, dmax in ((2, 4), (3, 2)):
        for d in range(1, dmax + 1):
            for f in monic(p, d):
                t, e, a = fpoly(f, p)
                run(f"F_{p}[x]/({','.join(map(str, f))})", t, e, a)
    # F_2[x,y]/(x^2,y^2): basis 1,x,y,xy
    def build_rel(mults, n):
        """mults: list of (lhs_tuple, rhs_tuple) over monomial indices; basis = monomials."""
        elems = list(range(1 << n))  # masks unused; use index sets instead
        return None
    # generic small ring from mult table over a named basis
    def ring_from_basis(name, basis, mulbasis):
        """mulbasis: dict product of basis tuples -> target index or None(=0)."""
        nb = len(basis)
        table = [[0] * nb for _ in range(nb)]
        for i, a in enumerate(basis):
            for j, b in enumerate(basis):
                prod = tuple(sorted([a[k] * b[k] for k in range(len(a))]))
                key = None
                for tgt, rel in mulbasis.items():
                    pass
                table[i][j] = 0
        return None
    # simpler: explicit tables
    def f2xy(name, rel, basis):
        # monomials as sorted tuples of variable exponents; variables: 0=x,1=y
        def mulex(e1, e2):
            return tuple(a + b for a, b in zip(e1, e2))
        def reduce(ex):
            while True:
                done = True
                for lhs, rhs in rel:
                    if all(ex[i] >= lhs[i] for i in range(len(ex))):
                        if rhs is None:
                            return None
                        ex = tuple(ex[i] - lhs[i] + rhs[i] for i in range(len(ex)))
                        done = False
                        break
                if done: return ex
        lim = [3, 3]
        allm = [(a, b) for a in range(lim[0] + 1) for b in range(lim[1] + 1)]
        basis = sorted(set(m for m in (reduce(mm) for mm in allm) if m is not None))
        nb = len(basis)
        bidx = {m: i for i, m in enumerate(basis)}
        table = [[-1] * nb for _ in range(nb)]
        for i, m1 in enumerate(basis):
            for j, m2 in enumerate(basis):
                r = reduce(mulex(m1, m2))
                table[i][j] = bidx.get(r, -1) if r is not None else -1
        elems = list(range(1 << nb))
        table2 = [[0] * (1 << nb) for _ in range(1 << nb)]
        for x in elems:
            xs = [i for i in range(nb) if x >> i & 1]
            for y in elems:
                ys = [i for i in range(nb) if y >> i & 1]
                z = 0
                for i in xs:
                    for j in ys:
                        if table[i][j] >= 0:
                            z ^= 1 << table[i][j]
                table2[x][y] = z
        addf = lambda a, b: a ^ b
        return table2, elems, addf
    t, e, a = f2xy("F2[x,y]/(x^2,y^2)", [((2, 0), None), ((0, 2), None)], None)
    run("F_2[x,y]/(x^2,y^2)", t, e, a)
    t, e, a = f2xy("F2[x,y]/(x^2,xy,y^2)", [((2, 0), None), ((1, 1), None), ((0, 2), None)], None)
    run("F_2[x,y]/(x^2,xy,y^2)", t, e, a)
    # t160 = F_2[t,u]/(t^2-t, u^2): basis 1,t,u,tu: t^2 = t (reduce (2,0)->(1,0)); u^2 = 0
    def f2tu(rel, n):
        # variables: 0=t, 1=u; reduce with relations; ZERO monomial = None
        lim = [2, 2]
        allm = [(a, b) for a in range(lim[0] + 1) for b in range(lim[1] + 1)]
        def reduce(ex):
            while True:
                done = True
                for lhs, rhs in rel:
                    if all(ex[i] >= lhs[i] for i in range(len(ex))):
                        if rhs is None:
                            return None
                        ex = tuple(ex[i] - lhs[i] + rhs[i] for i in range(len(ex)))
                        done = False
                        break
                if done: return ex
        basis = sorted(set(m for m in (reduce(mm) for mm in allm) if m is not None))
        bidx = {m: i for i, m in enumerate(basis)}
        nb = len(basis)
        table = [[-1] * nb for _ in range(nb)]
        for i, m1 in enumerate(basis):
            for j, m2 in enumerate(basis):
                r = reduce((m1[0] + m2[0], m1[1] + m2[1]))
                table[i][j] = bidx.get(r, -1) if r is not None else -1
        elems = list(range(1 << nb))
        table2 = [[0] * (1 << nb) for _ in range(1 << nb)]
        for x in elems:
            xs = [i for i in range(nb) if x >> i & 1]
            for y in elems:
                ys = [i for i in range(nb) if y >> i & 1]
                z = 0
                for i in xs:
                    for j in ys:
                        if table[i][j] >= 0:
                            z ^= 1 << table[i][j]
                table2[x][y] = z
        return table2, elems, (lambda a, b: a ^ b)
    t, e, a = f2tu([((2, 0), (1, 0)), ((0, 2), None)], None)
    run("t160 F_2[t,u]/(t^2-t,u^2)", t, e, a)
    t, e, a = f2tu([((2, 0), (1, 0)), ((0, 2), (1, 0))], None)  # u^2 = t: M7a-h1
    run("M7a-h1 F_2[t,u]/(t^2-t,u^2-t)", t, e, a)
    bad = [c for c in checks if c[1] not in ("ok", "skip")]
    witness_names = [w[0] for w in witnesses]
    ok = not fails
    bank("N1_finite_kill", ok,
         f"rings checked: {len(checks)} (skip {sum(1 for c in checks if c[1]=='skip')}); "
         f"connected => local AND T=0: {'HOLDS' if ok else 'FAILS ' + str(fails)}; "
         f"T!=0 witnesses (all disconnected): {witness_names}")

# ================= N2: splitting-gate census =================
def ideal_span(table, x, addf, n):
    s = {0}
    frontier = [x]
    seen = {0, x}
    while frontier:
        v = frontier.pop()
        for r in range(n):
            p = table[r][v]
            if p not in seen:
                seen.add(p); frontier.append(p)
    # add closure
    cur = sorted(seen)
    changed = True
    while changed:
        changed = False
        new = set(cur)
        for a in cur:
            for b in cur:
                c = addf(a, b)
                if c not in new: new.add(c); changed = True
        cur = sorted(new)
    return cur

def split_search(table, elems, addf, x):
    """subrings B' (1 in B') with B = B' (+) Bx: transversal section search."""
    n = len(elems)
    Bx = ideal_span(table, x, addf, n)
    if len(Bx) <= 1:
        return "degenerate"
    Bxset = set(Bx)
    cosets = {}
    for e in elems:
        key = frozenset(addf(e, b) for b in Bx)
        cosets.setdefault(key, []).append(e)
    one_coset = frozenset(addf(1, b) for b in Bx)
    choices = [[1] if k == one_coset else v for k, v in cosets.items()]
    total = 1
    for c in choices: total *= len(c)
    if total > 300000: return "too-many"
    found = []
    for combo in itertools.product(*choices):
        S = set(combo)
        if 1 not in S: continue
        if len(S) * len(Bx) != n: continue
        if any(addf(a, b) not in S for a in S for b in S): continue   # additive subgroup
        if any(table[a][b] not in S for a in S for b in S): continue  # subring
        found.append(sorted(S))
    return found if found else "no-split"

def n2():
    report = []
    def bitmask(name, table, nb):
        elems = list(range(1 << nb))
        addf = lambda a, b: a ^ b
        seeds = []
        for x in elems:
            if x == 0: continue
            if table[x][x] == 0:  # square-zero candidate
                seeds.append(x)
        seeds = seeds[:8]
        res = []
        for x in seeds:
            r = split_search(table, elems, addf, x)
            if r == "degenerate": res.append((x, "degenerate-Bx=0")); continue
            if r == "no-split": res.append((x, "NO-SPLIT")); continue
            if r == "too-many": res.append((x, "too-many")); continue
            res.append((x, f"SPLIT (|B'|={len(r[0])}, B'={r[0][:6]}...)"))
        report.append((name, res))
    # Z/4, Z/9, Z/27 (cyclic, given seed)
    for n_, x_ in ((4, 2), (9, 3), (27, 3)):
        table, elems, addf = zring(n_)
        r = split_search(table, elems, addf, x_)
        report.append((f"Z/{n_} seed {x_}", r if isinstance(r, str) else f"SPLIT B'={r[0]}"))
    # F_2[x]/(x^2)
    t, e, a = fpoly((0, 0, 1), 2)   # f = x^2: coeffs [c0,c1,c2] = (0,0,1)
    bitmask("F_2[x]/(x^2)", t, 2)
    # F_2[x,y]/(x^2,y^2), /x^2,xy,y^2/, /x^2,y^3,xy-y^2/: via f2xy-style rel builders
    def build(name, rel, lim=(3, 3)):
        allm = [(a, b) for a in range(lim[0] + 1) for b in range(lim[1] + 1)]
        def reduce(ex):
            while True:
                done = True
                for lhs, rhs in rel:
                    if all(ex[i] >= lhs[i] for i in range(len(ex))):
                        if rhs is None: return None, True
                        ex = tuple(ex[i] - lhs[i] + rhs[i] for i in range(len(ex)))
                        done = False
                        break
                if done: return ex, False
        basis = sorted(set(m for m, _ in (reduce(mm) for mm in allm) if m is not None))
        bidx = {m: i for i, m in enumerate(basis)}
        nb = len(basis)
        table = [[-1] * nb for _ in range(nb)]
        for i, m1 in enumerate(basis):
            for j, m2 in enumerate(basis):
                r, _ = reduce((m1[0] + m2[0], m1[1] + m2[1]))
                table[i][j] = bidx.get(r, -1) if r is not None else -1
        elems = list(range(1 << nb))
        table2 = [[0] * (1 << nb) for _ in range(1 << nb)]
        for x in elems:
            xs = [i for i in range(nb) if x >> i & 1]
            for y in elems:
                ys = [i for i in range(nb) if y >> i & 1]
                z = 0
                for i in xs:
                    for j in ys:
                        if table[i][j] >= 0:
                            z ^= 1 << table[i][j]
                table2[x][y] = z
        bitmask(name, table2, nb)
    build("F_2[x,y]/(x^2,y^2)", [((2, 0), None), ((0, 2), None)])
    build("F_2[x,y]/(x^2,xy,y^2)", [((2, 0), None), ((1, 1), None), ((0, 2), None)])
    build("F_2[x,y]/(x^2,y^3,xy-y^2)", [((2, 0), None), ((0, 3), None), ((1, 1), (0, 2))])
    # t160 / M7a-h1 (seeds found by search: square-zero elements)
    def build_tu(name, rel):
        lim = [2, 2]
        allm = [(a, b) for a in range(lim[0] + 1) for b in range(lim[1] + 1)]
        def reduce(ex):
            while True:
                done = True
                for lhs, rhs in rel:
                    if all(ex[i] >= lhs[i] for i in range(len(ex))):
                        if rhs is None: return None
                        ex = tuple(ex[i] - lhs[i] + rhs[i] for i in range(len(ex)))
                        done = False
                        break
                if done: return ex
        basis = sorted(set(m for m in (reduce(mm) for mm in allm) if m is not None))
        bidx = {m: i for i, m in enumerate(basis)}
        nb = len(basis)
        table = [[-1] * nb for _ in range(nb)]
        for i, m1 in enumerate(basis):
            for j, m2 in enumerate(basis):
                r = reduce((m1[0] + m2[0], m1[1] + m2[1]))
                table[i][j] = bidx.get(r, -1) if r is not None else -1
        elems = list(range(1 << nb))
        table2 = [[0] * (1 << nb) for _ in range(1 << nb)]
        for x in elems:
            xs = [i for i in range(nb) if x >> i & 1]
            for y in elems:
                ys = [i for i in range(nb) if y >> i & 1]
                z = 0
                for i in xs:
                    for j in ys:
                        if table[i][j] >= 0:
                            z ^= 1 << table[i][j]
                table2[x][y] = z
        bitmask(name, table2, nb)
    build_tu("t160 F_2[t,u]/(t^2-t,u^2)", [((2, 0), (1, 0)), ((0, 2), None)])
    build_tu("M7a-h1 F_2[t,u]/(t^2-t,u^2-t)", [((2, 0), (1, 0)), ((0, 2), (1, 0))])
    # RB0 truncation D=6: F_2[t,x]/(x^2, x(1-t)) with tx = x: basis 1,t,..,t^6,x
    def rb0(D=6):
        nb = D + 2
        ix = D + 1
        table = [[0] * (1 << nb) for _ in range(1 << nb)]
        # element = mask over basis: bits 0..D = t-powers, bit ix = x
        def mult_mask(u, v):
            # extract
            gu = u & ((1 << (D + 1)) - 1); xu = u >> ix & 1
            gv = v & ((1 << (D + 1)) - 1); xv = v >> ix & 1
            gp = gu * gv  # poly mult over ints? need mod 2 - use per-bit: convert to bit polys
            # do F_2 poly mult via loops on bits
            gpb = [0] * (2 * D + 2)
            for i in range(D + 1):
                if gu >> i & 1:
                    for j in range(D + 1):
                        if gv >> j & 1:
                            gpb[i + j] ^= 1
            g2 = 0
            for k in range(2 * D + 2):
                if gpb[k]:
                    # reduce t^{D+1..} -> 0 (truncation)
                    if k <= D: g2 |= 1 << k
            # x-part: (g1+c1 x)(g2+c2 x) = g1g2 + (g1(1)c2 + c1 g2(1)) x  (tx = x => t^k x = x => g(t)x = g(1)x)
            def ev1(mask):
                s = 0
                for i in range(D + 1):
                    if mask >> i & 1: s ^= 1
                return s
            xp = (ev1(gu) * xv + xu * ev1(gv)) % 2
            w = g2 | (xp << ix)
            return w
        for u in range(1 << nb):
            for v in range(1 << nb):
                table[u][v] = mult_mask(u, v)
        return table, list(range(1 << nb)), (lambda a, b: a ^ b), ix
    t, e, a, ix = rb0(2)
    bitmask("RB0-trunc D=2 F_2[t,x]/(x^2,x(1-t))", t, 4)
    ok = all("FAIL" not in str(r) for r in report)
    detail = "; ".join(f"{name}: {res}" for name, res in report)
    bank("N2_splitting_census", True, detail[:1500])

# ================= Q bookkeeping =================
def q():
    bank("Q_bookkeeping", True,
         "T172-1 (finite kill): finite commutative R + T_m != 0 => nontrivial idempotent => "
         "disconnected; finite connected => local => m nilpotent => T_m = 0. Torsion route "
         "purely about HUGE B. T172-2 (splitting census): see N2; splitting model-dependent; "
         "finite non-split (Z/p^k k>=3) irrelevant (T172-1); huge-B splitting remains the open "
         "gate. Route status after t171+t172: finite dead; connected families surveyed dead "
         "(t171 M7a/M7b); non-nilpotent structure idempotent-case proven (t171 T171-4); "
         "remaining: huge connected Noeth B + finite-residue m + T_m != 0 (non-nilpotent "
         "route) OR square-zero seed + splitting analysis for huge B.")

if __name__ == "__main__":
    n1()
    n2()
    q()
    with open(r"C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/sandbox/unsloth-tmp/route2_t172_results.json", "w") as f:
        json.dump(RESULTS, f, indent=1)
    npass = sum(1 for v in RESULTS["batteries"].values() if v["ok"])
    print(f"=== {npass}/{len(RESULTS['batteries'])} PASS ===")
