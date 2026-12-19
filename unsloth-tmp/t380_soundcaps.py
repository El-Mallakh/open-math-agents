# t380_soundcaps.py -- SOUND per-level caps for Band-C k=2 m>=3 DFS elimination.
# Fix: cap_X used ratio(x)^i for the prefix product; prefix factors x_k < x_j have
# ratio(x_k) > ratio(x_j), so the sound prefix UB is T_j = prod_{k<j} ratio(g_k),
# g = [41,43,47,53,...] (x_k >= g_k by induction: x_k prime, x_k >= x_{k-1}+2,
# next prime after g_{k-1} is g_k). Sound level-j cap: largest x >= 41 with
#   T_j * ratio(x) * ratio(x+2)^(m-1-j) > G   (else dead at level j, since LHS
#   is decreasing in x: product of 1+1/(x-1) and (1+1/(x+1))^(m-1-j)).
# Re-classify the 48 dfs + 5 cap_dead skeletons; DFS with (C)-only + sound caps.
import json, time
from fractions import Fraction
from bisect import bisect_left, bisect_right

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
PRIMES = sieve(1000000)
G = [41,43,47,53,59,61,67,71,73,79]
# verify T_j <= ratio(41)^j and g gaps
assert all(G[k+1] >= G[k]+2 for k in range(len(G)-1))

def lastX(pred, hi=1000000):
    # pred is monotone (LHS/RHS = T_j * (1+1/(x-1)) * (1+1/(x+1))^(m-1-j) strictly
    # decreasing in x >= 41), so binary search for the boundary = scan-with-break.
    if not pred(41): return None
    if pred(hi): return hi
    lo, h = 41, hi          # invariant: pred(lo) true, pred(h) false
    while h - lo > 1:
        mid = (lo + h) // 2
        if pred(mid): lo = mid
        else: h = mid
    return lo

def sound_cap(j, m, nG, dG):
    """Largest x >= 41 with T_j * x * (x+2)^(m-1-j) * dG > (x-1)*(x+1)^(m-1-j) * Tj.den * nG,
    else None. T_j as Fraction(num,den)."""
    tn, td = 1, 1
    for k in range(j):
        tn *= G[k]; td *= G[k]-1
    k = m-1-j
    def pred(x):
        return tn * x * (x+2)**k * dG > td * (x-1) * (x+1)**k * nG
    return lastX(pred)

def plant_control():
    """Positive control: plant a prime solution (x0<..<x_{m-1}), then solve the
    Diophantine C*P - D2*Q = 1 (extgcd; gcd(P,Q)=1 for the planted tuples) to get
    (C, D2). The dfs machinery only consumes (C, D2, nG, dG), so it MUST find the
    planted solution (caps/(C)/(R)/leaf are all necessary conditions, hence admit it)."""
    from sympy import isprime
    import math
    def extgcd(a, b):
        if b == 0: return (a, 1, 0)
        g, x, y = extgcd(b, a % b)
        return (g, y, x - (a // b) * y)
    for m, xs in ((3, [41, 43, 47]), (4, [41, 43, 47, 53])):
        P = math.prod(xs); Q = math.prod([x - 1 for x in xs])
        g, u, v = extgcd(P, Q)
        assert g == 1, (P, Q, g)
        # u*P + v*Q = 1; want C*P - D2*Q = 1 => C = u + Q*t, D2 = -v + P*t
        assert u * P + v * Q == 1
        t = max(0, (-u) // Q + 1, v // P + 1)
        C = u + Q * t; D2 = -v + P * t
        assert C > 0 and D2 > 0 and C * P == D2 * Q + 1
        nG, dG = Fraction(D2, C).numerator, Fraction(D2, C).denominator
        caps = [sound_cap(j, m, nG, dG) for j in range(0, m - 1)]
        assert all(c is not None for c in caps), ("control cap None", m, caps)
        sols = [0]
        def rec2(i, prev, Pf, Qf):
            rem = m - 1 - i
            lo = max(41, prev + 2)
            k = D2 * Qf - C * Pf
            if k <= 0: return
            lo = max(lo, D2 * Qf // k + 1)
            hi = min(caps[i], 1000000)
            if lo > hi: return
            def ok(x):
                return Pf * x * (x + 2) ** rem * dG > Qf * (x - 1) * (x + 1) ** rem * nG
            if not ok(lo): return
            b = hi
            if not ok(b):
                a2 = lo
                while b - a2 > 1:
                    mid = (a2 + b) // 2
                    if ok(mid): a2 = mid
                    else: b = mid
                b = a2
            for x in PRIMES[bisect_left(PRIMES, lo):bisect_right(PRIMES, b)]:
                P2 = Pf * x; Q2 = Qf * (x - 1)
                if rem == 1:
                    E2 = D2 * Q2; Dn2 = E2 - C * P2
                    if Dn2 > 0 and (E2 - 1) % Dn2 == 0:
                        w = (E2 - 1) // Dn2
                        if C * P2 * w == E2 * (w - 1) + 1 and w > x:
                            sols[0] += 1
                            if sols[0] == 1:
                                print("  control leaf recovered:", (list(range(i + 1, i + 2)), x, w), flush=True)
                else:
                    rec2(i + 1, x, P2, Q2)
        rec2(0, 39, 1, 1)   # root sentinel 39 => lo = max(41, 39+2) = 41 (x0=41 legal!)
        assert sols[0] >= 1, ("CONTROL FAILED: planted solution not found", m, xs, C, D2)
        print("POSITIVE CONTROL OK: m=%d planted %s, C=%d D2=%d caps=%s, found %d sol(s)"
              % (m, xs, C, D2, caps, sols[0]), flush=True)

def main():
    plant_control()
    d = json.load(open("bandC_k2_cert.json"))
    sk = d["skeletons"]
    dfs = [e for e in sk if e["cls"]=="dfs"]
    cd  = [e for e in sk if e["cls"]=="cap_dead"]
    t0 = time.time()
    # (1) cap_dead re-check: sound predicate must fail at x=41 at the recorded level
    for e in cd:
        m = e["m"]
        D2 = 2*e["D"]; Gf = Fraction(D2, e["C"]); nG, dG = Gf.numerator, Gf.denominator
        # level m-1 is the leaf (solved linearly); levels 0..m-2 are searched
        deads = [j for j in range(0, m-1) if sound_cap(j, m, nG, dG) is None]
        assert deads, ("cap_dead skeleton NOT tight-dead", e["omega"], e["T"], m)
        print("cap_dead OK: omega=%d T=%s m=%d dead_level(certgen)=%d sound-dead levels=%s" %
              (e["omega"], e["T"], m, e["dead_level"], deads), flush=True)
    # (2) dfs skeletons: sound caps; tight-dead? else DFS (C)+sound caps
    out = []
    tot_nodes = 0; ndead = 0
    for e in dfs:
        m = e["m"]; C = e["C"]; D2 = 2*e["D"]
        Gf = Fraction(D2, C); nG, dG = Gf.numerator, Gf.denominator
        caps = [sound_cap(j, m, nG, dG) for j in range(0, m-1)]
        if any(c is None for c in caps):
            j = caps.index(None); ndead += 1
            print("SOUND-DEAD: omega=%d T=%s m=%d level=%d" % (e["omega"], e["T"], m, j), flush=True)
            out.append({"omega":e["omega"],"T":e["T"],"m":m,"C":C,"D":e["D"],"cls":"sound_dead","dead_level":j})
            continue
        # DFS: (C)-only + sound caps; exact leaf solve (no primality needed for elimination)
        # (C) LHS/RHS = (P/Q)*(1+1/(x-1))*((x+2)/(x+1))^rem is strictly decreasing in x,
        # so the (C) break point is found by binary search; only primes <= min(cap, bnd) scanned.
        nodes = [0]; sols = [0]
        t1 = time.time()
        def c_bnd(i, prev, P, Q, rem, lo, hi):
            """Largest x in [lo,hi] with (C) passing, or None. Monotone."""
            def ok(x):
                return P*x * (x+2)**rem * dG > Q*(x-1) * (x+1)**rem * nG
            if not ok(lo): return None
            if ok(hi): return hi
            a, b = lo, hi
            while b - a > 1:
                mid = (a+b)//2
                if ok(mid): a = mid
                else: b = mid
            return a
        def rec(i, prev, P, Q):
            nodes[0] += 1
            rem = m-1-i
            lo = max(41, prev+2)
            # (R) leaf-necessity prune, propagated: a completion needs Dn>0 at the
            # leaf, i.e. C*Pfull < D2*Qfull; ratios grow, so C*P*x < D2*Q*(x-1)
            # is necessary for EVERY child: x*(D2*Q - C*P) > D2*Q.
            k = D2*Q - C*P
            if k <= 0: return
            lo = max(lo, D2*Q//k + 1)
            hi = min(caps[i], 1000000)
            if lo > hi: return
            bnd = c_bnd(i, prev, P, Q, rem, lo, hi)
            if bnd is None: return
            for x in PRIMES[bisect_left(PRIMES, lo):bisect_right(PRIMES, bnd)]:
                P2 = P*x; Q2 = Q*(x-1)
                if rem == 1:
                    E = D2*Q2; Dn = E - C*P2
                    if Dn > 0 and (E-1) % Dn == 0:
                        w = (E-1)//Dn
                        if C*P2*w == E*(w-1)+1 and w > x:
                            sols[0] += 1
                            print("  !! SOLUTION", e["T"], m, prev, x, w, flush=True)
                else:
                    rec(i+1, x, P2, Q2)
        rec(0, 39, 1, 1)   # root sentinel 39 => lo = 41 (fixes x0=41 skip)
        if nodes[0] > 50_000_000:
            raise SystemExit("NODE BLOWUP on omega=%d T=%s m=%d caps=%s" % (e["omega"], e["T"], m, caps))
        assert sols[0] == 0, ("SOLUTION FOUND", e["T"], m)
        print("  dfs ok: omega=%d T=%s m=%d caps=%s nodes=%d %.1fs" %
              (e["omega"], e["T"], m, caps, nodes[0], time.time()-t1), flush=True)
        tot_nodes += nodes[0]
        out.append({"omega":e["omega"],"T":e["T"],"m":m,"C":C,"D":e["D"],"cls":"dfs","caps":caps,"nodes":nodes[0]})
    print("DONE: dfs=%d -> sound_dead=%d, dfs_survivors=%d, nodes=%d, %.1fs" %
          (len(dfs), ndead, len(dfs)-ndead, tot_nodes, time.time()-t0), flush=True)
    json.dump(out, open("bandC_k2_soundcaps.json","w"))
    print("WROTE bandC_k2_soundcaps.json", flush=True)

if __name__ == "__main__":
    main()
