# t378 Band-C k=2, m>=3 FULL ELIMINATION v2 (omega=9..13) -- EVIDENCE SCRIPT
# Same mechanism as t377 (proved on paper):
#   Equation: C*prod(x_i) = 2D*prod(x_i-1) + 1, x_i >= 41 distinct primes, C=prod T, D=prod(T-1).
#   (1) R := prod x/(x-1) = G + 1/(C*prod(x-1)), G := 2D/C  (exact identity).
#   (2) LINEAR LEAF SOLVE: equation is linear in each x_i; given x_1..x_{m-1},
#       w*(C*P - E) = 1 - E with E = 2D*Q  =>  w = (E-1)/(E - C*P), positive iff partial < G.
#   (3) PROVEN PER-LEVEL CAP (new in v2, kills the t377 blowup):
#       x_j < x_i => every earlier factor (1+1/(x_j-1)) >= (1+1/(x_i-1)), so (C) forces
#       (x/(x-1))^i * ((x+2)/(x+1))^(m-i) > G.  LHS strictly decreasing in x -> 1 < G,
#       so x_i <= X_i := last x passing.  Computed by integer cross-mult scan; break-safe.
#   (4) (C) order-bound (monotone decreasing in x => break-on-fail rigorous):
#       P2*(x+2)^rem*dG > Q2*(x+1)^rem*nG,  rem = m-i factors remain after x_i.
#   (5) (B) tail-product bound (continue on fail; (C)+caps guarantee termination):
#       (P2*dG - nG*Q2)*C*(x+1)^rem <= dG.
#   (6) MOD-P DEATH PAIR: p in T with p | 2D => p | LHS but RHS == 1 mod p => skeleton dies
#       instantly (pairs inside small: {5,11} via 5|10, {7,29} via 7|28, {11,23} via 11|22).
#   (7) LEAF RESIDUE FILTER: for p in T, p !| 2D: 2D*prod(x-1) == -1 mod p required.
#   (8) LEAF: w integral, w > x_{m-1}, isprime(w), full equation re-verified.
# VALIDATION (this turn): omega=9 t377 run = 0 sols; independent no-pruning brute force on
#   T={5,7,11,13,17,19}, x,y<=3000 = 0 integral leaf candidates; (C)-allowed level-1 range
#   (18 primes, max 113) matches hand estimate ~96-116; positive-control leaf solve on a
#   synthetic solvable instance recovers the planted prime.
# RESULTS (run 2026-12-18, t378_result.log): omega=9: 19/19 death-pair; omega=10: 81 pair +
#   1 cap-dead, 3 DFS'd; omega=11: 132+1, 8 DFS'd; omega=12: 174+1, 15; omega=13: 217+2, 22.
#   TOTAL: 676 skeletons = 623 death-pair + 5 cap-dead + 48 DFS (3015 nodes) -> 0 SOLUTIONS.
#   INDEPENDENT CHECKS: (A) caps+(C)-only DFS (no (B)) on the 48 survivors: 0;
#   (B) m=3 survivor brute force (all x,y pairs <= cap, exact leaf z-solve): 0.
#   => BAND-C k=2 (7 <= omega <= 13) FULLY ELIMINATED: omega=7,8 (t376) + 9..13 m=1,2 (t376)
#   + 9..13 m>=3 (this script). The last Band-C k=2 sorry is closable.
from fractions import Fraction
from itertools import combinations
from sympy import isprime
from bisect import bisect_left
import time

small = [5,7,11,13,17,19,23,29,31,37]
greedy13 = [5,7,11,13,17,19,23,29,31,37,41,43,47]

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

PRIMES = sieve(1000000)

def ratio(S):
    r = Fraction(1)
    for p in S: r *= Fraction(p, p-1)
    return r

def cap_X(i, m, G, nG, dG, hi=1000000):
    """Largest x >= 41 with (x/(x-1))^i * ((x+2)/(x+1))^(m-i) > G, or None."""
    last = None
    for x in range(41, hi+1):
        lhs = x**i * (x+2)**(m-i) * dG
        rhs = (x-1)**i * (x+1)**(m-i) * nG
        if lhs > rhs: last = x
        else: break
    return last

def solve_skeleton(T, m, C, D, stats):
    # (6) mod-p death pair
    D2 = 2*D
    for p in T:
        if D2 % p == 0:
            stats['death_pair'] += 1
            return []
    G = Fraction(D2, C); nG, dG = G.numerator, G.denominator
    # (3) per-level caps
    caps = []
    for i in range(1, m):
        X = cap_X(i, m, G, nG, dG)
        if X is None:
            stats['cap_dead'] += 1
            return []
        caps.append(X)
    if any(caps[i] > caps[i+1] for i in range(len(caps)-1)):
        pass  # ordering handled inside DFS via prev
    sols = []
    def rec(i, prev, P, Q, xs):
        # choose x_{i+1}; 0-based level i; rem = m-i-1 factors remain AFTER choice (>=1)
        stats['nodes'] += 1
        rem = m - i - 1
        lo = max(41, prev + 2)
        X = caps[i]
        for x in PRIMES[bisect_left(PRIMES, lo):]:
            if x > X: break
            P2 = P*x; Q2 = Q*(x-1)
            # (4) order-bound: monotone decreasing in x => rigorous break
            if P2 * (x+2)**rem * dG <= Q2 * (x+1)**rem * nG:
                stats['c_cuts'] += 1
                break
            # (5) tail-product bound
            if (P2*dG - nG*Q2) * C * (x+1)**rem > dG:
                stats['b_cuts'] += 1
                continue
            if i + 1 == m - 1:
                # leaf: solve for w = (E-1)/(E - C*P)
                E = D2*Q2; Dn = E - C*P2; N = E - 1
                if Dn > 0 and N % Dn == 0:
                    w = N // Dn
                    if w > x and isprime(w):
                        ok = True
                        # (7) leaf residue filter for p in T, p !| 2D
                        for p in T:
                            prod = 1
                            for y in xs + [x, w]: prod = (prod * (y-1)) % p
                            if (D2 % p) * prod % p != (p - 1) % p:
                                ok = False; break
                        if ok and C*P2*w == E*(w-1) + 1:
                            sols.append(tuple(xs + [x, w]))
                stats['leaves'] += 1
            else:
                rec(i+1, x, P2, Q2, xs + [x])
    rec(0, 40, 1, 1, [])
    return sols

total_sols = 0; total_skeletons = 0; total_deaths = 0; total_capdead = 0; total_nodes = 0
t0all = time.time()
for w in range(9, 14):
    t0 = time.time()
    wsols = 0; wskeletons = 0; wdeaths = 0; wcapdead = 0; wnodes = 0
    for t in range(0, 11):
        m = w - t
        if m < 3: continue
        gmax = ratio(greedy13[:t]) if t else Fraction(1)
        if gmax * Fraction(41,40)**m <= 2: continue
        Gp = 1
        for p in greedy13[:w]: Gp *= p-1
        hi = Fraction(2) + Fraction(1, Gp)
        for T in combinations(small, t):
            sr = ratio(T)
            if sr * Fraction(41,40)**m <= 2 or sr >= hi: continue
            C = 1; D = 1
            for p in T: C *= p; D *= p-1
            stats = {'nodes':0,'c_cuts':0,'b_cuts':0,'leaves':0,'death_pair':0,'cap_dead':0}
            sols = solve_skeleton(T, m, C, D, stats)
            wskeletons += 1; wnodes += stats['nodes']
            wdeaths += stats['death_pair']; wcapdead += stats['cap_dead']
            if sols:
                wsols += len(sols)
                for s in sols: print("SOLUTION omega=%d T=%s m=%d: %s" % (w, T, m, s), flush=True)
    print("omega=%d: skeletons=%d (death-pair=%d cap-dead=%d) nodes=%d solutions=%d  (%.1fs)"
          % (w, wskeletons, wdeaths, wcapdead, wnodes, wsols, time.time()-t0), flush=True)
    total_sols += wsols; total_skeletons += wskeletons
    total_deaths += wdeaths; total_capdead += wcapdead; total_nodes += wnodes
print("TOTAL: skeletons=%d death-pair=%d cap-dead=%d nodes=%d solutions=%d  (%.1fs)"
      % (total_skeletons, total_deaths, total_capdead, total_nodes, total_sols, time.time()-t0all))
print("DONE")
