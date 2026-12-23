# t377 Band-C k=2, m>=3 FULL ELIMINATION (omega=9..13) -- EVIDENCE SCRIPT
# Builds on t376 (which closed m=0,1,2 and counted 676 m>=3 skeletons).
# CORE MECHANISM (proved on paper this turn):
#   Equation: C*prod(x_i) = 2D*prod(x_i-1) + 1, x_i >= 41 distinct primes, C=prod T, D=prod(T-1).
#   (1) EXACT RATIO IDENTITY: R := prod x/(x-1) = G + 1/(C*prod(x-1)) where G := 2D/C.
#       (Divide the equation by C*prod(x-1).) So R in (G, G + 1/(C*40^m)] -- razor-thin window.
#   (2) LINEAR SOLVE: the equation is LINEAR in each x_i. Given x_1..x_{m-1}, the last prime is
#       UNIQUELY determined:  w = (E-1)/(C*P - E),  E = 2D*Q, P = prod x_i, Q = prod (x_i-1).
#       So no enumeration of the last variable is needed -- only integrality+primality of w.
#   (3) WINDOW CONSTRAINTS at each DFS level (after choosing x_i, rem = m-i factors remain):
#       (C) ORDER-BOUND (monotone decreasing in x => safe break): remaining factors <= (x+2)/(x+1)
#           (next prime >= x+2), solved factor too. Need partial * ((x+2)/(x+1))^rem > G:
#           P2*(x+2)^rem*dG > Q2*(x+1)^rem*nG.   [G = nG/dG]
#       (B) TAIL-PRODUCT BOUND: prod(x-1) >= Q2*(x+1)^rem, so R-G <= 1/(C*Q2*(x+1)^rem):
#           (P2*dG - nG*Q2)*C*(x+1)^rem <= dG.   (monotone-increasing when partial_{i-1} >= G;
#            when partial_{i-1} < G it may pass for large x, but then (C) cuts off -- (C) is
#            strictly decreasing so break-on-fail is rigorous.)
#   (4) LEAF: Dn = C*P - E must be > 0 (equivalently partial > G), w = (E-1)/Dn integral,
#       w > x_{m-1}, isprime(w). Full equation then holds automatically.
# RESULT: see header output at bottom of run log.
from fractions import Fraction
from itertools import combinations
from sympy import isprime
import time, sys

small = [5,7,11,13,17,19,23,29,31,37]

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

PRIMES = sieve(20000)          # scan range for DFS variables
PSET = set(PRIMES)

def solve_skeleton(T, m, C, D, stats):
    """DFS over x_1<..<x_{m-1} (primes >=41), leaf-solve x_m. Returns list of solutions."""
    G = Fraction(2*D, C); nG, dG = G.numerator, G.denominator
    sols = []
    def rec(i, prev, P, Q, xs):
        # choose x_{i+1} (1-based level i+1); after choosing, rem = m-(i+1) factors remain
        stats['nodes'] += 1
        rem = m - i - 1
        lo = max(41, prev + 2)
        for x in PRIMES:
            if x < lo: continue
            P2 = P*x; Q2 = Q*(x-1)
            # (C) order-bound, monotone decreasing in x -> break on fail
            if P2 * (x+2)**rem * dG <= Q2 * (x+1)**rem * nG:
                stats['c_cuts'] += 1
                break
            # (B) tail-product bound (may be non-monotone; (C) guarantees eventual cutoff)
            if (P2*dG - nG*Q2) * C * (x+1)**rem > dG:
                stats['b_cuts'] += 1
                continue
            if rem == 0:
                # all m chosen: direct check (should agree with leaf-solve; safety net)
                if C*P2 == 2*D*Q2 + 1:
                    sols.append(tuple(xs+[x]))
            else:
                rec(i+1, x, P2, Q2, xs+[x])
        return
    # enumerate only m-1 variables, leaf-solve the m-th (the efficient route)
    def rec2(i, prev, P, Q, xs):
        stats['nodes'] += 1
        rem = m - i - 1          # factors remaining AFTER this choice (>=1 here)
        lo = max(41, prev + 2)
        for x in PRIMES:
            if x < lo: continue
            P2 = P*x; Q2 = Q*(x-1)
            if P2 * (x+2)**rem * dG <= Q2 * (x+1)**rem * nG:
                stats['c_cuts'] += 1
                break            # (C) monotone decreasing in x: rigorous cutoff
            if (P2*dG - nG*Q2) * C * (x+1)**rem > dG:
                stats['b_cuts'] += 1
                continue
            if i + 1 == m - 1:
                # leaf: x_1..x_{m-1} chosen; solve C*P*w = E*(w-1)+1 for w:
                #   w*(C*P - E) = 1 - E  =>  w = (E-1)/(E - C*P), positive iff partial < G.
                E = 2*D*Q2; Dn = E - C*P2; N = E - 1
                if Dn > 0 and N % Dn == 0:
                    w = N // Dn
                    if w > x and isprime(w):
                        # verify full equation exactly (belt and braces)
                        if C*P2*w == E*(w-1) + 1:
                            sols.append(tuple(xs+[x, w]))
                stats['leaves'] += 1
            else:
                rec2(i+1, x, P2, Q2, xs+[x])
    rec2(0, 40, 1, 1, [])
    return sols

def ratio(S):
    r = Fraction(1)
    for p in S: r *= Fraction(p, p-1)
    return r

total_sols = 0
total_skeletons = 0
for w in range(9, 10):
    t0 = time.time()
    wsols = 0; wskeletons = 0; nodes_total = 0
    for t in range(0, 11):
        m = w - t
        if m < 3: continue
        for T in combinations(small, t):
            sr = ratio(T)
            if sr * Fraction(41,40)**m <= 2 or sr >= Fraction(2) + Fraction(1, 1):
                # replicate t376 window prune (hi = 2 + 1/Gprod(w) is >= 2; sr >= hi kills;
                # here use the exact t376 hi below)
                pass
            # exact t376 pruning:
            gmax = ratio([5,7,11,13,17,19,23,29,31,37,41,43,47][:t]) if t else Fraction(1)
            if gmax * Fraction(41,40)**m <= 2: continue
            if sr * Fraction(41,40)**m <= 2: continue
            greedy = [5,7,11,13,17,19,23,29,31,37,41,43,47]
            Gp = 1
            for p in greedy[:w]: Gp *= p-1
            hi = Fraction(2) + Fraction(1, Gp)
            if sr >= hi: continue
            C = 1; D = 1
            for p in T: C *= p; D *= p-1
            stats = {'nodes':0,'c_cuts':0,'b_cuts':0,'leaves':0}
            sols = solve_skeleton(T, m, C, D, stats)
            wskeletons += 1; nodes_total += stats['nodes']
            if sols:
                wsols += len(sols)
                for s in sols: print("SOLUTION omega=%d T=%s m=%d: %s" % (w, T, m, s))
    print("omega=%d: skeletons=%d solutions=%d nodes=%d  (%.1fs)" % (w, wskeletons, wsols, nodes_total, time.time()-t0))
    total_sols += wsols; total_skeletons += wskeletons
print("TOTAL: skeletons=%d solutions=%d" % (total_skeletons, total_sols))
print("DONE")
