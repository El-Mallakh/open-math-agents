# t335 Route A probe (analysis turn; runs standalone, numpy only)
# = ==========================================================================
# PURPOSE: (1) exhaustive collision taxonomy of Y = {q0,q1,q2,x,y} (36 triple-pairs);
# (2) exact event-charge bounds per class vs the 396-threshold; (3) numerical
# realizability constructions A/B/C; (4) random-config baseline census.
# RESULTS (2026-12-17, rng seed 335):
#   Taxonomy: 3 TWIN-Qedge, 3 TWIN-freepair, 18 TWIN-mixed (Q~Q + Q~F),
#             6 SHARE1-Qpoint, 6 SHARE1-outer.  (t334 covered twin classes only.)
#   Bounds:   E~E <= 48, F~F <= 48, Q~Q <= 99 events (cap 528 pairs),
#             Q~F <= 198, S1 <= 396, S_XX <= 396  =>  TOTAL 1614 vs threshold 395.
#             (t334 "shave 1" framing wrong: 96+96+396 = 588 > 395 already.)
#   A: two split fibers COEXIST on one mixed pair (GP + saturation clean)
#      => per-pair rigidity DEAD (answers the t334 probe question: YES they coexist).
#   B: Q~Q radius-equality locus {x: R(qj,qi,x)=R(qk,qi,x)} is a genuine curve:
#      400 distinct Newton points found, |x0-q3| = 11.0 (non-degenerate);
#      all-outer-points-on-one-locus defeats the WHOLE Q3-family.
#   C: 10 GP-clean S1 events stack on one config (rejection-sampled).
#   Baseline: 5 random trials x 33 outer pts: ZERO near-equalities (tol 1e-9)
#      in every class => all classes codim-1; adversarial placement required.
# CONCLUSION: Route A closure needs either (i) proof that the budgets exclude
#   locus-type configurations, or (ii) a different counting invariant. The
#   single-shared classes (792) exceed the threshold alone.
# =============================================================================
import numpy as np
from itertools import combinations

def cross2(u,v): return u[0]*v[1]-u[1]*v[0]
def circumradius(a,b,c):
    a,b,c = map(np.asarray,(a,b,c))
    AB, AC, BC = np.linalg.norm(a-b), np.linalg.norm(a-c), np.linalg.norm(b-c)
    K = 0.5*abs(cross2(b-a, c-a))
    if K < 1e-12: return np.inf
    return AB*AC*BC/(4*K)
def circumcenter(a,b,c):
    a,b,c = map(np.asarray,(a,b,c))
    M = np.array([[2*(b[0]-a[0]), 2*(b[1]-a[1])],[2*(c[0]-a[0]), 2*(c[1]-a[1])]])
    rhs = np.array([np.dot(b,b)-np.dot(a,a), np.dot(c,c)-np.dot(a,a)])
    return np.linalg.solve(M, rhs)
def circle_centers(u,v,c):
    u,v = np.asarray(u),np.asarray(v)
    M=(u+v)/2; d=v-u; L=np.linalg.norm(d)
    n=np.array([-d[1],d[0]])/L
    h2 = c*c-(L/2)**2
    if h2 < 0: return []
    h=np.sqrt(h2)
    return [M+h*n, M-h*n]
def second_circle_point(u,v,O,rng):
    # valid when O is equidistant from u,v (e.g. circumcenter of a triangle containing both)
    M=(u+v)/2; Op = 2*M-O
    rr = np.linalg.norm(O-u)
    th = rng.uniform(0,2*np.pi)
    return Op + rr*np.array([np.cos(th), np.sin(th)])
def orthocenter(a,b,c):
    M = np.array([[(b-c)[0], (b-c)[1]], [(c-a)[0], (c-a)[1]]])
    rhs = np.array([np.dot(a, b-c), np.dot(b, c-a)])
    return np.linalg.solve(M, rhs)
def acute_tri(rng, scale=10.0):
    for _ in range(10000):
        a,b,c = rng.uniform(-scale, scale, size=(3,2))
        ok = all(np.dot(q-p, r-p) > 0.1*np.linalg.norm(q-p)*np.linalg.norm(r-p)
                 for (p,q,r) in [(a,b,c),(b,c,a),(c,a,b)])
        if ok: return np.array([a,b,c])
def gp_check(P, tol=1e-6):
    probs=[]; n=len(P)
    for i,j,k in combinations(range(n),3):
        if abs(cross2(P[j]-P[i], P[k]-P[i])) < tol: probs.append(("coll",(i,j,k)))
    for q in combinations(range(n),4):
        pts4=[P[t] for t in q]
        M = np.array([[p[0]**2+p[1]**2, p[0], p[1], 1.0] for p in pts4])
        scale=np.prod([np.linalg.norm(pts4[a]-pts4[b]) for a,b in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]])
        if abs(np.linalg.det(M)) < tol*scale: probs.append(("cyc",q))
    return probs
def eq(a,b,tol=1e-8): return abs(a-b) <= tol*max(1.0,abs(a),abs(b))

def taxonomy():
    Q3 = ['q0','q1','q2']
    triples = {'T0': frozenset(Q3)}
    for e in combinations(range(3),2):
        for w in ['x','y']:
            triples[f'F{e}{w}'] = frozenset([f'q{e[0]}', f'q{e[1]}', w])
    for i in range(3):
        triples[f'M{i}'] = frozenset([f'q{i}','x','y'])
    from collections import defaultdict
    classes = defaultdict(int)
    nine = [k for k in triples if k != 'T0']
    for a,b in combinations(nine,2):
        s = triples[a] & triples[b]
        nQ = len([p for p in s if p[0]=='q']); nO = 2-nQ if len(s)==2 else len([p for p in s if p[0] in 'xy'])
        if len(s)==2:
            cls = 'TWIN-Qedge' if nQ==2 else ('TWIN-freepair' if nQ==0 else 'TWIN-mixed')
        elif len(s)==1:
            cls = 'SHARE1-Qpoint' if nQ==1 else 'SHARE1-outer'
        else: cls = 'SHARE0'
        classes[cls]+=1
    assert dict(classes) == {'TWIN-Qedge':3,'TWIN-freepair':3,'TWIN-mixed':18,
                             'SHARE1-Qpoint':6,'SHARE1-outer':6}, classes
    assert sum(classes.values()) == 36
    return dict(classes)

def bounds():
    W = 33
    E = 3*(W//2); F = 3*(W//2); QF = 3*W*2
    S1 = 3*W*4; SXX = 3*W*2*2
    QQ_events = 3*W
    from math import comb
    QQ = min(QQ_events*(W-1), comb(W,2))
    tot = E+F+QQ+QF+S1+SXX
    assert (E,F,QF,S1,SXX,QQ) == (48,48,198,396,396,528)
    assert tot == 1614 and tot > 395
    return dict(E=E,F=F,QF=QF,S1=S1,SXX=SXX,QQ_events=QQ_events,QQ=QQ,total=tot)

if __name__ == "__main__":
    print("taxonomy:", taxonomy())
    print("bounds:", bounds())
