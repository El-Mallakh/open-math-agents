# t344 MIRROR-STEP PRECHECK (exact integer arithmetic, no floats)
# Claim A (trivial ring): o' = a + b - o is also a center of radius r through a,b.
# Claim B (algebraic core, denominator-cleared): with d = b-a, u = o-a, k = (c-a).d,
#   hypotheses  h1: 2(u.d) = d.d   (o equidistant a,b)
#               h2: 2((c-a).u) = |c-a|^2   (|c-o|^2 = |u|^2)
#   V := 2k*d - (d.d)*d - (d.d)*(c-a) + (d.d)*u   [= d^2 * (mirror(c) - o') where o' = a+b-o]
#   then |V|^2 = (d.d)^2 * |u|^2  as a POLYNOMIAL IDENTITY modulo h1,h2.
import itertools, random
from fractions import Fraction

def dot(p,q): return p[0]*q[0]+p[1]*q[1]
def sub(p,q): return (p[0]-q[0],p[1]-q[1])
def add(p,q): return (p[0]+q[0],p[1]+q[1])
def smul(s,p): return (s*p[0],s*p[1])

random.seed(344)
ok = 0
for trial in range(200):
    # integer points
    a = (random.randint(-9,9), random.randint(-9,9))
    b = (random.randint(-9,9), random.randint(-9,9))
    if a == b: continue
    d = sub(b,a); dd = dot(d,d)
    # o on perpendicular bisector: solve 2 u.d = dd with u = o-a integer? need dd even-ish;
    # use rational o via parametrization: u = (dd * n_perp_component)... easier: pick o as
    # a + (half of d) + t * perp(d), t rational.
    # perp bisector: points a + d/2 + t*(-d1,d1... ) -> perp(d) = (-d[1], d[0])
    perp = (-d[1], d[0])
    t = Fraction(random.randint(-20,20), random.choice([1,2,3,5]))
    u = [Fraction(dd,2)*0]  # placeholder
    # u must satisfy 2 u.d = dd:  u = d/2 *?  note (d/2).d = dd/2 -> 2*(d/2).d = 2dd ne dd.
    # solve: u = alpha*d + beta*perp; u.d = alpha*dd -> 2*alpha*dd = dd -> alpha = 1/2.
    u = (Fraction(1,2)*d[0] + t*perp[0], Fraction(1,2)*d[1] + t*perp[1])
    # c on circle center o radius^2=|u|^2: c = o + w, |w|^2 = |u|^2 -> pick integer w on
    # circle |w|^2 = |u|^2? |u|^2 rational... instead pick c-a freely and CHECK h2:
    # h2: 2((c-a).u) = |c-a|^2 -- that's forced only when |c-o|=|u|. Simpler: choose
    # c on the circle: c = a + R(w) ... just solve: need (c-a).u = |c-a|^2/2.
    # Parametrize: c-a = s*perp(u)... no. Take c-a = v with v.u = |v|^2/2:
    #   v = |u|^2/|u|^2... use v = u * lam + perp(u)*mu with |perp u|=|u|:
    #   v.u = lam|u|^2 ; |v|^2 = (lam^2+mu^2)|u|^2 -> need lam = (lam^2+mu^2)/2.
    # pick lam=mu=1? then 1 vs (2)/2=1 OK! lam=1,mu=1 works. lam=2,mu=? 2 = (4+mu^2)/2 -> mu^2=0 no.
    lam = Fraction(random.choice([1,1,1,-1,3]))  # lam=3: 3=(9+mu^2)/2 -> mu^2=-3 no -> only +/-1 valid... 
    # general solution: mu^2 = 2lam - lam^2 = lam(2-lam): lam in {0,1,2} integers, or rationals.
    lam = Fraction(random.randint(0,2))
    mu2 = lam*(2-lam)
    # mu = sqrt(mu2) rational only for mu2 in {0,1} -> lam in {0,1,2}: mu2 in {0,1}
    if mu2 == 0: mu = Fraction(0)
    elif mu2 == 1: mu = Fraction(random.choice([1,-1]))
    else: continue
    pu = (-u[1], u[0])
    v = (lam*u[0] + mu*pu[0], lam*u[1] + mu*pu[1])   # c - a
    w = v  # c - a ; check |c-o|^2 = |v - u|^2 =? |u|^2
    assert dot(sub(v,u),sub(v,u)) == dot(u,u), "h2 construction failed"
    ca = v; dd_ = dd; u2 = dot(u,u)
    k = dot(ca,u) if False else ca[0]*d[0]+ca[1]*d[1]  # k = (c-a).d
    h1 = 2*dot(u,d) == dd
    h2 = 2*dot(ca,u) == dot(ca,ca)
    assert h1 and h2
    V = add(add(add(smul(2*k,d), smul(-dd,d)), smul(-dd,ca)), smul(dd,u))
    lhs = dot(V,V); rhs = dd*dd*u2
    assert lhs == rhs, f"FAIL trial {trial}: {lhs} vs {rhs}"
    ok += 1
print(f"MIRROR CORE IDENTITY: {ok} exact-integer trials PASS (all asserts)")
