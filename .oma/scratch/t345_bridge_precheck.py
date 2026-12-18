# t345 precheck: BLOCK-LEVEL REFLECTION-PAIRING BRIDGE - exact Fraction trials.
# Verifies every polynomial identity used in t345_bridge.lean BEFORE kernel work:
#  P1: h1 (2((o-u).d) = dd)  ==  (|o-u|^2 - r) - (|o-v|^2 - r)   [linear_combination huo - hvo]
#  P2: 2((o-p).d) = 0        ==  h1 - h1'                        [linear_combination h1 - h2]
#  P3: 2(e.d) = 0            ==  h1 + h2 - 2*(dd - dd)           [linear_combination h1 + h2]
#  P4: 2(e.w) = 0            ==  2hA - 2hB - h1 + h2             [linear_combination 2*huo-2*huo'-h1+h2]
#  P5a: cross(e,w)*d1 = w2*(e.d) - e2*(w.d)                      [hc1 identity]
#  P5b: cross(e,w)*d2 = e1*(w.d) - w1*(e.d)                      [hc2 identity]
#  P6: Lagrange (e.w)^2 + cross^2 = |e|^2 |w|^2
#  P7: (2c)^2 * dd = (2c d1)^2 + (2c d2)^2
#  P8: geometric dichotomy: constructed configs (a = d/2 + h*Jd, b = d/2 +/- h*Jd)
#      satisfy all four equidistance hypotheses and the conclusion
#      p = o OR p = secondCenter u v o; near-miss (h' = h+1) breaks the hypotheses.
import random
from fractions import Fraction as F

random.seed(345)
fails = 0; trials = 0

def rz(lo=-30, hi=30):
    return F(random.randint(lo, hi), random.choice([1,2,3,7]))

def chk(name, expr):
    global fails, trials
    trials += 1
    if expr != 0:
        fails += 1
        print(f"FAIL {name}: {expr}")

for it in range(120):
    u1,u2,v1,v2,o1,o2,p1,p2 = (rz() for _ in range(8))
    r = rz()
    d1,d2 = v1-u1, v2-u2
    a1,a2 = o1-u1, o2-u2
    b1,b2 = p1-u1, p2-u2
    dd = d1*d1 + d2*d2
    e1 = 2*(a1*d1 + a2*d2) - dd
    e1b = ((o1-u1)**2+(o2-u2)**2 - r) - ((o1-v1)**2+(o2-v2)**2 - r)
    chk("P1", e1 - e1b)
    w1,w2 = o1-p1, o2-p2
    e2 = 2*(w1*d1 + w2*d2)
    e2b = (2*(a1*d1+a2*d2) - dd) - (2*(b1*d1+b2*d2) - dd)
    chk("P2", e2 - e2b)
    e_1,e_2 = o1+p1-u1-v1, o2+p2-u2-v2
    e3 = 2*(e_1*d1 + e_2*d2)
    e3b = (2*(a1*d1+a2*d2) - dd) + (2*(b1*d1+b2*d2) - dd) - 2*(dd - dd)
    chk("P3", e3 - e3b)
    e4 = 2*(e_1*w1 + e_2*w2)
    e4b = 2*((o1-u1)**2+(o2-u2)**2 - r) - 2*((p1-u1)**2+(p2-u2)**2 - r) \
          - (2*(a1*d1+a2*d2) - dd) + (2*(b1*d1+b2*d2) - dd)
    chk("P4", e4 - e4b)
    cr = e_1*w2 - e_2*w1
    e5a = cr*d1 - (w2*(e_1*d1+e_2*d2) - e_2*(w1*d1+w2*d2))
    chk("P5a", e5a)
    e5b = cr*d2 - (e_1*(w1*d1+w2*d2) - w1*(e_1*d1+e_2*d2))
    chk("P5b", e5b)
    e6 = (e_1*w1+e_2*w2)**2 + cr**2 - (e_1**2+e_2**2)*(w1**2+w2**2)
    chk("P6", e6)
    e7 = (2*cr)**2*dd - (2*cr*d1)**2 - (2*cr*d2)**2
    chk("P7", e7)

# P8: geometric dichotomy - construct valid configs, verify conclusion; verify near-miss fails hypotheses
for it in range(120):
    u1,u2 = rz(), rz()
    d1,d2 = rz(-9,9), rz(-9,9)
    if d1 == 0 and d2 == 0: continue
    dd = d1*d1+d2*d2
    h = F(random.randint(-20,20), random.choice([1,3,5]))
    v1,v2 = u1+d1, u2+d2
    # a = d/2 + h*J(d), J(d) = (-d2, d1);  b = d/2 + h2*J(d), h2 = +/- h (same radius)
    for h2 in (h, -h):
        a1,a2 = d1/2 - h*d2, d2/2 + h*d1
        b1,b2 = d1/2 - h2*d2, d2/2 + h2*d1
        o1,o2 = u1+a1, u2+a2
        p1,p2 = u1+b1, u2+b2
        r = a1*a1 + a2*a2
        # hypotheses: sqdist o u = sqdist o v = r ; sqdist p u = sqdist p v = r
        assert (o1-u1)**2+(o2-u2)**2 == r
        assert (o1-v1)**2+(o2-v2)**2 == r, (it, h, h2)
        assert (p1-u1)**2+(p2-u2)**2 == r
        assert (p1-v1)**2+(p2-v2)**2 == r
        # conclusion: p = o  OR  p = secondCenter u v o = (u1+v1-o1, u2+v2-o2)
        concl = (p1==o1 and p2==o2) or (p1==u1+v1-o1 and p2==u2+v2-o2)
        trials += 1
        if not concl:
            fails += 1; print("FAIL P8-concl", it, h, h2)
    # near-miss: h2 = h + 1 => different radius: the second-circle hypotheses must FAIL
    h2 = h + 1
    b1,b2 = d1/2 - h2*d2, d2/2 + h2*d1
    p1,p2 = u1+b1, u2+b2
    a1,a2 = d1/2 - h*d2, d2/2 + h*d1
    r = a1*a1 + a2*a2
    o1,o2 = u1+a1, u2+a2
    ok_hyp = ((o1-u1)**2+(o2-u2)**2 == r and (o1-v1)**2+(o2-v2)**2 == r
              and (p1-u1)**2+(p2-u2)**2 == r and (p1-v1)**2+(p2-v2)**2 == r)
    concl = (p1==o1 and p2==o2) or (p1==u1+v1-o1 and p2==u2+v2-o2)
    trials += 1
    if ok_hyp and concl:  # would be a counterexample only if hypotheses held with wrong conclusion
        fails += 1; print("FAIL P8-nearmiss", it)
    if ok_hyp and not concl:
        fails += 1; print("FAIL P8-nearmiss2", it)

print(f"trials={trials} fails={fails}")
print("ALL_ASSERTS_PASS" if fails==0 else "FAILURES PRESENT")
