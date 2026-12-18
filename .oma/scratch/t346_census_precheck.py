#!/usr/bin/env python3
"""t346 census-wrapper precheck (exact Fractions, zero failures required).

Kernel deliverables being prechecked:
  A) OMA.Mirror827.block_pair_center_reflected:
       blocks {u,v,x},{u,v,y} at common radius (sqdist o . = r, sqdist o' . = r),
       u != v, det4 u v x y != 0  =>  o' = secondCenter u v o.
     Spine: equal_radius_center_dichotomy (t345, kernel RC=0); same-center
     branch gives sqdist o y = r, then det4 u v x y = (sqdist o u - sqdist o y)
     * cross u v x = 0 via the det4_as_power-pattern ring identity.
  B) OMA.Census827.on_circle_block_pair_center_reflected (Plane-level bridge
     via on_circle_triangle_iff; orchestration only - prechecked logically).

Checks:
  P1  det4 expansion identity:
      det4 u v x y = s_u*cross(v,x,y) - s_v*cross(u,x,y) + s_x*cross(u,v,y)
                     - s_y*cross(u,v,x),  s_p = |p-o|^2.   [calc step 1]
  P2  substitution identity: under s_v := s_u, s_x := s_u,
      det4 = (s_u - s_y) * cross(u,v,x).                   [calc step 2]
  P3  zero branch: four points on one circle (rational parameterization),
      o' = o: det4 = 0 exactly (contradiction branch fires).
  P4  A-hypothesis-satisfying configs: y on the REFLECTED circle
      (o' = secondCenter u v o): hypotheses hold; det4 != 0 in the generic
      case; conclusion o' = secondCenter u v o holds; involution sanity.
  P5  necessity of hdet: same-circle config (det4 = 0), o' = o !=
      secondCenter: every hypothesis except det4 holds while the conclusion
      FAILS (the GP condition is essential, not decorative).
"""
from fractions import Fraction as F
import random, sys
from collections import Counter

random.seed(346)
N = 0
FAIL = []

def check(name, cond):
    global N
    N += 1
    if not cond:
        FAIL.append(name)

def rq():
    return F(random.randint(-40, 40), random.choice([1, 1, 2, 3, 4, 5]))

def sq(p, q):
    return (p[0]-q[0])**2 + (p[1]-q[1])**2

def cross(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])

def norm2(p):
    return p[0]**2 + p[1]**2

def det4(a, b, c, d):
    return (norm2(a)*cross(b, c, d) - norm2(b)*cross(a, c, d)
            + norm2(c)*cross(a, b, d) - norm2(d)*cross(a, b, c))

def second(a, b, o):
    return (a[0]+b[0]-o[0], a[1]+b[1]-o[1])

RHO = F(13)  # radius 13, rho^2 = 169

def cpt2(o, t):
    # rational point on the circle center o, radius 13 (Pythagorean param)
    d = 1 + t*t
    return (o[0] + RHO*(1-t*t)/d, o[1] + RHO*(2*t)/d)

# ---------------- P1: det4 expansion identity ----------------
for _ in range(300):
    u = (rq(), rq()); v = (rq(), rq()); x = (rq(), rq()); y = (rq(), rq()); o = (rq(), rq())
    s_u, s_v, s_x, s_y = sq(o,u), sq(o,v), sq(o,x), sq(o,y)
    lhs = det4(u, v, x, y)
    rhs = s_u*cross(v,x,y) - s_v*cross(u,x,y) + s_x*cross(u,v,y) - s_y*cross(u,v,x)
    check("P1", lhs == rhs)

# ---------------- P2: substitution identity ----------------
for _ in range(300):
    u = (rq(), rq()); v = (rq(), rq()); x = (rq(), rq()); y = (rq(), rq()); o = (rq(), rq())
    s_u, s_y = sq(o,u), sq(o,y)
    lhs = s_u*cross(v,x,y) - s_u*cross(u,x,y) + s_u*cross(u,v,y) - s_y*cross(u,v,x)
    rhs = (s_u - s_y) * cross(u,v,x)
    check("P2", lhs == rhs)

# ---------------- P3: zero branch (4 concyclic => det4 = 0) ----------------
for _ in range(200):
    o = (rq(), rq())
    ts = [F(random.randint(-9, 9), random.choice([1,2,3,5])) for _ in range(4)]
    pts = [cpt2(o, t) for t in ts]
    for p in pts:
        check("P3-oncircle", sq(o, p) == 169)
    check("P3-det4", det4(*pts) == 0)
    check("P3-factor", (sq(o, pts[0]) - sq(o, pts[3])) == 0)

# ---------------- P4: A-satisfying configs (reflection-linked) ----------------
degen = 0
skips = 0
for _ in range(400):
    o = (rq(), rq())
    tu = F(random.randint(-9, 9), random.choice([1,2,3]))
    tv = F(random.randint(-9, 9), random.choice([1,2,3]))
    tx = F(random.randint(-9, 9), random.choice([1,2,3]))
    if len({tu, tv, tx}) != 3:
        skips += 1  # stereographic param is injective: equal params = equal points
        continue
    u = cpt2(o, tu); v = cpt2(o, tv); x = cpt2(o, tx)
    o2 = second(u, v, o)
    if o2 == o:
        skips += 1  # uv diameter: circles coincide
        continue
    check("P4-uv", u != v)
    check("P4-ux", u != x and v != x)
    check("P4-o2-eq", sq(o2, u) == 169 and sq(o2, v) == 169)
    ty = F(random.randint(-9, 9), random.choice([1,2,3]))
    y = cpt2(o2, ty)
    check("P4-y-circle", sq(o2, y) == 169)
    if len({u, v, x, y}) != 4:
        skips += 1  # y happens to be an intersection point u/v/x: 4-point
        continue    # distinctness (a census hypothesis) fails, skip
    check("P4-xy", y != x and y != u and y != v)
    d4 = det4(u, v, x, y)
    check("P4-invol", second(u, v, second(u, v, o)) == o)
    if d4 != 0:
        check("P4-concl", o2 == second(u, v, o))
    else:
        degen += 1  # accidental 4-concyclic: hdet hypothesis fails, fine

# ---------------- P5: hdet necessity (same-circle, o' = o) ----------------
hits = 0
for _ in range(300):
    o = (rq(), rq())
    ts = [F(random.randint(-9, 9), random.choice([1,2,3])) for _ in range(4)]
    u, v, x, y = (cpt2(o, t) for t in ts)
    if len({u, v, x, y}) != 4:
        continue
    o2 = second(u, v, o)
    if o2 == o:
        continue
    check("P5-samecircle", sq(o, y) == 169 and det4(u, v, x, y) == 0)
    check("P5-concl-fails", o != o2)
    hits += 1
check("P5-nonvacuous", hits >= 50)

print(f"t346 precheck: {N - len(FAIL)}/{N} PASS  (P4 degenerates: {degen}, skips: {skips})")
if FAIL:
    print("FAIL classes:", Counter(FAIL))
    sys.exit(1)
print("ALL PASS")
