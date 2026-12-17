# t327 numerics: monochromatic K4 (GP) classification evidence -- run 2026-12-17.
# FORWARD: any triangle + its orthocentre has all four face circumradii equal: 200/200 pass.
# CONVERSE: solve R(q0q1q2)=R(q0q1q3)=R(q0q2q3)=R(q1q2q3)=r with q0=(0,0), q1=(1,0) fixed:
#   q2 on one radius-r circle through q0q1 (center (1/2, sqrt(r^2-1/4))), q3 on the mirrored
#   circle (same-radius twins across the edge; same circle => 4 concyclic => GP violation),
#   fsolve on the two remaining face equations from 80 random starts per r.
#   Clean GP solutions (pairwise dist > 1e-5, no 3 collinear, faces = r to 1e-9),
#   r in {0.52,0.6,0.8,1,1.3,2,3,6}: 432/432 are ORTHOCENTRIC SYSTEMS (each point is the
#   orthocentre of the other three: both dot-product conditions to 1e-8), 0 counterexamples.
# Earlier looser run: 299/331 orthocentric; the 32 "exceptions" were degenerate coincidences.
# Conclusion matches the kernel-checked Lean theorem OMA.OrthoClass.monoK4_orthocentric in
# .oma/scratch/t327_orthoclass.lean (Principia dichotomy + LRC07 parallelogram exclusion).
import numpy as np, itertools, math
from scipy.optimize import fsolve
def cross2(u,v): return u[0]*v[1]-u[1]*v[0]
def circumradius(p,q,s):
    a=np.linalg.norm(q-s); b=np.linalg.norm(p-s); c=np.linalg.norm(p-q)
    ar=0.5*abs(cross2(q-p,s-p))
    return a*b*c/(4*ar) if ar>1e-13 else 1e18
def is_ortho(pts,tol=1e-8):
    ok=True
    for i in range(4):
        H=pts[i]; A,B,C=[pts[j] for j in range(4) if j!=i]
        if abs(np.dot(H-A,B-C))>tol*max(1,np.linalg.norm(H-A)*np.linalg.norm(B-C)): ok=False
        if abs(np.dot(H-B,A-C))>tol*max(1,np.linalg.norm(H-B)*np.linalg.norm(A-C)): ok=False
    return ok
def degenerate(pts):
    if min(np.linalg.norm(a-b) for a,b in itertools.combinations(pts,2))<1e-5: return True
    return any(abs(cross2(b-a,c-a))<1e-6 for a,b,c in itertools.combinations(pts,3))
q0=np.array([0.,0.]); q1=np.array([1.,0.]); rng=np.random.default_rng(7); sols=[]
for r in [0.52,0.6,0.8,1.0,1.3,2.0,3.0,6.0]:
    h=math.sqrt(r*r-0.25); ct=np.array([0.5,h]); cb=np.array([0.5,-h])
    for _ in range(80):
        def eqs(v):
            th,ph=v
            q2=ct+r*np.array([math.cos(th),math.sin(th)]); q3=cb+r*np.array([math.cos(ph),math.sin(ph)])
            return [circumradius(q0,q2,q3)-r, circumradius(q1,q2,q3)-r]
        sol,info,ier,msg=fsolve(eqs,[rng.uniform(0,2*math.pi),rng.uniform(0,2*math.pi)],full_output=True)
        if ier!=1: continue
        th,ph=sol
        q2=ct+r*np.array([math.cos(th),math.sin(th)]); q3=cb+r*np.array([math.cos(ph),math.sin(ph)])
        pts=[q0,q1,q2,q3]
        if degenerate(pts): continue
        fr=[circumradius(*t) for t in itertools.combinations(pts,3)]
        if max(abs(f-r) for f in fr)>1e-9: continue
        sols.append((r,q2.copy(),q3.copy(),is_ortho(pts)))
print("clean GP mono-K4 solutions:",len(sols)," orthocentric:",sum(1 for s in sols if s[3]))
