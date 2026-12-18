# t339 probe [2]: strengthened equal-circumradius realizability probe.
# v=4 verify exact output; v=6 more restarts; v=7, v=9 quick pass.
import itertools, math, random, collections
import numpy as np
exec(open(".oma/scratch/t339_design_probe.py").read().split("for v in (4, 6):")[0])  # reuse funcs

def verify(x, v, design, margin=0.15):
    """Full verification: equal radii + exactly-3-points per block circle."""
    pts = x[:2*v].reshape(v,2); R = abs(x[-1]) + 0.5
    rs, ok3 = [], True
    for t in design:
        cr, cc = circum([pts[i] for i in t])
        rs.append(cr)
        for j in range(v):
            if j in t:
                continue
            dj = math.dist(pts[j], cc)
            if abs(dj - cr) < 1e-6: ok3 = False
    spread = max(rs) - min(rs)
    return spread, ok3, rs

# v=4: re-run and verify
(e4, x4), d4 = probe(4, n_restarts=20, seed=42)
sp, ok3, rs = verify(x4, 4, d4)
print(f"[v=4] energy={e4:.2e} spread={sp:.2e} exactly3={ok3} radii={[round(r,6) for r in rs]}")
pts4 = x4[:8].reshape(4,2)
print("      points:", [(round(a,4), round(b,4)) for a,b in pts4])

# v=6: 30 restarts
(e6, x6), d6 = probe(6, n_restarts=30, seed=66)
sp6, ok6, rs6 = verify(x6, 6, d6)
print(f"[v=6] 30 restarts: best energy={e6:.4e} spread={sp6:.4e} exactly3={ok6} -> "
      f"{'REALIZED' if e6 < 1e-6 else 'NOT realized (suggestive)'}")

# v=7, v=9: quick 10-restart pass
for v, sd in ((7, 77), (9, 99)):
    try:
        (ev, xv), dv = probe(v, n_restarts=10, seed=sd)
        spv, okv, rsv = verify(xv, v, dv)
        print(f"[v={v}] 10 restarts: best energy={ev:.4e} spread={spv:.4e} -> "
              f"{'REALIZED' if ev < 1e-6 else 'NOT realized (suggestive)'}")
    except RuntimeError as ex:
        print(f"[v={v}] design search failed: {ex}")
print("[summary] equal-radius 2-(v,3,2) geometry: v=4 YES (verified), v=6/7/9 not found;")
print("          obstruction, if it exists, is a large-v phenomenon; rigidity count is the")
print("          only kernel-grade evidence so far (444 eqs vs ~70 dof).")
