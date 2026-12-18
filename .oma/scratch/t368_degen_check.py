# t368: numerical GP-degeneracy classification of ALL 106 polished coexistence
# roots (t367_all_roots.json) through the EXACT dictionary:
#   P(t)=((1-t^2)/(1+t^2), 2t/(1+t^2)); p0..p2=P(s0..s2);
#   p3=(p0+p1)+P(s3); p4=(p0+p2)+P(s4).
# Margins/classifier copied verbatim from t361_margin_census.py.
# Claim under test: every root maps to a GP-DEGENERATE configuration
# (coincide / collinear / concyclic), zero GP-valid.
import json, math, itertools, collections
def sub(p,q): return (p[0]-q[0], p[1]-q[1])
def dist(p,q): return math.dist(p,q)
def norm2(p): return p[0]*p[0]+p[1]*p[1]
def cross(p,q): return p[0]*q[1]-p[1]*q[0]
def circumcenter(a,b,c):
    d=2*(b[0]-a[0]); e=2*(b[1]-a[1]); f=norm2(b)-norm2(a)
    g=2*(c[0]-a[0]); h=2*(c[1]-a[1]); k=norm2(c)-norm2(a)
    den=d*h-g*e
    if abs(den)<1e-14: return None
    return ((f*h-k*e)/den, (d*k-g*f)/den)
def coll_margin(a,b,c):
    return abs(cross(sub(b,a),sub(c,a)))/(dist(a,b)*dist(b,c)*dist(c,a)+1e-300)
def concyc_margin(pts):
    best=0.0
    for skip in range(4):
        tri=[pts[k] for k in range(4) if k!=skip]
        if coll_margin(*tri)<1e-12: continue
        o=circumcenter(*tri)
        if o is None: continue
        r=dist(tri[0],o)
        if r<1e-12: continue
        dev=abs(dist(pts[skip],o)-r)/r
        if dev>best: best=dev
    return best
def gp_margins(X):
    cm=min(coll_margin(*t) for t in itertools.combinations(X,3))
    qm=min(concyc_margin(list(q)) for q in itertools.combinations(X,4))
    dmin=min(dist(p,q) for p,q in itertools.combinations(X,2))
    return cm,qm,dmin
def degenerate_classify(X, tol=1e-7):
    cm,qm,dmin=gp_margins(X); flags=[]
    if dmin<tol:
        i,j=min(itertools.combinations(range(5),2), key=lambda ij: dist(X[ij[0]],X[ij[1]]))
        flags.append(f"coincide({i},{j}) dmin={dmin:.1e}")
    if cm<tol:
        t=min(itertools.combinations(range(5),3), key=lambda t: coll_margin(X[t[0]],X[t[1]],X[t[2]]))
        flags.append(f"collinear{list(t)} cm={cm:.1e}")
    if qm<tol:
        for q in itertools.combinations(range(5),4):
            if concyc_margin([X[k] for k in q])<tol:
                flags.append(f"concyclic{list(q)} qm={qm:.1e}"); break
    return flags,(cm,qm,dmin)
def P(t): return ((1-t*t)/(1+t*t), 2*t/(1+t*t))
def to_points(x):
    s=[float(v) for v in x]
    p0,p1,p2=P(s[0]),P(s[1]),P(s[2])
    q3,q4=P(s[3]),P(s[4])
    p3=(p0[0]+p1[0]+q3[0], p0[1]+p1[1]+q3[1])
    p4=(p0[0]+p2[0]+q4[0], p0[1]+p2[1]+q4[1])
    return [p0,p1,p2,p3,p4]
roots=json.load(open('t367_all_roots.json'))
res=[]; hist=collections.Counter(); bylocus=collections.defaultdict(collections.Counter)
gpvalid=0
for r in roots:
    X=to_points(r['x'])
    flags,(cm,qm,dmin)=degenerate_classify(X)
    locus='+'.join(sorted(r['kills_zero'])) if r['kills_zero'] else ('near:'+','.join(sorted(r['kills_near'])) if r['kills_near'] else 'none')
    cls = flags[0].split(' ')[0] if flags else 'GP-VALID'
    if not flags: gpvalid+=1
    hist[cls]+=1; bylocus[locus][cls]+=1
    res.append({'x':r['x'],'resid':r['resid'],'locus':locus,'cls':cls,'flags':flags,
                'margins':[cm,qm,dmin]})
print('roots:',len(res),' GP-VALID:',gpvalid)
print('class hist:',dict(hist))
print('--- locus -> class table ---')
for loc in sorted(bylocus): print(f'{loc[:80]:82s} {dict(bylocus[loc])}')
# special: the {s0=s3} root and non-kill locus exemplars
for tag in ['s0-s3','s0s2+1','s0s4+1','s0s1+1+s3-s4']:
    ex=[r for r in res if r['locus']==tag or (tag=='s0s4+1' and r['locus']=='s0s4+1')]
    if ex: print('EXEMPLAR',tag,':',ex[0]['flags'], 'x=',[round(float(v),4) for v in ex[0]['x']])
json.dump({'n':len(res),'gp_valid':gpvalid,'hist':dict(hist),
           'by_locus':{k:dict(v) for k,v in bylocus.items()},'roots':res},
          open('t368_degen_result.json','w'),indent=1)
print('saved t368_degen_result.json')
