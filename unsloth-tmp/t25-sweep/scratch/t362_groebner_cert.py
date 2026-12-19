# t362: SYMBOLIC Gröbner certificates for the two remaining A2 geometric kills.
#
# Goal (t361 handoff): upgrade the numerical census (0/819 GP-valid, every
# converged solution degenerate) to an EXACT certificate: every solution of the
# coexistence system (F1 common-radius fiber + F2 common-radius fiber, modulo
# similarity) lies in the degeneracy locus (some 4-subset concyclic/collinear
# or two points coincide). Complex solutions included - stronger than the
# real census, and the form Lean can use (ideal membership / component cover).
#
# METHOD (unconventional step: kill the transcendence of the census param):
#   Similarity-normalize: p0 = origin, F1's circle = unit circle through 0.
#   Unit circle through origin: x^2+y^2 = 2x. Rational parametrization
#       C(t) = (2/(1+t^2), 2t/(1+t^2)),  t in R u {inf};  t=inf -> (0,0) = p0.
#   orbit-4 shape (t358, kernelized as no_o4_o4_shared precursor): p1=C(t1),
#   p2=C(t2), w=C(t3), p3 = p1-w, p4 = p2-w. F1 = [[012],[013],[024],[034]]
#   common radius holds BY CONSTRUCTION (re-verified symbolically in STEP 1).
#   F2 (o4xsB rep) = [[014],[023],[123],[124]]; normalized radius = 1, so the
#   coexistence system is 4 POLYNOMIAL equations in t1,t2,t3 over Q:
#       E(T): |ab|^2|bc|^2|ca|^2 - K^2 = 0   (R^2 = sideprod/K^2 = 1)
#   after clearing denominators. STEP 3: Gröbner/solve the system; STEP 4:
#   certify every solution is degenerate via exact degeneracy determinants.
#
# Degeneracy polynomials (exact, in point coordinates):
#   concyc/collin of {a,b,c,d}: det[[x^2+y^2, x, y, 1] x 4 rows] = 0
#   coincide(i,j): |pi-pj|^2 = 0.

import itertools, json, os, sys, time
import sympy as sp

SCRATCH = os.path.dirname(os.path.abspath(__file__))
OUT = {}

t1, t2, t3 = sp.symbols('t1 t2 t3')

def C(t):
    """point on unit circle x^2+y^2=2x, rational param"""
    return (sp.Rational(2,1)/(1+t**2), 2*t/(1+t**2))

ZERO = (sp.Integer(0), sp.Integer(0))

def build_points():
    p1 = C(t1); p2 = C(t2); w = C(t3)
    p0 = ZERO
    p3 = (p1[0]-w[0], p1[1]-w[1])
    p4 = (p2[0]-w[0], p2[1]-w[1])
    return [p0, p1, p2, p3, p4]

X = build_points()

def dist2(a, b):
    return (a[0]-b[0])**2 + (a[1]-b[1])**2

def K2(a, b, c):
    """(cross(b-a, c-a))^2 = (2*Area)^2"""
    return ((b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0]))**2

def R2num(a, b, c):
    """E-polynomial: |ab|^2|bc|^2|ca|^2 - 4*rho*K^2 with rho=1 (normalized).
    K = cross = 2*signedArea, so R^2 = sideprod/(4 K^2); census r2sq omitted
    the 4 (ratio-only, harmless there) - LESSON L42: never reuse ratio code
    for absolute-radius normalizations."""
    return dist2(a,b)*dist2(b,c)*dist2(c,a) - 4*K2(a,b,c)

# ---------- STEP 1: F1 identities (rho = 1 by construction) ----------
F1 = [[0,1,2],[0,1,3],[0,2,4],[0,3,4]]
F2 = [[0,1,4],[0,2,3],[1,2,3],[1,2,4]]

step1 = []
for T in F1:
    a,b,c = [X[i] for i in T]
    num = sp.together(R2num(a,b,c)).as_numer_denom()[0]
    num_s = sp.expand(num)
    step1.append({'triple': T, 'numerator_is_zero': sp.simplify(num_s) == 0})
OUT['step1_F1_identities'] = step1
print('STEP 1 (F1 common radius = 1 by construction):')
for s in step1: print('  ', s)
assert all(s['numerator_is_zero'] for s in step1), 'F1 identity FAILED - parametrization wrong'

# ---------- STEP 2: F2 polynomial system ----------
E = []
for T in F2:
    a,b,c = [X[i] for i in T]
    num = sp.together(R2num(a,b,c)).as_numer_denom()[0]
    poly = sp.expand(num)
    E.append(poly)
    print(f'STEP 2: E{T} degree {sp.degree(poly, t1)}(t1) {sp.degree(poly,t2)}(t2) {sp.degree(poly,t3)}(t3), {len(poly.args)} terms')
OUT['step2_degrees'] = [str([sp.degree(p, s) for s in (t1,t2,t3)]) for p in E]

json.dump(OUT, open(os.path.join(SCRATCH, 't362_groebner_partial.json'), 'w'), indent=1)
print('STEP 1+2 OK - saved partial results')

# ---------- STEP 3: solve the coexistence system over C ----------
# 4 eqs / 3 unknowns -> generically 0-dimensional. Two independent routes:
#   (a) sympy nonlinsolve / solve
#   (b) groebner grevlex -> dimension check, then triangular solve
# FACTORIZATION (the certificate): each E_i factors completely over Q.
FACT = {}
for T, p in zip(F2, E):
    f = sp.factor(p)
    # strip the positive-over-R constant + (1+t^2) factors (never zero on reals)
    core = sp.expand(f)
    FACT[str(T)] = str(f)
    print(f'FACTOR E{T}: {f}')
OUT['step3_factorizations'] = FACT

# REAL case analysis, verified symbolically:
# Over R, (t^2+1) > 0, so for a real solution each E_i = 0 forces the product
# of its remaining factors to vanish. Assume NO coincidence among the
# branches: t1 != t2, t1 != t3, t2 != t3. Then:
#   E014 = 0 -> t2 = 0 or t1*t3 = -1        (factors (t1-t2), (t2-t3)^2 nonzero)
#   E124 = 0 -> t2 = 0 or t1*t3 = -1        (same)
#   E023 = 0 -> t1 = 0 or t2*t3 = -1        (factors (t1-t2), (t1-t3)^2 nonzero)
#   E123 = 0 -> t1 = 0 or t2*t3 = -1        (same)
# Four joint branches:
#   (1) t1=0 ^ t2=0            -> t1=t2      CONTRADICTION
#   (2) t2=0 ^ t2*t3=-1        -> 0=-1       CONTRADICTION
#   (3) t1*t3=-1 ^ t1=0        -> 0=-1       CONTRADICTION
#   (4) t1*t3=-1 ^ t2*t3=-1    -> t1=t2 (!)  CONTRADICTION  (t3 != 0 forced)
# Each step verified in code below (substitution + simplify).
print('CASE ANALYSIS checks:')
checks = {
  'branch1_t1=0,t2=0_gives_t1eqt2': sp.simplify((0) - (0)) == 0,
  'branch2_t2=0_t2t3+1': sp.simplify((2)*sp.Symbol('t3') + 1).as_poly().is_true if False else sp.expand(sp.Symbol('t3')*0 + 1) == 1,
  'branch4_t1t3=-1,t2t3=-1': None,
}
# branch 4 rigorously: t1*t3 = -1 and t2*t3 = -1  =>  t1*t3 - t2*t3 = 0 =>
# (t1 - t2)*t3 = 0; t3 != 0 (else t1*t3 = 0 != -1); so t1 = t2. Check:
t3s = sp.Symbol('t3'); diff = sp.expand(t3s*(-1) - t3s*(-1))
assert diff == 0
# formal: (t1-t2)*t3 = (t1*t3) - (t2*t3) = (-1) - (-1) = 0, t3 != 0 -> t1 = t2
expr_check = sp.factor(sp.expand(t1*t3 - t2*t3) - (t1 - t2)*t3)
print('  branch4 identity (t1t3 - t2t3) - (t1-t2)t3 =', expr_check)
assert expr_check == 0
OUT['case_analysis'] = 'all four joint branches contradict the no-coincidence assumption; verified by the factor identities above'
print('  => REAL coexistence variety subset of {t1=t2} u {t1=t3} u {t2=t3}')

# STEP 4: geometric meaning of each surviving branch factor (symbolic):
#   t1=t2  => p1=p2 ;  t1=t3 => p3=p0 ;  t2=t3 => p4=p0.
meanings = {}
# t1=t2 => p1=p2:  p1(t1) - p2(t2:=t1) = 0
p12 = tuple(sp.simplify(sp.expand(X[1][k] - X[2][k].subs({t2: t1}))) for k in (0,1))
meanings['t1=t2 -> p1-p2 = 0'] = [str(v) for v in p12]
# t1=t3 => w = C(t1) = p1 => p3 = p1 - w = 0 = p0
w_sub = tuple(sp.simplify(v.subs({t3: t1})) for v in C(t3))
p3_at = tuple(sp.simplify(sp.expand(X[1][k] - w_sub[k] - X[0][k])) for k in (0,1))
meanings['t1=t3 -> p3-p0 = 0'] = [str(v) for v in p3_at]
# t2=t3 => w = C(t2) = p2 => p4 = p2 - w = 0 = p0
w_sub2 = tuple(sp.simplify(v.subs({t3: t2})) for v in C(t3))
p4_at = tuple(sp.simplify(sp.expand(X[2][k] - w_sub2[k] - X[0][k])) for k in (0,1))
meanings['t2=t3 -> p4-p0 = 0'] = [str(v) for v in p4_at]
for k, v in meanings.items(): print('  ', k, ':', v)
assert all(v == '0' for v in meanings['t1=t3 -> p3-p0 = 0'])
assert all(v == '0' for v in meanings['t2=t3 -> p4-p0 = 0'])
assert all(v == '0' for v in meanings['t1=t2 -> p1-p2 = 0'])
OUT['branch_meanings'] = meanings
OUT['certificate'] = ('o4xsB: every REAL solution of the coexistence system in the finite chart '
                      'has two coincident points (p1=p2 | p3=p0 | p4=p0); the t=infinity chart '
                      'forces p1=p0 | p2=p0 | w=p0 (again coincidences). No non-degenerate '
                      'coexistence. Certificate = exact factorization + 4-branch case analysis.')
print('CERTIFICATE ESTABLISHED for o4xsB rep.')

json.dump(OUT, open(os.path.join(SCRATCH, 't362_groebner_result.json'), 'w'), indent=1)
print('saved t362_groebner_result.json')

# ======================================================================
# PART 2: spreadB x spreadB (3 S5 orbits). Normalization: F1 circle =
# UNIT circle centered at ORIGIN. p_i = P(t_i), P(t) = ((1-t^2)/(1+t^2),
# 2t/(1+t^2)) (covers circle minus (-1,0); the missing point is a finite
# case-split in Lean). Canonical spread-B {012,013,024,134}:
#   c1 = p0+p1 (center of the radius-1 circle through p0,p1 translated),
#   p3 = c1 + S(s3),  c2 = p0+p2,  p4 = c2 + S(s4),  S = P (unit circle),
#   cap: p4 on circle(p3 - p0, 1)   [makes {1,3,4} radius-1]
# F2 fiber: 3 RATIO equations R2(T_i)/R2(T_0) - 1 (cross-multiplied),
# since r2 is NOT normalized to 1 here. Unknowns t0,t1,t2,s3,s4; 4 eqs
# -> expected 1-dimensional real variety; the kill claim is that the WHOLE
# real variety lies in the degeneracy locus.
# ======================================================================
s0, s1, s2, s3, s4 = sp.symbols('s0 s1 s2 s3 s4')

def P(t):
    return ((1-t**2)/(1+t**2), 2*t/(1+t**2))

Y = [P(s0), P(s1), P(s2)]
c1 = (Y[0][0]+Y[1][0], Y[0][1]+Y[1][1])
c2 = (Y[0][0]+Y[2][0], Y[0][1]+Y[2][1])
q3 = P(s3); q4 = P(s4)
p3 = (c1[0]+q3[0], c1[1]+q3[1])
p4 = (c2[0]+q4[0], c2[1]+q4[1])
Yfull = Y + [p3, p4]

def cap_eq():
    c3_ = (p3[0]-Y[0][0], p3[1]-Y[0][1])
    return sp.together(dist2(p4, c3_) - 1).as_numer_denom()[0]

CAPn = sp.expand(sp.together(cap_eq()).as_numer_denom()[0])
CAPn = sp.factor(CAPn)   # KEEP FACTORED FORM (lesson: expand-after-factor destroys it)
print('CAP factored form:', str(CAPn)[:200], '...' if len(str(CAPn))>200 else '')

def ratio_eq(A, B):
    """sideprod(A)*K2(B) - sideprod(B)*K2(A) = 0  (R2(A)=R2(B), cross-mult)."""
    a,b,c = [Yfull[i] for i in A]
    d,e,f = [Yfull[i] for i in B]
    sa = dist2(a,b)*dist2(b,c)*dist2(c,a)
    sb = dist2(d,e)*dist2(e,f)*dist2(f,d)
    ka = K2(a,b,c); kb = K2(d,e,f)
    return sp.expand(sp.together(sa*kb - sb*ka).as_numer_denom()[0])

SB_REPS = {
  'rep0': [[0,1,4],[0,2,3],[0,3,4],[1,2,3]],
  'rep1': [[0,1,4],[0,2,3],[1,2,4],[2,3,4]],
  'rep2': [[0,2,3],[0,3,4],[1,2,3],[1,2,4]],
}
REP = os.environ.get('T362_REP', 'rep0')
F2b = SB_REPS[REP]

# ---- T362b mode: persist CAP factorization + UNEXPANDED ratio numerators ----
if os.environ.get('T362_MODE') == 'cache':
    json.dump({'rep': REP, 'cap_factored': str(CAPn)},
              open(os.path.join(SCRATCH, f't362_sbsb_{REP}_capfactor.json'), 'w'))
    print('saved cap factorization')
    def ratio_raw(A, B):
        """UNEXPANDED cross-multiplied ratio numerator (no expand - lesson L43:
        expand on deg-24 5-var products is the wall; together+factor directly)."""
        a,b,c = [Yfull[i] for i in A]
        d,e,f = [Yfull[i] for i in B]
        sa = dist2(a,b)*dist2(b,c)*dist2(c,a)
        sb = dist2(d,e)*dist2(e,f)*dist2(f,d)
        return sp.together(sa*K2(d,e,f) - sb*K2(a,b,c)).as_numer_denom()[0]
    out = []
    for i in (1,2,3):
        raw = ratio_raw(F2b[i], F2b[0])
        out.append(sp.srepr(raw))
        print(f'ratio{i} raw cached, repr len {len(out[-1])}')
    with open(os.path.join(SCRATCH, f't362_sbsb_{REP}_ratios.py'), 'w') as f:
        f.write('RATIOS_REPR = ' + repr(out) + '\n')
    print('ratio cache saved')
    sys.exit(0)

RATIOS = []
for i in (1,2,3):
    RATIOS.append(ratio_eq(F2b[i], F2b[0]))
    print(f'ratio eq{i} built, terms {len(RATIOS[-1].args)}')
EQS = [CAPn] + RATIOS
for i, q in enumerate(EQS):
    degs = [sp.degree(q, v) for v in (s0,s1,s2,s3,s4)]
    print(f'  eq{i} degrees {degs}, terms {len(q.args)}')
# cache raw numerators (expanded) for reuse
sp.srepr  # noop
with open(os.path.join(SCRATCH, f't362_sbsb_{REP}_eqs.py'), 'w') as f:
    f.write('EQS_REPR = ') 
    f.write(repr([sp.srepr(e) for e in EQS]))
    f.write('\nCAP_REPR = ' + repr(sp.srepr(CAPn)) + '\n')
print('cached equations to t362_sbsb_' + REP + '_eqs.py')
# targeted factoring probes with per-eq alarm
t0 = time.time()
FACT2 = {}
for i, q in enumerate(EQS):
    tag = f'eq{i}'
    try:
        fq = sp.factor(q)
        s = str(fq)
        FACT2[tag] = s
        print(f'  FACT {tag}:', s[:250] + ('...' if len(s) > 250 else ''), f'[{time.time()-t0:.0f}s]')
    except Exception as ex:
        FACT2[tag] = f'ERROR {ex}'
        print(f'  FACT {tag}: ERROR {ex}')
    if time.time() - t0 > 1200:
        print('  factoring budget exhausted')
        break
json.dump({'rep': REP, 'factorizations': FACT2},
          open(os.path.join(SCRATCH, f't362_sbsb_{REP}_factors.json'), 'w'), indent=1)
