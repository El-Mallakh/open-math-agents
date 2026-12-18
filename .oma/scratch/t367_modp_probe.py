# t367: mod-p Groebner probes of I=<Q13,Q8,Q14> - dimension/shape structure over F_p.
import sympy as sp, pickle, time, json
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
SYMS=[s0,s1,s2,s3,s4]
Q=pickle.load(open('t367_qs.pkl','rb'))
qs=[sp.Poly(Q['Q13'],*SYMS),sp.Poly(Q['Q8'],*SYMS),sp.Poly(Q['Q14'],*SYMS)]
res={}
for p in (101, 10007, 1000003):
    Fs=[sp.Poly(Q[n],*SYMS,domain=sp.FF(p)) for n in ('Q13','Q8','Q14')]
    t0=time.time()
    try:
        G=sp.groebner(Fs, order='grevlex')
        degs=sorted([sp.Poly(g.lhs,*SYMS,domain=sp.FF(p)).total_degree() for g in G])
        res[p]={'nsol_guess':None,'basis_degrees':degs,'size':len(G),'secs':round(time.time()-t0,1)}
        print(f'p={p}: basis size {len(G)}, lead degs {degs[:12]}, {res[p]["secs"]}s', flush=True)
    except Exception as e:
        res[p]={'error':str(e)[:200],'secs':round(time.time()-t0,1)}
        print(f'p={p}: FAIL {type(e).__name__} {str(e)[:120]}', flush=True)
json.dump(res,open('t367_modp_probe.json','w'),indent=1)
print('DONE', flush=True)
