# t370: generate the Lean slice-kill section, append before `end OMA.Geo827`.
# Identity: Q8(s0,s1,s2,s3,s1) = (s3-s2)*(s1-s2)*(s1^2+1)^2*(s0*s2+1)  [exact].
import pickle, sympy as sp
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
Q = pickle.load(open('t367_qs.pkl','rb'))
Q8 = sp.Poly(sp.expand(Q['Q8']), s0,s1,s2,s3,s4)
slice_r = sp.Poly(sp.expand(Q['Q8'].subs(s4,s1)), s0,s1,s2,s3)
assert sp.expand(slice_r.as_expr() - (s3-s2)*(s1-s2)*(s1**2+1)**2*(s0*s2+1)).is_zero
def lean_poly(poly, varnames):
    terms = []
    for mono, coef in poly.as_dict().items():
        if coef == 0: continue
        parts = ['(' + str(coef) + ' : \u211d)']
        for v, e in zip(varnames, mono):
            if e: parts.append(v if e == 1 else v + '^' + str(e))
        terms.append('*'.join(parts))
    return ' + '.join(terms) if terms else '0'
full_lean   = lean_poly(Q8, ['(s 0)','(s 1)','(s 2)','(s 3)','(s 4)'])
slice_abcd  = lean_poly(slice_r, ['a','b','c','d'])
slice_svars = lean_poly(slice_r, ['(s 0)','(s 1)','(s 2)','(s 3)'])
B = '\u00b7'; V = '\u2228'; NE = '\u2260'; ARR = '\u2192'
section = (
"\n/-- Q8 (the N2 residual factor, t367) evaluated at parameters s - expanded form. -/\n"
"def Q8at (s : Fin 5 " + ARR + " \u211d) : \u211d := " + full_lean + "\n"
"\n/-- SLICE IDENTITY (exact, ring): Q8 with s4 := s1 factors as\n"
"    (s3-s2)*(s1-s2)*(s1^2+1)^2*(s0*s2+1). Over R the squared factor never\n"
"    vanishes, so Q8=0 on the slice {s1=s4} forces s3=s2 (T1: p3=p4) OR s1=s2\n"
"    (p1=p2) OR s0*s2=-1 (concyclic {0,1,2,4}) - the t369 GAP is closed by Q8 alone. -/\n"
"theorem slice_Q8_id (a b c d : \u211d) :\n"
"    " + slice_abcd + " = (d - c)*(b - c)*(b^2 + 1)^2*(a*c + 1) := by ring\n"
"\n/-- SLICE KILL: on the slice {s1=s4}, Q8=0 alone forces an exact degeneracy\n"
"(M/Q13/Q14 not needed). Closes the t369 gap; the full system implies Q8=0. -/\n"
"theorem slice_kill (s : Fin 5 " + ARR + " \u211d) (h14 : s 4 = s 1) (hQ : Q8at s = 0) :\n"
"    p3 s = p4 s " + V + " p1 s = p2 s " + V + " concyclic4 (p0 s) (p1 s) (p2 s) (p4 s) := by\n"
"  have hQ0 : (s 3 - s 2) * (s 1 - s 2) * ((s 1)^2 + 1)^2 * ((s 0)*(s 2) + 1) = 0 := by\n"
"    have e : Q8at s = " + slice_svars + " := by\n"
"      simp only [Q8at]; rw [h14]; ring\n"
"    rw [e] at hQ\n"
"    rwa [slice_Q8_id (s 0) (s 1) (s 2) (s 3)] at hQ\n"
"  have hne : ((s 1)^2 + 1)^2 " + NE + " 0 := ne_of_gt (by positivity)\n"
"  rcases mul_eq_zero.mp hQ0 with hA | hW\n"
"  " + B + " rcases mul_eq_zero.mp hA with hB | hZ\n"
"    " + B + " rcases mul_eq_zero.mp hB with hX | hY\n"
"      " + B + " exact Or.inl (coincide_p3_p4_T1 s h14 (by linarith))\n"
"      " + B + " exact Or.inr (Or.inl (coincide_12 s (by linarith)))\n"
"    " + B + " exfalso; exact hne hZ\n"
"  " + B + " exact Or.inr (Or.inr (concyclic_0124 s hW))\n"
)
txt = open('t369_geom.lean').read()
marker = 'end OMA.Geo827'
assert marker in txt
open('t369_geom.lean','w').write(txt.replace(marker, section + '\n' + marker))
print('appended. Q8 full terms:', len(Q8.as_dict()), '| slice terms:', len(slice_r.as_dict()),
      '| full_lean len:', len(full_lean), '| slice len:', len(slice_abcd))
