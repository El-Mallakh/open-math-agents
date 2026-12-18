# t372: generate Geo827 extension: Mat def + 3 slice identities + 3 slice kills.
# Exact-verify every identity in sympy BEFORE generating (L60).
import pickle, json, sympy as sp
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
Q = pickle.load(open('t367_qs.pkl','rb'))
M = sp.sympify(json.load(open('t367_cap_M.json'))['M'])
def lean_poly(poly_expr, gens, outnames):
    Ps = sp.Poly(sp.expand(poly_expr), *gens)
    terms = []
    for mono, coef in Ps.as_dict().items():
        if coef == 0: continue
        parts = ['(' + str(coef) + ' : ℝ)']
        for v, e in zip(outnames, mono):
            if e: parts.append(v if e == 1 else v + '^' + str(e))
        terms.append('*'.join(parts))
    return ' + '.join(terms) if terms else '0'

    return ' + '.join(terms) if terms else '0'
# --- slice polynomials + identities (verify exact) ---
Q8 = Q['Q8']
Q8_23 = sp.expand(Q8.subs(s3, s2))           # {s2=s3}: vars s0,s1,s2,s4
RHS23 = (s4-s1)**2 * (s0*s4+1) * (s2**2+1)**2
assert sp.expand(Q8_23 - RHS23).is_zero, 'Q8_23 identity FAILS'
M_34 = sp.expand(M.subs(s4, s3))             # {s3=s4}: vars s0,s1,s2,s3
RHS34 = (s0-s1)*(s1-s2)*(s0*s2+1)*(s3**2+1)**2
assert sp.expand(M_34 - RHS34).is_zero, 'M_34 identity FAILS'
M_03 = sp.expand(M.subs(s3, s0))             # {s0=s3}: vars s0,s1,s2,s4
RHS03 = -((s1-s2)*(s1-s4)*(s2*s4+1)*(s0**2+1)**2)
assert sp.expand(M_03 - RHS03).is_zero, 'M_03 identity FAILS'
print('all three slice identities exact')
# --- Lean generation ---
V = ['(s 0)','(s 1)','(s 2)','(s 3)','(s 4)']
mat_lean = lean_poly(M, [s0,s1,s2,s3,s4], V)
# (a,b,c,d)-form identities:
q823_abcd = lean_poly(Q8_23, [s0,s1,s2,s4], ['a','b','c','d'])       # vars order s0,s1,s2,s4
m34_abcd  = lean_poly(M_34,  [s0,s1,s2,s3], ['a','b','c','d'])       # vars order s0,s1,s2,s3
m03_abcd  = lean_poly(M_03,  [s0,s1,s2,s4], ['a','b','c','d'])       # vars order s0,s1,s2,s4
# s-form for the e steps:
q823_s = lean_poly(Q8_23, [s0,s1,s2,s4], ['(s 0)','(s 1)','(s 2)','(s 4)'])
m34_s  = lean_poly(M_34,  [s0,s1,s2,s3], ['(s 0)','(s 1)','(s 2)','(s 3)'])
m03_s  = lean_poly(M_03,  [s0,s1,s2,s4], ['(s 0)','(s 1)','(s 2)','(s 4)'])
B='\u00b7'; Vee='\u2228'; NE='\u2260'; AR='\u2192'
sec = (
"\n/-- M (the cap factor, t367) evaluated at parameters s - expanded form. -/\n"
"def Mat (s : Fin 5 " + AR + " \u211d) : \u211d := " + mat_lean + "\n"
"\n/-- SLICE IDENTITY {s2=s3}: Q8(a,b,c,c,d) = (d-b)^2*(a*d+1)*(c^2+1)^2 (ring). -/\n"
"theorem slice_Q823_id (a b c d : \u211d) :\n"
"    " + q823_abcd + " = (d - b)^2 * (a*d + 1) * (c^2 + 1)^2 := by ring\n"
"\n/-- SLICE IDENTITY {s3=s4}: M(a,b,c,d,d) = (a-b)*(b-c)*(a*c+1)*(d^2+1)^2 (ring). -/\n"
"theorem slice_M34_id (a b c d : \u211d) :\n"
"    " + m34_abcd + " = (a - b)*(b - c)*(a*c + 1)*(d^2 + 1)^2 := by ring\n"
"\n/-- SLICE IDENTITY {s0=s3}: M(a,b,c,a,d) = -((b-c)*(b-d)*(c*d+1)*(a^2+1)^2) (ring). -/\n"
"theorem slice_M03_id (a b c d : \u211d) :\n"
"    " + m03_abcd + " = -((b - c)*(b - d)*(c*d + 1)*(a^2 + 1)^2) := by ring\n"
"\n/-- SLICE KILL {s2=s3}: Q8=0 forces T1 (p3=p4) or p2=p4. Closes lagging\n"
"    K-factor s2-s3 (t371 ledger). -/\n"
"theorem slice23_kill (s : Fin 5 " + AR + " \u211d) (h23 : s 2 = s 3) (hQ : Q8at s = 0) :\n"
"    p3 s = p4 s " + Vee + " p2 s = p4 s := by\n"
"  have hQ0 : (s 4 - s 1)^2 * ((s 0)*(s 4) + 1) * ((s 2)^2 + 1)^2 = 0 := by\n"
"    have e : Q8at s = " + q823_s + " := by\n"
"      simp only [Q8at]; rw [h23]; ring\n"
"    rw [e] at hQ\n"
"    rwa [slice_Q823_id (s 0) (s 1) (s 2) (s 4)] at hQ\n"
"  have hne : ((s 2)^2 + 1)^2 " + NE + " 0 := ne_of_gt (by positivity)\n"
"  rcases mul_eq_zero.mp hQ0 with hA | hZ\n"
"  " + B + " rcases mul_eq_zero.mp hA with hS | hW\n"
"    " + B + " have h41 : s 4 - s 1 = 0 := by\n"
"      rw [pow_two] at hS\n"
"      exact (mul_eq_zero.mp hS).elim id id\n"
"    " + B + " exact Or.inl (coincide_p3_p4_T1 s (by linarith) h23)\n"
"    " + B + " exact Or.inr (coincide_p2_p4 s hW)\n"
"  " + B + " exfalso; exact hne hZ\n"
"\n/-- SLICE KILL {s3=s4}: M=0 forces p0=p1 or p1=p2 or concyclic{0,1,2,4}.\n"
"    Closes lagging K-factor s3-s4. -/\n"
"theorem slice34_kill (s : Fin 5 " + AR + " \u211d) (h34 : s 3 = s 4) (hM : Mat s = 0) :\n"
"    p0 s = p1 s " + Vee + " p1 s = p2 s " + Vee + " concyclic4 (p0 s) (p1 s) (p2 s) (p4 s) := by\n"
"  have hM0 : (s 0 - s 1) * (s 1 - s 2) * ((s 0)*(s 2) + 1) * ((s 3)^2 + 1)^2 = 0 := by\n"
"    have e : Mat s = " + m34_s + " := by\n"
"      simp only [Mat]; rw [h34]; ring\n"
"    rw [e] at hM\n"
"    rwa [slice_M34_id (s 0) (s 1) (s 2) (s 3)] at hM\n"
"  have hne : ((s 3)^2 + 1)^2 " + NE + " 0 := ne_of_gt (by positivity)\n"
"  rcases mul_eq_zero.mp hM0 with hA | hZ\n"
"  " + B + " rcases mul_eq_zero.mp hA with hB | hW\n"
"    " + B + " rcases mul_eq_zero.mp hB with h1 | h2\n"
"      " + B + " exact Or.inl (coincide_01 s (by linarith))\n"
"      " + B + " exact Or.inr (Or.inl (coincide_12 s (by linarith)))\n"
"    " + B + " exact Or.inr (Or.inr (concyclic_0124 s hW))\n"
"  " + B + " exfalso; exact hne hZ\n"
"\n/-- SLICE KILL {s0=s3}: M=0 (+ Q8=0 for the s1=s4 branch) forces p1=p2 or\n"
"    p3=p4 or p2=p4 or p4=p0 or concyclic{0,1,2,4}. Closes lagging K-factor s0-s3. -/\n"
"theorem slice03_kill (s : Fin 5 " + AR + " \u211d) (h03 : s 0 = s 3) (hM : Mat s = 0) (hQ : Q8at s = 0) :\n"
"    p1 s = p2 s " + Vee + " p3 s = p4 s " + Vee + " p2 s = p4 s " + Vee + " p4 s = p0 s\n"
"      " + Vee + " concyclic4 (p0 s) (p1 s) (p2 s) (p4 s) := by\n"
"  have hM0 : -((s 1 - s 2) * (s 1 - s 4) * ((s 2)*(s 4) + 1) * ((s 0)^2 + 1)^2) = 0 := by\n"
"    have e : Mat s = " + m03_s + " := by\n"
"      simp only [Mat]; rw [h03]; ring\n"
"    rw [e] at hM\n"
"    rwa [slice_M03_id (s 0) (s 1) (s 2) (s 4)] at hM\n"
"  have hP : (s 1 - s 2) * (s 1 - s 4) * ((s 2)*(s 4) + 1) * ((s 0)^2 + 1)^2 = 0 := by\n"
"    linarith [hM0]\n"
"  have hne : ((s 0)^2 + 1)^2 " + NE + " 0 := ne_of_gt (by positivity)\n"
"  rcases mul_eq_zero.mp hP with hA | hZ\n"
"  " + B + " rcases mul_eq_zero.mp hA with hB | hW\n"
"    " + B + " rcases mul_eq_zero.mp hB with h1 | h4\n"
"      " + B + " exact Or.inl (coincide_12 s (by linarith))\n"
"      " + B + " have sk := slice_kill s (by linarith) hQ\n"
"        rcases sk with h | h | h\n"
"        " + B + " exact Or.inr (Or.inl h)\n"
"        " + B + " exact Or.inl h\n"
"        " + B + " exact Or.inr (Or.inr (Or.inr (Or.inr h)))\n"
"    " + B + " exact Or.inr (Or.inr (Or.inr (Or.inl (coincide_p4_p0 s hW))))\n"
"  " + B + " exfalso; exact hne hZ\n"
)
txt = open('t369_geom.lean').read()
marker = 'end OMA.Geo827'
assert marker in txt
open('t369_geom.lean','w').write(txt.replace(marker, sec + '\n' + marker))
print('appended. mat_lean len', len(mat_lean), '| q823', len(q823_abcd), '| m34', len(m34_abcd), '| m03', len(m03_abcd))
