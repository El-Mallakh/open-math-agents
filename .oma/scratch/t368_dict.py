# t368: EXACT dictionary identities for the sBsB kill architecture (Lean-ready).
# Dictionary (t362 PART 2, spreadB): P(t) = ((1-t^2)/(1+t^2), 2t/(1+t^2)) unit
#   circle at origin; p0=P(s0), p1=P(s1), p2=P(s2); p3=(p0+p1)+P(s3);
#   p4=(p0+p2)+P(s4).  All identities below verified by full expansion.
import sympy as sp, json
a,b,s0,s1,s2,s3,s4 = sp.symbols('a b s0 s1 s2 s3 s4')
def P(t): return ((1-t**2)/(1+t**2), 2*t/(1+t**2))
D = (1+a**2)*(1+b**2)
Pa, Pb = P(a), P(b)
# cleared numerators (multiply by D):
xDiff = sp.cancel(sp.together(Pa[0]-Pb[0])*D); yDiff = sp.cancel(sp.together(Pa[1]-Pb[1])*D)
xSum  = sp.cancel(sp.together(Pa[0]+Pb[0])*D); ySum  = sp.cancel(sp.together(Pa[1]+Pb[1])*D)
print('xDiff =', xDiff, ' yDiff =', yDiff)
print('xSum  =', xSum, ' ySum  =', ySum)
ID_DIFF = sp.expand(xDiff**2 + yDiff**2 - 4*(a-b)**2*((a+b)**2+(1-a*b)**2))
ID_SUM  = sp.expand(xSum**2 + ySum**2 - 4*(1+a*b)**2*((a+b)**2+(1-a*b)**2))
print('ID-DIFF exact zero:', ID_DIFF.is_zero, '| ID-SUM exact zero:', ID_SUM.is_zero)
# vector identities (exact, componentwise):
p0,p1,p2 = P(s0),P(s1),P(s2)
p3 = (p0[0]+p1[0]+P(s3)[0], p0[1]+p1[1]+P(s3)[1])
p4 = (p0[0]+p2[0]+P(s4)[0], p0[1]+p2[1]+P(s4)[1])
vids = {
 'p4-p2 = p0+P(s4)': [sp.simplify(p4[i]-p2[i]-(p0[i]+P(s4)[i])) for i in (0,1)],
 'p3-p1 = p0+P(s3)': [sp.simplify(p3[i]-p1[i]-(p0[i]+P(s3)[i])) for i in (0,1)],
 'p3-p0 = p1+P(s3)': [sp.simplify(p3[i]-p0[i]-(p1[i]+P(s3)[i])) for i in (0,1)],
 'p4-p0 = p2+P(s4)': [sp.simplify(p4[i]-p0[i]-(p2[i]+P(s4)[i])) for i in (0,1)],
}
for k,v in vids.items(): print(k, '->', [str(sp.simplify(t)) for t in v])
# unit-circle concyclicity: 4 points with x^2+y^2=1 => det rows [x2+y2,x,y,1] == 0
# (cols 0 and 3 identical). verify structurally with P-param points:
def detc(pts):
    import itertools
    rows=[[x*x+y*y, x, y, 1] for x,y in pts]
    return sp.simplify(sp.Matrix(rows).det())
onC = [P(t) for t in (a,b,s1,s2)]
print('det(unit-circle 4 pts) = 0:', detc(onC).is_zero if len(onC)==4 else '?')
print('det([P(a),P(b),P(s1),P(s2)]) simplified:', str(detc(onC))[:60])
# s0=s3 => p3 = 2p0+p1 (p1p3 diameter of circle c1)
r = [sp.simplify((p3[i]-(2*p0[i]+p1[i])).subs(s3,s0)) for i in (0,1)]
print('s0=s3 => p3-(2p0+p1):', [str(t) for t in r])
out = {'ID_DIFF_zero': bool(ID_DIFF.is_zero), 'ID_SUM_zero': bool(ID_SUM.is_zero),
       'xDiff': str(xDiff), 'yDiff': str(yDiff), 'xSum': str(xSum), 'ySum': str(ySum)}
json.dump(out, open('t368_dict_result.json','w'), indent=1)
print('saved t368_dict_result.json')
