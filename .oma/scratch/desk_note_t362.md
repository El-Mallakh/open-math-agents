t362 (2026-12-18) - orbit4 x spreadB A2 coexistence EXACTLY KILLED (symbolic, green).

WHAT: Similarity-normalize the F1 circle to the unit circle (x^2+y^2=2x), rational
parameterize C(t)=(2/(1+t^2), 2t/(1+t^2)); the orbit-4 config becomes a pure
polynomial system p1=C(t1), p2=C(t2), w=C(t3), p3=p1-w, p4=p2-w over Q. Each F2
equation E(T)=|ab|^2|bc|^2|ca|^2-4K^2 then FACTORS COMPLETELY -
E014 = -256 t2 (t1-t2)(t1^2+1)(t2-t3)^2(t2^2+1)^2(t3^2+1)^2(t1t3+1) - so the
factorization itself is the certificate, no Groebner basis at all. Over R, (t^2+1)>0,
so a 4-branch joint case analysis (t2=0 or t1t3=-1) x (t1=0 or t2t3=-1) forces
t1=t2 or t1=t3 or t2=t3, each an exact point coincidence; the t=oo chart likewise.
=> NO non-degenerate orbit4 x spreadB coexistence exists. A2 kill #1 of 2 DONE,
exactly (all steps asserted in code; t362_groebner_cert.py green, result JSON saved).

BONUS: the t361 census "concyclicity[0,1,2,3] 306/368" degeneracy mode is now
explained - the p3=p0 branch gives concyc_margin({0,1,2,3})=0 EXACTLY (the
skip-one-point circle passes through the duplicate). Exact algebra and census fully
consistent; algebra is authoritative.

LESSONS: L42 - census r2sq omits a factor 4 (harmless for ratios, fatal for
absolute radii; STEP 1 common-radius check caught it). L43 - never expand a
factored form (that was the 25-min wall); factor unexpanded together-numerators.

sBsB (the harder 210/270): rep0 system built (5 unknowns, 4 eqs -> 1-dim variety,
matching census modes concyc[0,1,3,4] and p2=p4 <=> s0*s4=-1, same anti-podal
shape as o4). Cap factors -8*prod(s_i^2+1)*M, M dense irreducible (cached); ratio
numerators cached unexpanded. Direct 5-var factor probe inconclusive (budget).

NEXT (t363): (1) sBsB FIBER strategy - (s0,s1,s2) parameters, solve in (s3,s4) with
fast 2-var resultants, project degeneracy to 2 vars; fallback cover certificate
(prod D)^N in ideal. (2) Lean kernelization of the finished o4xsB certificate
(factorization identities are ring-checkable; case analysis elementary).
(3) List->Finset splice -> case-reduced no_442 = last A2 axiom dies. (4) A1
algebraic certification. (5) H2 #307452 merge polling.

HONEST ASSESSMENT: o4xsB kill is the first of the two residual geometric kills to
fall to an EXACT argument, and it did so cheaper than feared (pure factorization,
zero Groebner). sBsB is the same architecture one dimension up; the fiber
decomposition turns the hard 5-var factoring into 2-var work. If the fiber solve
goes through, no_442 is fully proved and the last named A2 axiom dies.
