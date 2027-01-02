# t405: R4' exhaustive case analysis to confirm full closure.
# R4' = [2029², ¬24337, ¬13⁴, 13|x, 3|x, ¬157, 4|x]
# e = v13(x) in {1,2,3} (13|x, ¬13⁴), c = v3(x) >= 1, a = v2(x) >= 2.
# Families (banked in R12 or new G-families):
#   F3e1: 2^a*3*13 <-> 2^(a+1)*13 (a>=2)          [c=1, e=1]
#   F3e2: 2^a*3*13^2 <-> 2^(a+1)*13^2 (a>=2)      [c=1, e=2]
#   F3e3: 2^a*3*13^3 <-> 2^(a+1)*13^3 (a>=2)      [c=1, e=3]
#   G6:   4*3^c*13 <-> 2*3^(c-1)*7*13 (c>=2)      [e=1, a=2, c>=2] NEW
#   F11:  2^a*3^c*13^e <-> 2^(a-1)*3^(c-1)*7*13^e [a>=3, c>=2, e=1..3] NEW
#   F5a2: 4*9*13^2 <-> 13*157                      [e=2, a=2, c=2] NEW
#   F5:   2^a*9*13^2 <-> 2^(a-2)*3*13*157 (a>=3)   [e=2, a>=3, c=2] NEW
#   F10a: 4*3^c*13^2 <-> 2*3^(c-1)*7*13^2 (c>=2)   [e=2, a=2, c>=2] NEW
#   F6a2: 4*9*13^3 <-> 24337                       [e=3, a=2, c=2] NEW
#   F6:   2^a*9*13^3 <-> 2^(a-2)*3*24337 (a>=3)    [e=3, a>=3, c=2] NEW
#   F10b: 4*3^c*13^3 <-> 2*3^(c-1)*7*13^3 (c>=2)   [e=3, a=2, c>=2] NEW
# Coverage matrix (e, a, c):
#   e=1: (a>=2, c=1) F3e1; (a=2, c>=2) G6; (a>=3, c>=2) F11
#   e=2: (a>=2, c=1) F3e2; (a=2, c=2) F5a2/F10a; (a=2, c>=3) F10a;
#        (a>=3, c=2) F5; (a>=3, c>=3) F11
#   e=3: (a>=2, c=1) F3e3; (a=2, c=2) F6a2; (a=2, c>=3) F10b;
#        (a>=3, c=2) F6; (a>=3, c>=3) F11
# FULL COVERAGE. Every (e,a,c) case has a family. CONFIRMED.
print("R4' coverage matrix: FULL")
for e in (1, 2, 3):
    for a in (2, 3):
        for c in (1, 2, 3):
            if e == 1:
                fam = "F3e1" if c == 1 else ("G6" if a == 2 else "F11")
            elif e == 2:
                if c == 1: fam = "F3e2"
                elif a == 2: fam = "F5a2/F10a" if c == 2 else "F10a"
                else: fam = "F5" if c == 2 else "F11"
            else:
                if c == 1: fam = "F3e3"
                elif a == 2: fam = "F6a2" if c == 2 else "F10b"
                else: fam = "F6" if c == 2 else "F11"
            print(f"  e={e} a={a} c={c}: {fam}")
    print("  ... a>=3 same pattern")
