#!/usr/bin/env python3
"""t219: exact density-boundary verification for the Y2 rigid-tail leaf
(oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2, c=3 core, 5|n branch).
Confirms t145 constants + quantifies why the sibling-H1 density technique
cannot transfer to the rigid tail (5|n break-margin observation).
All arithmetic exact (fractions.Fraction). Run: python3 density_boundary_t219.py
"""
from fractions import Fraction
def primes_upto(n):
    s=bytearray([1])*n; s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n) if s[i]]
P=primes_upto(2000)
adm=[q for q in P if q>=7 and q%5!=1]          # m-world admissible: >=7, != 1 mod 5
print("96th admissible (m-world) =",adm[95],"| 95th =",adm[94],"| 97th =",adm[96])
def prod(k, lst):
    r=Fraction(1)
    for q in lst[:k]: r*=Fraction(q-1,q)
    return r
P95,P96,P97=prod(95,adm),prod(96,adm),prod(97,adm)
five12=Fraction(5,12)
print("P_95 =",float(P95),"> 5/12?",P95>five12, "| margin", float(P95-five12))
print("P_96 =",float(P96),"< 5/12?",P96<five12, "| margin", float(five12-P96))
print("P_97 =",float(P97),"< 5/12?",P97<five12)
nprod=Fraction(4,5)*P96; third=Fraction(1,3)   # n-world min: {5} + 96 m-admissible
print("n-world min product (4/5)*P_96 =",float(nprod),"< 1/3?",nprod<third,"| margin",float(nprod-third))
sib=[q for q in P if q>=7]                      # sibling H1: primes >= 7 (no mod-5 exclusion)
S96=prod(96,sib)
print("sibling H1 min product (96 smallest >=7) =",float(S96),"> 1/3?",S96>third,
      "| 16808/(3*16807) =",float(Fraction(16808,3*16807)))
print("sibling sharpness: +97th prime",sib[96],"below 1/3?",S96*Fraction(sib[96]-1,sib[96])<third)
m96=1
for q in adm[:96]: m96*=q
import math
print("m_96 (96 smallest admissible) digits:",len(str(m96)),
      "| window width 1/(12*m_96) ~ 2^", -math.log2(float(Fraction(1,12*m96))))
print("VERDICT: density cut sharp at k=96 both worlds; 5|n min product sits",
      float(third-nprod), "BELOW the window -> min-product/density route cannot kill the rigid tail.")
