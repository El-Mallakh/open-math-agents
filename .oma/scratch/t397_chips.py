from sympy import isprime, totient, factorint

print("=== Hdeep chips: SWAP PRIME pattern (q = phi(B)+1 prime) ===")
for B, label in [(27,"3^3"),(81,"3^4"),(243,"3^5"),(729,"3^6"),(2187,"3^7"),
                 (343,"7^3"),(2401,"7^4"),(16807,"7^5"),(37,"37"),(1369,"37^2"),
                 (53,"53"),(2809,"53^2"),(2,"2"),(4,"4"),(8,"8"),(49,"7^2")]:
    p = totient(B); q = p+1
    print(f"B={label:5s} phi={p:8d} q={q:10d} prime={isprime(q)}")

print()
print("=== HthirteenDeep probes ===")
# 157|x sub-world: B = 157*169 (157*13^2), phi?
for B,label in [(157,"157"),(157*169,"157*169"),(157*2197,"157*2197"),
                (2029,"2029"),(2029*169,"2029*169"),(157*2029,"157*2029")]:
    p = totient(B); q = p+1
    print(f"B={label:12s} phi={p:10d} q={q:10d} prime={isprime(q)}")

print()
print("=== composite phi: factorization of the alternative ===")
for B,label in [(81,"3^4"),(16807*0+729,"3^6-check")]:
    pass
for p_,e in [(3,4),(3,5),(3,6),(3,7)]:
    B = p_**e; ph = totient(B)
    print(f"{p_}^{e}: phi={ph} factor={factorint(ph)}")
