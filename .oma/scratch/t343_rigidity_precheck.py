# t343 precheck: tight-census => pair-level design rigidity (exact integers).
# Census: U = 37 points, family S of 3-subsets (circles' point-sets),
# d_a = #{T in S : a in T} = 36 for all a, per-pair multiplicity m_{a,x} <= 2.
import json, math
res = {}

# (0) design parameters of 2-(37,3,2): b = v(v-1)/3, r = v-1, lam = 2
v = 37
assert v * (v - 1) % 3 == 0, "b integrality fails"
b = v * (v - 1) // 3
r = 2 * (v - 1) // (3 - 1)   # r(k-1) = lam(v-1), lam=2
res["b"] = b; res["r"] = r
assert b == 444 and r == 36

# (1) pair-slot double count at a: sum_x m_{a,x} = 2 * d_a
d_a = 36
slot_sum = 2 * d_a
partners = v - 1
assert partners == 36
res["slot_sum"] = slot_sum  # 72

# (2) forcing: 36 terms each <= 2 summing to 72 => ALL terms = 2.
#     (max sum = 72 = actual, so any term < 2 drops the sum below 72)
assert slot_sum == partners * 2
# brute-force check of the forcing on a toy slice (k terms <=2 summing to 2k)
for vals in [(2,2),(1,3),(2,1),(0,4),(1,2),(3,1)]:
    total = sum(vals); k = len(vals)
    forced = all(x == 2 for x in vals)
    expect = (total == 2 * k and all(x <= 2 for x in vals))
    if expect: assert forced, vals
res["forcing_ok"] = True

# (3) global consistency: sum_a d_a = 3|S| and sum_pairs lam = 3|S|
sum_d = v * 36
npairs = math.comb(v, 2)
assert sum_d == 1332
assert npairs == 666
assert sum_d == 3 * b == 2 * npairs == 1332  # 3*444 = 666*2 = 1332
res["npairs"] = npairs; res["sum_d"] = sum_d
# |S| forced to be exactly 444 by sum_a d_a = 3|S|:
assert sum_d % 3 == 0 and sum_d // 3 == 444

# (4) blocks-meet-in-pair sanity: two distinct 3-sets sharing {a,x} share exactly {a,x}
T1 = {0, 1, 2}; T2 = {0, 1, 3}
assert T1 & T2 == {0, 1}
# if they shared a third point they'd be equal (card 3 each)
assert not (len(T1 & T2) == 3 and T1 != T2)

# (5) margin-budget consequence (zero slack): at tightness every pair is in
# exactly 2 blocks, so the geometric pair-cap 2 has ZERO slack anywhere;
# any pair at 0 or 1 forces total < 72 at that point (contradiction).
for deficit in range(1, 3):
    total = (partners - 1) * 2 + (2 - deficit)
    assert total < partners * 2

out = {"status": "ALL_ASSERTS_PASS", "res": res}
with open("t343_rigidity_precheck.json", "w") as f:
    json.dump(out, f, indent=1)
print(json.dumps(out, indent=1))
