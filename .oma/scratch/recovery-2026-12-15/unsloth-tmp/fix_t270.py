
import io
p = r"C:\Users\George\Documents\Unsloth Studio\Projects\Math-problems-863f7f93\open-math-agents\unsloth-tmp\t270_feedback_precheck.py"
s = open(p, encoding="utf-8").read()

# fix 1: count gates - add primality filter
s = s.replace(
"""bad = []
for r in range(239, 520):
    cnt = len([p for p in plist if 7 <= p < r])
    if cnt >= 93 and r < 509: bad.append(r)""",
"""bad = []
for r in range(239, 520):
    cnt = len([p for p in plist if 7 <= p < r])
    if cnt >= 93 and r < 509 and is_prime(r): bad.append(r)""")
s = s.replace(
"""bad = [r for r in range(239, 600) if len([p for p in plist if 7 <= p < r]) >= 94 and r < 521]""",
"""bad = [r for r in range(239, 600) if is_prime(r) and len([p for p in plist if 7 <= p < r]) >= 94 and r < 521]""")
s = s.replace(
"""bad = [r for r in range(239, 600) if len([p for p in plist if 7 <= p < r]) >= 95 and r < 523]""",
"""bad = [r for r in range(239, 600) if is_prime(r) and len([p for p in plist if 7 <= p < r]) >= 95 and r < 523]""")

# fix 2: (dag) sampler - solve for x exactly
old_dag = """ok = True; n = 0
for _ in range(30000):
    x = random.randrange(1, 10**7); j = random.randrange(1, 600)
    num = (j+1)*x + 1
    if num % (3*j): continue
    phi = num // (3*j)
    r = random.randrange(239, 2000)
    d = 3*(r-1)*phi - r*x
    if d < 4 or 240*d > r*x+1: continue
    n += 1
    if not (240*(r-1)*(j+1)*x + 240*(r-1) <= 241*j*r*x + j): ok = False; break
check(f"(dag) over {n} consistent configs", ok and n > 50, f"(n={n})")

ok = True
for _ in range(30000):
    x = random.randrange(1, 10**7); j = random.randrange(1, 600)
    num = (j+1)*x + 1
    if num % (3*j): continue
    phi = num // (3*j)
    r = random.randrange(239, 2000)
    d = 3*(r-1)*phi - r*x
    if d < 4 or 240*d > r*x+1: continue
    B = r*(240-j) - 240*(j+1)
    if not (x*B <= j - 240*(r-1)): ok = False; break
check("bracket rearrangement over consistent configs", ok)"""
new_dag = """# consistent-config sampler: solve (j+1)x = -1 [MOD 3j] exactly (j%3 != 2),
# then d = 3(r-1)phi - rx; keep configs with 4 <= d and 240d <= rx+1.
ok = True; n = 0
for _ in range(6000):
    j = random.choice([t for t in range(2, 600) if t % 6 in (0, 4)])
    if (j+1) % 3 == 0: continue
    try: inv = pow(j+1, -1, 3*j)
    except ValueError: continue
    x0 = (-inv) % (3*j)
    if x0 == 0: x0 = 3*j
    x = x0 + random.randrange(0, 10**6) * 3*j
    ph = ((j+1)*x + 1) // (3*j)
    r = random.randrange(239, 2000)
    d = 3*(r-1)*ph - r*x
    if d < 4 or 240*d > r*x+1: continue
    n += 1
    if not (240*(r-1)*(j+1)*x + 240*(r-1) <= 241*j*r*x + j): ok = False; break
    B = r*(240-j) - 240*(j+1)
    if not (x*B <= j - 240*(r-1)): ok = False; break
check(f"(dag) + bracket over {n} consistent configs", ok and n > 50, f"(n={n})")"""
assert old_dag in s, "dag block not found"
s = s.replace(old_dag, new_dag)

# fix 3: bitwise-OR bug -> modulo
s = s.replace("ok = ok and ((3 | phi(n)) == has1)",
              "ok = ok and ((phi(n) % 3 == 0) == has1)")

# fix 4: expected j_floor at r=523 is 454
s = s.replace(
"""check("r=523 j_floor = 453 (in [120, r-2])", (x+1)//C == 453 and 120 <= (x+1)//C <= 521)""",
"""check("r=523 j_floor = 454 (in [120, r-2], mod-6 class 4 - killed only by exact non-divisibility)",
      (x+1)//C == 454 and 120 <= (x+1)//C <= 521 and ((x+1)//C) % 6 == 4)""")

open(p, "w", encoding="utf-8").write(s)
print("fixes applied;", "bitwise left:", s.count("3 | phi(n)"), "; dag-new:", "(dag) + bracket" in s)
