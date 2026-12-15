"""t274b: descent with the t230 certificate (X=1.8e6, Btilde=0.856) - larger margin, longer descent."""
import json
from decimal import Decimal, getcontext
getcontext().prec = 60

c230 = json.load(open(".oma/scratch/h1_cert_t230.json"))
X2 = c230["X"]; B2 = Decimal(str(c230["Btilde"]))
ln12_5 = (Decimal(12)/Decimal(5)).ln()
C2 = (ln12_5 - B2).exp() - 1
print(f"t230 cert: X={X2} Btilde={B2} margin_delta={ln12_5-B2} C={C2}")

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d*d <= n:
        if n % d == 0: return False
        d += 2
    return True
q2 = X2 if is_prime(X2) else X2+1
while not is_prime(q2): q2 += 1
print("q_min(1.8e6) =", q2)

qm = Decimal(q2)
def valid(j):
    if j == 1:
        return Decimal(1)/(5*Decimal(10)**200) < C2
    P = Decimal(1)
    for _ in range(j-1): P /= (1 - 1/qm)
    return P * (1 + 1/(5*qm**(j-1))) - 1 < C2
J = 1
while valid(J+1):
    J += 1
    if J > 60000: break
print(f"t230-descent: J = {J} distinct prime factors >= {X2}")
P = Decimal(1)
for _ in range(J): P /= (1 - 1/qm)
lhs = P*(1+1/(5*qm**J)) - 1
print(f"  sharp: step Q_{J+1} margin {lhs} >= C {C2}: {lhs >= C2}")
print(f"  m >= q_min^J = 10^{(J*Decimal(q2).ln()/Decimal(10).ln()):.0f}")
print(f"  v2(5m+1) >= {2+J}")
print(f"  omega(m) >= {J}   (frontier t227: 31,224 ; m >= 10^187000)")
