"""t274 corrected: exact count of guaranteed large prime factors + identity check."""
import json, math
from decimal import Decimal, getcontext
from fractions import Fraction
getcontext().prec = 60

cert = json.load(open(".oma/scratch/cert_h1_3p6m_t231.json"))
X = cert["X"]; Btilde = Decimal(str(cert["Btilde"]))
ln12_5 = (Decimal(12)/Decimal(5)).ln()
C = (ln12_5 - Btilde).exp() - 1
q_min = 3600001  # verified prime >= X in previous run
qm = Decimal(q_min)

# Step producing Q_j (j>=1) is valid iff E_{j-1}/(5*M_{j-1}) < C, where
# E_{j-1}/(5*M_{j-1}) = P_{j-1}*(1+1/(5m)) - 1, P_{j-1} = prod_{l<j}(1-1/Q_l)^{-1}.
# Q_1: direct check 1/(5m) < C with m >= 10^200 (omega>=96 => m >= 7^96 > 10^80).
# Q_j (j>=2): sufficient P_{j-1}*(1+1/(5*q_min^{j-1})) - 1 < C.
def valid(j):
    if j == 1:
        return Decimal(1)/(5*Decimal(10)**200) < C
    P = Decimal(1)
    for _ in range(j-1):
        P /= (1 - 1/qm)
    return P * (1 + 1/(5*qm**(j-1))) - 1 < C

J = 1
while valid(J+1):
    J += 1
    if J > 30000: break
print(f"largest J with all steps Q_1..Q_J valid: J = {J}")
print(f"=> every solution m has >= {J} DISTINCT prime factors >= {X}")
print(f"   sharpness: step Q_{J+1} margin: ", end="")
P = Decimal(1)
for _ in range(J): P /= (1 - 1/qm)
lhs = P*(1+1/(5*qm**J)) - 1
print(f"{lhs} >= C={C}: {lhs >= C}")
print(f"   m >= q_min^J = 10^{(J*Decimal(q_min).ln()/Decimal(10).ln()):.0f}")
print(f"   v2(5m+1) >= 2+J = {2+J}  => m = -5^-1 mod 2^{2+J} (vs banked g2: 2^98)")

# --- identity check on a small instance: m = 7*13*17*19*23*29 (allowed primes),
# fake equation values to test E/(5M) = P*(1+1/(5m)) - 1 algebraically.
# Use exact fractions with arbitrary phi: pick m, compute Q_1=7, M_1=m/7,
# E_1 = 12*phi(M_1)-5*M_1 (whatever it is), check identity holds with P_1.
def phi(n):
    r = n; d = 2
    while d*d <= n:
        if n % d == 0:
            while n % d == 0: n //= d
            r -= r//d
        d += 1 if d == 2 else 2
    return r
m = 7*13*17*19*23*29
Q1 = 7; M1 = m//Q1
# core_split identity: (Q1-1)*E1 = 5*M1 + E0 with E0 = 12*phi(m)-5*m (the "equation residual")
E0 = 12*phi(m) - 5*m
E1 = 12*phi(M1) - 5*M1
lhs = (Q1-1)*E1
rhs = 5*M1 + E0
print(f"identity (Q-1)E1 = 5M1 + E0: {lhs == rhs}  (E0={E0}, E1={E1})")
# and E1/(5*M1) vs P_1*(1+1/(5m)) - 1 where the 'equation' is 12phi(m)=5m+E0:
# M1/phi(M1) = (m/phi(m))*P_1  =>  E1/(5M1) = (12/5)*(phi(M1)/M1) - 1 = (12/5)*(phi(m)/m)/P_1^{-1}... check:
P1 = Fraction(Q1, Q1-1)
ratio = Fraction(phi(M1), M1)
check = Fraction(12,5)*ratio - 1 == Fraction(E1, 5*M1)
# with m-world equation m/phi(m) = 12m/(5m+1)*... general: E1/(5M1) = (12/5)*(phi(m)/m)*(1/P1)... verify:
alt = Fraction(12,5)*Fraction(phi(m), m)*(1/P1) - 1
print(f"E1/(5M1) = (12/5)*(phi(m)/m)/P1 - 1 : {alt == Fraction(E1,5*M1)}")
