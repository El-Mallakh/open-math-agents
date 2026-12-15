"""t274: ITERATED DESCENT on the H1 core 12*phi(m) = 5*m+1.

Banked: t231 certificate (cert_h1_3p6m_t231.json): every solution m has a prime
factor >= X = 3.6e6, via MWIS LP bound Btilde on the conflict graph (allowed
primes q>=7, q%5!=1; conflicts r|s-1; weight log(q/(q-1))).

Descent step (core_split_m, kernel-banked): if Q | m is a prime factor and
M = m/Q, then (Q-1) | 5*M+1 and E' := 12*phi(M) - 5*M = (5*M+1)/(Q-1) >= 1,
i.e. 12*phi(M) = 5*M + E' with 1 <= E' <= (5*M+1)/(Q-1).

Margin analysis: weight(M) = log(M/phi(M)) = log(12/5) - log(1 + E'/(5M)).
If all prime factors of M were < X, then weight(M) <= Btilde (certificate).
So M has a prime factor >= X PROVIDED log(12/5) - log(1+E'/(5M)) > Btilde,
i.e. E'/(5M) < exp(log(12/5) - Btilde) - 1 =: C.

Key identity: with P_i = prod_{j<=i} (1 - 1/Q_j)^{-1} (Q_1..Q_i the large
factors extracted so far, each >= q_min), and m the original solution:
    E_i/(5*M_i) = P_i * (1 + 1/(5m)) - 1.
Since m >= q_min^i (i large factors extracted), 1/(5m) <= 1/(5*q_min^i).
So the step is valid as long as
    (1 - 1/q_min)^{-i} * (1 + 1/(5*q_min^i)) - 1 < C.
Compute the maximal i (= number of guaranteed distinct prime factors >= X).
"""
import json
from decimal import Decimal, getcontext
getcontext().prec = 60

cert = json.load(open(".oma/scratch/cert_h1_3p6m_t231.json"))
X = cert["X"]; Btilde = Decimal(str(cert["Btilde"])); T = Decimal(str(cert["threshold"]))
print("cert:", X, Btilde, T)

ln12_5 = (Decimal(12)/Decimal(5)).ln()
delta = ln12_5 - Btilde            # log(1+E/(5M)) < delta  <=>  E/(5M) < C
C = delta.exp() - 1
print("log(12/5) =", ln12_5)
print("delta = log(12/5)-Btilde =", delta)
print("C = exp(delta)-1 =", C)

# smallest prime >= X
def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d*d <= n:
        if n % d == 0: return False
        d += 2
    return True
q_min = X if is_prime(X) else X+1
while not is_prime(q_min): q_min += 1
print("q_min (smallest prime >= X) =", q_min)

# maximal i with (1-1/q_min)^{-i} * (1 + 1/(5*q_min^i)) - 1 < C
qm = Decimal(q_min)
inv = (1 - 1/qm)
P = Decimal(1)   # (1-1/q_min)^{-i}
i = 0
K = 0
while True:
    P_new = P / inv          # P_{i+1} = P_i * (1-1/q_min)^{-1}
    qmin_pow = qm ** (i+1)
    lhs = P_new * (1 + 1/(5*qmin_pow)) - 1
    if lhs < C:
        P = P_new; i += 1; K = i
    else:
        break
    if i > 40000: break
print(f"descent valid for i = 0..{K-1} (steps producing Q_1..Q_{K})")
print(f"=> m has at least {K} distinct prime factors >= {X}")
print(f"    (margin check at i=K: ", end="")
P2 = P / inv
lhs_K = P2 * (1 + 1/(5*qm**(K+1))) - 1
print(f"E/(5M) bound {lhs_K} vs C {C}, exceeded={lhs_K >= C})")
print(f"consequence: m >= q_min^K = 10^{(K*Decimal(q_min).ln()/Decimal(10).ln()):.0f}")
print(f"consequence: v2(5m+1) = 2 + sum v2(q-1) >= 2 + K = {2+K}  (strengthens g2 gate 2^98)")
