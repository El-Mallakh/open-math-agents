# t304 generator: exact-rational literals for H2core_window_t304.lean (F1-F3 mass window).
# Run from the repo dir; writes unsloth-tmp/t304_literals.json + unsloth-tmp/t304_data_block.lean.
# ALL asserts must pass before any literal is emitted (banked lesson: python pre-checks first).
from fractions import Fraction as F
import json, math

def sieve(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return s

s = sieve(200000)
P97 = [p for p in range(7, 542) if s[p]]
E13 = [q for q in P97 if q % 13 == 1]
assert E13 == [53, 79, 131, 157, 313, 443, 521]
W = [q for q in P97 if q % 13 != 1]
assert len(W) == 90 and W[0] == 7 and W[-1] == 541

numW = 1
for q in W: numW *= (q - 1)
denW = 1
for q in W: denW *= q
P0 = F(numW, denW)
assert P0 > F(1, 3)
Bn, Bd = 1000001, 3000000          # Bs = 1/3 + 1/(3*10^6), gcd 1
assert F(Bn, Bd) == F(1, 3) + F(1, 3 * 10 ** 6)
Pu = F(Bn, Bd) / P0
assert Pu < 1
R = (1 - Pu) * F(546, 547)         # algebraic corr = 547/546 (from -ln(1-x) <= x/(1-x), q >= 547)
assert R > F(1, 20)                # clean corollary sum_L 1/q >= 1/20

# bottom-set evidence under the WEAKER algebraic R: expect k=33, pmax=769
above = [p for p in range(542, 3000) if s[p] and p % 13 != 1]
run = F(0); k = 0; pmax = None
for p in above:
    run += F(1, p); k += 1; pmax = p
    if run >= R: break
assert k == 33 and pmax == 769 and run >= R, (k, pmax)

# t303 analytic record (corr = -547*ln(1-1/547)): need = 0.051608, bottom-34 (to 773) = 0.05181
corr_analytic = math.log(1 / (1 - 1 / 547)) * 547
need303 = math.log(1 / float(Pu)) / corr_analytic
run2 = sum((F(1, p) for p in above[:34]), F(0))
assert float(run2) >= need303

# exact cross-mult identities certified by the Lean file's decide calls
assert numW * P0.denominator == P0.numerator * denW
assert Bn * P0.denominator * Pu.denominator == Pu.numerator * Bd * P0.numerator
assert F(R.numerator, R.denominator) == F(Pu.denominator - Pu.numerator, Pu.denominator) * F(546, 547)

json.dump({"W": W, "E13": E13, "numW": str(numW), "denW": str(denW),
           "P0n": str(P0.numerator), "P0d": str(P0.denominator),
           "Pun": str(Pu.numerator), "Pud": str(Pu.denominator),
           "Rn": str(R.numerator), "Rd": str(R.denominator),
           "Bn": str(Bn), "Bd": str(Bd),
           "bottom33": above[:33], "bottom33_sum_n": str(run.numerator),
           "bottom33_sum_d": str(run.denominator), "bottom33_sum_float": str(float(run)),
           "Rfloat": str(float(R)), "Pu_float": str(float(Pu)), "P0_float": str(float(P0))},
          open("unsloth-tmp/t304_literals.json", "w"))

lines = ["-- generated t304: W/E13 window-prime data + exact rational literals (gen asserts clean)",
         "def Wlist : List ℕ := [" + ", ".join(map(str, W)) + "]",
         "def W : Finset ℕ := Wlist.toFinset",
         "def E13list : List ℕ := [" + ", ".join(map(str, E13)) + "]",
         "def numW : ℕ := " + str(numW),
         "def denW : ℕ := " + str(denW),
         "def P0n : ℕ := " + str(P0.numerator),
         "def P0d : ℕ := " + str(P0.denominator),
         "def Pun : ℕ := " + str(Pu.numerator),
         "def Pud : ℕ := " + str(Pu.denominator),
         "def Rn : ℕ := " + str(R.numerator),
         "def Rd : ℕ := " + str(R.denominator),
         "def BsNum : ℕ := 1000001",
         "def BsDen : ℕ := 3000000",
         "def corrNum : ℕ := 547",
         "def corrDen : ℕ := 546"]
open("unsloth-tmp/t304_data_block.lean", "w", newline="\n").write("\n".join(lines) + "\n")
print("t304 gen OK: |W| =", len(W), "| P0 =", float(P0), "| Pu =", float(Pu), "| R =", float(R))
