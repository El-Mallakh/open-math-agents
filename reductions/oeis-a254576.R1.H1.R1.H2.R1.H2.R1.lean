import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1
import Mathlib

-- Reduction oeis-a254576.R1.H1.R1.H2.R1.H2.R1 of step oeis-a254576.R1.H1.R1.H2.R1.H2
-- Credit: @El-Mallakh
--
-- TWO-PROBLEM SPLIT of the sibling H2 leaf's single open core (`sibling_kill_n`,
-- the Mertens wall). The leaf (proofs/oeis-a254576.R1.H1.R1.H2.R1.H2.lean, 4158
-- lines) has the WHOLE n-world gate system kernel-proven (n odd, n = 95 mod 96,
-- factors >= 7, Giuga system, L1 pair-kill, 2-adic gate, and kill_all_below_200
-- giving `hgate : exists q in n.primeFactors, 200 <= q`); the remaining wall is
-- the Diophantine identity n + 1 = 3*phi(n) itself. This reduction splits it
-- along the t229-artifact seam ("Porting that certificate into Lean ... is the
-- natural bridge"):
--
--   H1 = LARGE-FACTOR GATE at X = 1,800,000 (the data-verified peak X on the
--        union grid): every candidate has a prime factor >= 1800000. Route:
--        kernel-ize the external exact-rational LP-duality certificate
--        (t229 artifact; t276 data: X=1800000, 101325 nodes = the admissible
--        primes of [7, 1800000), Btilde = 855904197833751/10^15 = 0.8559...
--        < log(3*323323/323324) = 1.0986... forced by heq since n >= 7*11*13*17*19
--        = 323323) via the certificate_duality mass bridge (bridge_mass_t277.lean,
--        RC=0) + data injection (probe_lemmas_t278.lean, RC=0, per-node split).
--
--   H2 = DIOPHANTINE KILL given the gate: no candidate with a factor >= 1800000.
--        The standing wall: 2-adic boost + mod-3 trichotomy + Giuga divisibility
--        at a large factor q -> exact-equation contradiction. Research.
--
-- main is the case split; neither sub-problem needs the other.

namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1

/-- The large-factor gate at X = 1,800,000: every candidate of n + 1 = 3*phi(n)
has a prime factor >= 1800000. Route: certificate_duality bridge + t276 data
injection (the X = 1800000 instance) + the kernel pair-kill gate (L1-independence
of the candidate's factor set). -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
    5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → ¬ 5 ∣ p - 2 →
    p - 1 = Nat.totient (p - 2) * 3 →
    ∃ q ∈ (p - 2).primeFactors, 1800000 ≤ q

/-- The Diophantine kill given the gate: no candidate with a prime factor
>= 1,800,000. The standing wall ("the Diophantine identity itself"; Mertens). -/
def H2 : Prop := ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
    5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → ¬ 5 ∣ p - 2 →
    (∃ q ∈ (p - 2).primeFactors, 1800000 ≤ q) →
    p - 1 ≠ Nat.totient (p - 2) * 3

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p hp hs h3 hcard hmod h5
  by_cases hbig : ∃ q ∈ (p - 2).primeFactors, 1800000 ≤ q
  · exact h2 p hp hs h3 hcard hmod h5 hbig
  · intro heq
    exact absurd (h1 p hp hs h3 hcard hmod h5 heq) hbig

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1
