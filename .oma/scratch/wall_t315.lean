-- wall_t315.lean (t315) - COVERAGE PACKAGE + PRODUCT-BOUND MILESTONE for leaf
-- oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.
-- = t304 window slice VERBATIM (H2core_window_t304.lean, def Wlist to the
-- F3 header: W/E13/P0/Pu data + factor + F1_window_lower + mass_upper;
-- the F3 sum_lower family is EXCLUDED - the L'-route census uses t306's
-- sharpened constants in wiring_t309.lean, not t304's)
-- + wall_t314.lean VERBATIM (its import line stripped: pinned t290 kit +
-- t311 slice + t312/t313/t314 wall sections, 41 decls)
-- + t315 section (12 decls: coverage package A subset-of W + S = A u L'
-- split + squarefree Euler products + n >= 10^6 from the 244-count +
-- wall_mass_upper_Lp = mass_upper instantiated from LEAF hypotheses, and
-- wall_five_rigidity = equation-only L5 mod-5 rigidity).
-- Probe: probe_t315.lean r1 RC=0 zero warnings (21 s). Precheck:
-- t315_precheck.json (all asserts clean). Pin: Mathlib v4.33.1.

import Mathlib

def Wlist : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 83, 89, 97, 101, 103, 107, 109, 113, 127, 137, 139, 149, 151, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 523, 541]
def W : Finset ℕ := Wlist.toFinset
def E13list : List ℕ := [53, 79, 131, 157, 313, 443, 521]
def numW : ℕ := 8861976738245566433151213795049798146451952982029809719585053309813585251565686852896213340085873430754283564660231034253813634673345232294391779324502400297091871759350628352000000000000000000000000000
def denW : ℕ := 25247475124106237027066423055903913697190511145447084295981555663724997864207023351611831720525870207203126400114169719737886784143182710317385549280984454249437150445871170590900707183581949527865227913
def P0n : ℕ := 22160951118303964810538931731336704475416114355987525325178026906858800371643841152278389572611923373761529158013458747159843176448000000000000000000000000000
def P0d : ℕ := 63135808027034070850108731016150311802613181970842758005970089800303355599556638830722623232167183645124242670585472381746893299112814946926270561495572172037
def Pun : ℕ := 63135871162842097884179581124881327952924984584024728848728095770393155902912238387361453954790415812307887794828142967219275046006114059741217487766133667609172037
def Pud : ℕ := 66482853354911894431616795194010113426248343067962575975534080720576401114931523456835168717835770121284587474040376241479529529344000000000000000000000000000000000
def Rn : ℕ := 43510768496907355116683782898674211153203660291192012648477804352382187756250705903158291919589606016697095829759032565383308283392517223364172659040262321080763519
def Rd : ℕ := 865860018693733482240342546931512667718043896623226882348027194146554557377798650735448506872765863246254032102382995335459586965504000000000000000000000000000000000
def BsNum : ℕ := 1000001
def BsDen : ℕ := 3000000
def corrNum : ℕ := 547
def corrDen : ℕ := 546

theorem W_nodup : Wlist.Nodup := by decide

theorem W_spec : ∀ q ∈ W, 7 ≤ q ∧ q ≤ 541 ∧ q % 13 ≠ 1 := by decide

theorem E13_spec : (∀ q ∈ E13list, q % 13 = 1) ∧ (∀ q ∈ E13list, 7 ≤ q ∧ q ≤ 541) := by
  constructor <;> decide

/-- The mass factor 1 - 1/q as a real number (q : ℕ cast). -/
noncomputable def factor (q : ℕ) : ℝ := ((q - 1 : ℝ)) / q

theorem factor_le_one (q : ℕ) : factor q ≤ 1 := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · simp [factor, hq]
  · simp only [factor]
    rw [div_le_one (by positivity : (0 : ℝ) < q)]
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    linarith

theorem factor_nonneg (q : ℕ) : 0 ≤ factor q := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · simp [factor, hq]
  · simp only [factor]
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    exact div_nonneg (by linarith) (by linarith)

theorem factor_pos_of_mem_W (q : ℕ) (hq : q ∈ W) : 0 < factor q := by
  have hq7 := (W_spec q hq).1
  have hq7R : (7 : ℝ) ≤ q := by exact_mod_cast hq7
  simp only [factor]
  exact div_pos (by linarith) (by linarith)

-- ============ kernel-evaluated Nat products over the 90-prime window ============

theorem prodW_num : ∏ q ∈ W, (q - 1) = numW := by
  simp only [W]
  rw [List.prod_toFinset (f := fun q => q - 1) W_nodup]
  rfl

theorem prodW_den : ∏ q ∈ W, q = denW := by
  simp only [W]
  rw [List.prod_toFinset (f := fun q => q) W_nodup]
  rfl

-- ============ F1: the window product P0, exact value and monotone lower bound ============

theorem P0_val : ∏ q ∈ W, factor q = (P0n : ℝ) / P0d := by
  have hpt : ∏ q ∈ W, factor q = ∏ q ∈ W, (((q - 1 : ℕ) : ℝ) / (q : ℝ)) := by
    refine Finset.prod_congr rfl (fun q hq => ?_)
    have hq1 : 1 ≤ q := by linarith [(W_spec q hq).1]
    simp only [factor]
    rw [show ((q - 1 : ℝ)) = ((q - 1 : ℕ) : ℝ) from by
      rw [← Nat.cast_one, Nat.cast_sub hq1]]
  have h1 : ∏ q ∈ W, factor q = (∏ q ∈ W, ((q - 1 : ℕ) : ℝ)) / (∏ q ∈ W, (q : ℝ)) := by
    rw [hpt, Finset.prod_div_distrib]
  have h2 : ∏ q ∈ W, ((q - 1 : ℕ) : ℝ) = (numW : ℝ) := by
    rw [← Nat.cast_prod, prodW_num]
  have h3 : ∏ q ∈ W, (q : ℝ) = (denW : ℝ) := by
    rw [← Nat.cast_prod, prodW_den]
  rw [h1, h2, h3]
  rw [div_eq_div_iff (by exact_mod_cast (by decide : denW ≠ 0))
    (by exact_mod_cast (by decide : P0d ≠ 0))]
  exact_mod_cast (by decide : numW * P0d = P0n * denW)

theorem P0_pos : (0 : ℝ) < (P0n : ℝ) / P0d := by
  simp only [P0n, P0d]
  norm_num

/-- **F1** - every admissible small-prime set A (subset of W) has mass at least P0. -/
theorem F1_window_lower (A : Finset ℕ) (hA : A ⊆ W) :
    ∏ q ∈ W, factor q ≤ ∏ q ∈ A, factor q :=
  Finset.prod_le_prod_of_subset_of_le_one hA (fun i _ => factor_nonneg i)
    (fun i _ _ => factor_le_one i)
-- ============ F2: the equation caps the L-mass ============

theorem Bs_val : (BsNum : ℝ) / BsDen = 1 / 3 + 1 / (3 * (1000000 : ℝ)) := by
  simp only [BsNum, BsDen]
  norm_num

theorem Pu_val : (Pun : ℝ) / (Pud : ℝ) = ((BsNum : ℝ) / BsDen) / ((P0n : ℝ) / (P0d : ℝ)) := by
  field_simp
  norm_cast
  try decide

/-- **F2** - if n = prod_{A∪L} q is squarefree with φ(n) = prod_{A∪L}(q-1), A ⊆ W,
n + 1 = 3φ(n) and n >= 10^6, then the large-prime mass obeys ∏_{q∈L}(1-1/q) ≤ Pu. -/
theorem mass_upper (A L : Finset ℕ) (hAL : Disjoint A L) (hA : A ⊆ W)
    (n : ℕ) (hn : n = ∏ q ∈ A ∪ L, q)
    (hphi : (n.totient : ℝ) = ∏ q ∈ A ∪ L, (q - 1 : ℝ))
    (heq : (n : ℝ) + 1 = 3 * (n.totient : ℝ)) (hn10 : 1000000 ≤ n) :
    ∏ q ∈ L, factor q ≤ (Pun : ℝ) / (Pud : ℝ) := by
  rw [Pu_val]
  -- Step 1: P(S) = ∏_{A∪L} factor = φ(n)/n
  have hPS : ∏ q ∈ A ∪ L, factor q = (∏ q ∈ A ∪ L, (q - 1 : ℝ)) / (∏ q ∈ A ∪ L, (q : ℝ)) := by
    simp only [factor]
    rw [Finset.prod_div_distrib]
  have hnum : ∏ q ∈ A ∪ L, (q - 1 : ℝ) = (n.totient : ℝ) := hphi.symm
  have hden : ∏ q ∈ A ∪ L, (q : ℝ) = (n : ℝ) := by
    rw [← Nat.cast_prod, ← hn]
  have hphi3 : (n.totient : ℝ) = ((n : ℝ) + 1) / 3 := by linarith [heq]
  have hPSval : ∏ q ∈ A ∪ L, factor q = ((n : ℝ) + 1) / 3 / (n : ℝ) := by
    rw [hPS, hnum, hden, hphi3]
  -- Step 2: P(S) = (n+1)/(3n) ≤ 1000001/3000000  (n ≥ 10^6)
  have hPSle : ∏ q ∈ A ∪ L, factor q ≤ (BsNum : ℝ) / BsDen := by
    rw [hPSval]
    have hnz' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by linarith : 0 < n)
    have h1 : ((n : ℝ) + 1) / 3 / (n : ℝ) = ((n : ℝ) + 1) / (3 * (n : ℝ)) := by field_simp
    rw [h1]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (n : ℝ))
      (by simp only [BsDen]; positivity)]
    simp only [BsNum, BsDen]
    have hnat : (n + 1) * 3000000 ≤ 1000001 * (3 * n) := by omega
    exact_mod_cast hnat
  -- Step 3: P(A)·P(L) = P(S), P0 ≤ P(A), P0 > 0, P(L) ≥ 0
  have hunion : ∏ q ∈ A ∪ L, factor q = (∏ q ∈ A, factor q) * ∏ q ∈ L, factor q :=
    Finset.prod_union hAL
  have hPA : (P0n : ℝ) / P0d ≤ ∏ q ∈ A, factor q := by
    rw [← P0_val]
    exact F1_window_lower A hA
  have hPApos : (0 : ℝ) < ∏ q ∈ A, factor q :=
    Finset.prod_pos (fun q hq => factor_pos_of_mem_W q (hA hq))
  have hPLnonneg : (0 : ℝ) ≤ ∏ q ∈ L, factor q :=
    Finset.prod_nonneg (fun q _ => factor_nonneg q)
  -- Step 4: P(L)·P0 ≤ P(S) ≤ Bs, hence P(L) ≤ Bs/P0 (cross-multiplied)
  have hcross : (∏ q ∈ L, factor q) * ((P0n : ℝ) / P0d) ≤ (BsNum : ℝ) / BsDen := by
    calc (∏ q ∈ L, factor q) * ((P0n : ℝ) / P0d)
        ≤ (∏ q ∈ L, factor q) * (∏ q ∈ A, factor q) :=
          mul_le_mul_of_nonneg_left hPA hPLnonneg
      _ = (∏ q ∈ A, factor q) * ∏ q ∈ L, factor q := mul_comm _ _
      _ = ∏ q ∈ A ∪ L, factor q := hunion.symm
      _ ≤ (BsNum : ℝ) / BsDen := hPSle
  exact (le_div_iff₀ P0_pos).mpr hcross


-- slice_t311.lean - GENERATED by gen_t311_slice.py (t311).
-- Part 1: t290_probe_pinned.lean VERBATIM (its import line stripped; the pinned
-- kit with real proofs). Part 2: t311 section - r=13 slice corollaries
-- (36*phi(m) = 13*m+1, 12 | m+1, phi = 4 mod 13, m = 11 mod 36) + the uniform
-- phi(m)/m identity over Q. Probe-first: probe_t311.lean RC=0 (r2 log).


/-!
# t290 probe - PINNED-TREE identities for the equation n + 1 = 3*phi(n)
# (H2 wall = step P9.R2.H2, attack vector (i) groundwork: exact-integer invariant
#  over the finitely branching pinned tree - formalizes the t82 banked structure
#  (desk note 2628375 / NOTES turn 82) from Python evidence into kernel-checked lemmas)

# Setup: n = r * m with r prime, r not dividing m, n squarefree, and
#   heq : n + 1 = 3 * phi(n).  Pin the TOP factor r; m = n / r carries the rest.
# Then (all identities verified EXACT in Python this turn, sympy polynomial division
#  of both claims by the equation gives quotient -1, remainder 0):
#   (1) phi(n) = (r - 1) * phi(m)                       [totient_mul + totient_prime]
#   (2) m < 3 * phi(m)                                  [subtraction safety: (r-1)*3phi = r*m+1 > r*m >= (r-1)*m]
#   (3) r * (3*phi(m) - m) = 3*phi(m) + 1               [the determining identity r*D = 3*phi(m)+1]
#   (4) (3*phi(m) - m) * (r - 1) = m + 1                [hence D | m+1 and r-1 = (m+1)/D]
#   (5) D := 3*phi(m) - m is odd (when phi(m) even, m odd) and >= 1
# With D := 3*phi(m) - m these are exactly the t82 facts: D | 3*phi(m)+1,
# r = (3*phi(m)+1)/D, r-1 = (m+1)/D - the pinned solution tree of desk note 2628375.
#
# Python evidence this turn (t290): the bare equation n+1 = 3*phi(n) has the single
# solution n = 2 up to 3*10^7 (excluded here: factor 2 < 7), and ZERO solutions with
# n % 96 = 95 - the equation is rigid exactly as the H2 wall says.
#
# Application (H2 context, next): r = n.primeFactors.max' (the top factor, in L since
# |L| >= 845), m = n / r, and the H2 hypotheses supply factor_ge_7 (factors >= 7, so
# m odd and phi(m) even for m > 1) plus mod4_parity as the tree filter. The identities
# below are the invariant backbone any exact-integer search over the pinned tree needs.

-/

open Nat

lemma pinned_totient (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m) :
    (r * m).totient = (r - 1) * m.totient := by
  have hcop : Coprime r m := (Nat.Prime.coprime_iff_not_dvd hr).mpr hrn
  rw [Nat.totient_mul hcop, Nat.totient_prime hr]

lemma pinned_eq_form (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (r - 1) * (3 * m.totient) = r * m + 1 := by
  have ht := pinned_totient r m hr hrn
  rw [ht] at heq
  have h : 3 * ((r - 1) * m.totient) = (r - 1) * (3 * m.totient) := by ring
  rw [h] at heq
  exact heq.symm

lemma pinned_three_phi_gt (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : m < 3 * m.totient := by
  have h1 := pinned_eq_form r m hr hrn heq
  have hr1 : 0 < r - 1 := by have := hr.two_le; omega
  have hle : (r - 1) * m ≤ r * m := Nat.mul_le_mul_right m (by omega)
  have hgt : r * m < (r - 1) * (3 * m.totient) := by omega
  have h2 : (r - 1) * m < (r - 1) * (3 * m.totient) := by omega
  exact Nat.lt_of_mul_lt_mul_left h2

lemma pinned_D_id_1 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    r * (3 * m.totient - m) = 3 * m.totient + 1 := by
  have h1 := pinned_eq_form r m hr hrn heq
  have hsub : r * (3 * m.totient - m) = r * (3 * m.totient) - r * m := by
    rw [Nat.mul_sub]
  have hrge : 1 ≤ r := hr.one_le
  have hrf : r * (3 * m.totient) = (r * m + 1) + 3 * m.totient := by
    have h1' : (r - 1) + 1 = r := Nat.sub_add_cancel hrge
    calc r * (3 * m.totient)
        = ((r - 1) + 1) * (3 * m.totient) := by rw [h1']
      _ = (r - 1) * (3 * m.totient) + 1 * (3 * m.totient) := by rw [Nat.add_mul]
      _ = (r - 1) * (3 * m.totient) + 3 * m.totient := by rw [one_mul]
      _ = (r * m + 1) + 3 * m.totient := by rw [h1]
  rw [hsub, hrf]
  have hre : (r * m + 1) + 3 * m.totient = r * m + (1 + 3 * m.totient) := by
    rw [Nat.add_assoc]
  rw [hre, Nat.add_sub_cancel_left]
  exact Nat.add_comm 1 (3 * m.totient)

lemma pinned_D_id_2 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (3 * m.totient - m) * (r - 1) = m + 1 := by
  have h1 := pinned_eq_form r m hr hrn heq
  have hr1 : 1 ≤ r := hr.one_le
  have hme : m ≤ r * m := by
    calc m = 1 * m := (Nat.one_mul m).symm
      _ ≤ r * m := Nat.mul_le_mul_right m hr1
  have hsub : (3 * m.totient - m) * (r - 1) = 3 * m.totient * (r - 1) - m * (r - 1) := by
    rw [Nat.sub_mul]
  have hcomm : 3 * m.totient * (r - 1) = (r - 1) * (3 * m.totient) := by ring
  have hmd : m * (r - 1) = r * m - m := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm m r]
  rw [hsub, hcomm, h1, hmd]
  omega

lemma pinned_D_dvd (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (3 * m.totient - m) ∣ m + 1 ∧ (3 * m.totient - m) ∣ 3 * m.totient + 1 := by
  have i2 := pinned_D_id_2 r m hr hrn heq
  have i1 := pinned_D_id_1 r m hr hrn heq
  constructor
  · exact ⟨r - 1, i2.symm⟩
  · exact ⟨r, i1.symm.trans (Nat.mul_comm r (3 * m.totient - m))⟩

lemma pinned_D_odd (m : ℕ) (hle : m ≤ 3 * m.totient) (hphi : 2 ∣ m.totient)
    (hmodd : m % 2 = 1) : (3 * m.totient - m) % 2 = 1 := by
  obtain ⟨k, hk⟩ := hphi
  omega

lemma pinned_D_pos (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : 1 ≤ 3 * m.totient - m := by
  have hgt := pinned_three_phi_gt r m hr hrn heq
  omega

/-!
# t311 SECTION - r = 13 SLICE corollaries + UNIFORM phi/m identity (kernelized).
# t310 wall-analysis NEXT item 1. All four proof patterns probe-validated FIRST
# (probe_t311.lean, RC=0 zero warnings, compile_probe_t311_r2.log; kit stubbed
# as axioms there per the pattern-probe lesson). Real kit proofs below via the
# verbatim t290 pinned lemmas (pinned_D_id_1/2).
# Math (exact, t310): D := 3*phi(m) - m; pinned_D_id_1: r*D = 3*phi(m)+1;
# pinned_D_id_2: D*(r-1) = m+1. r = 13 => 13*(3phi - m) = 3phi + 1
#   => 39phi - 13m = 3phi + 1 => 36phi = 13m + 1. Consistency: then
#   D = 3phi - m = (m+1)/12 (pinned_D_id_2 slice), so the r=13 slice forces
#   12 | m+1 - a rigid surface the wall census (t310: D | m+1 kills ALL
#   999,999 candidates) intersects: 12 | m+1 AND D = (m+1)/12 AND 3*phi(m) = m+D.
# Congruences (omega): 36 = 10 mod 13, 10*4 = 40 = 1 mod 13 => phi(m) = 4 mod 13;
# 13*25 = 325 = 1 mod 36 => m = -25 = 11 mod 36.
# Uniform identity over Q (valid for ALL r >= 2 including r = 13): cross-multiplied,
#   3*phi(m)*(r-1) - m*r - 1 = (3*phi(m) - m)*(r-1) - (m+1) = 0   [pinned_D_id_2],
# i.e. phi(m)/m = r/(3(r-1)) + 1/(3*m*(r-1)) = 1/3 + D/(3m). The t310 branch
# windows (phi(m)/m <= 1670/5001 for r > 541) rest on this identity.
# hm : 0 < m is a hypothesis (denominator); the wall context has m >= 1667.
-/

open Nat

lemma slice13_36phi (m : ℕ) (hrn : ¬ (13 : ℕ) ∣ m)
    (heq : 13 * m + 1 = 3 * (13 * m).totient) :
    36 * m.totient = 13 * m + 1 := by
  have i1 := pinned_D_id_1 13 m (by decide) hrn heq
  omega

lemma slice13_D_dvd (m : ℕ) (hrn : ¬ (13 : ℕ) ∣ m)
    (heq : 13 * m + 1 = 3 * (13 * m).totient) :
    (12 : ℕ) ∣ m + 1 := by
  have i2 := pinned_D_id_2 13 m (by decide) hrn heq
  exact ⟨3 * m.totient - m, by omega⟩

lemma slice13_phi_mod13 (m : ℕ) (h : 36 * m.totient = 13 * m + 1) :
    m.totient % 13 = 4 := by omega

lemma slice13_m_mod36 (m : ℕ) (h : 36 * m.totient = 13 * m + 1) :
    m % 36 = 11 := by omega

lemma slice_uniform_identity (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m) (hm : 0 < m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (m.totient : ℚ) / (m : ℚ)
      = (r : ℚ) / (3 * ((r : ℚ) - 1)) + 1 / (3 * (m : ℚ) * ((r : ℚ) - 1)) := by
  have hlt := pinned_three_phi_gt r m hr hrn heq
  have hle : m ≤ 3 * m.totient := by omega
  have hr1n : 1 ≤ r := by have := hr.two_le; omega
  have i2 := pinned_D_id_2 r m hr hrn heq
  have key : (3 * (m.totient : ℚ) - (m : ℚ)) * ((r : ℚ) - 1) = (m : ℚ) + 1 := by
    have e1 : ((3 * m.totient - m : ℕ) : ℚ) = 3 * (m.totient : ℚ) - (m : ℚ) := by
      rw [Nat.cast_sub hle, Nat.cast_mul]; push_cast; ring
    have e2 : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
      rw [Nat.cast_sub hr1n, Nat.cast_one]
    have kc := congrArg (fun n : ℕ => (n : ℚ)) i2
    rw [Nat.cast_mul, e1, e2, Nat.cast_add, Nat.cast_one] at kc
    exact kc
  have hm0 : (m : ℚ) ≠ 0 := by
    have h0 : (0 : ℚ) < m := by exact_mod_cast hm
    linarith
  have hr1 : (r : ℚ) - 1 ≠ 0 := by
    have h2 : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr.two_le
    linarith
  field_simp
  linear_combination key

/-!
# t312 SECTION - wall invariants beyond the t311 slice + census cross-checked.
# All 9 patterns probe-validated FIRST (probe_t312.lean, RC=0 zero warnings,
# compile_probe_t312_r2.log; kit + slice stubbed as axioms there per the
# pattern-probe lesson). Real proofs below: kit = t290 pinned lemmas (part 1),
# slice lemmas = t311 section (part 2). Mathlib names verified this turn:
#   Nat.totient_even (hn : 2 < n) : Even n.totient  [Data/Nat/Totient.lean:123]
#   even_iff_two_dvd : Even a <-> 2 | a             [Algebra/Ring/Parity.lean:80]
#   Nat.totient_zero : phi 0 = 0                    [Data/Nat/Totient.lean:44]
#
# (1) wall_D_not3 / wall_D_ge_5: D := 3*phi(m) - m is NEVER divisible by 3
#   (3 | D => D | 3*phi(m)+1 via pinned_D_dvd => 3 | 1), so with D odd
#   (pinned_D_odd) and D >= 3 (wall hyp) we get D >= 5. Tightens the t310
#   branch windows: m = D(r-1)-1 >= 5*556-1 = 2779 for r >= 557 (was 1667
#   at D=3); phi(m)/m <= 1/3 + 5/8337 = 928/2779 (was 1670/5001) - exact
#   rationals cross-checked in t312_windows.py; the window moves by ~4e-7
#   relative, the 0.0498-vs-0.0516 census-threshold gap is STRUCTURAL.
# (2) r=13 slice upgrades: D odd + 12D = m+1 => m = 11 mod 24; CRT with
#   m = 11 mod 36 (slice13_m_mod36) => m = 11 mod 72; and the GENERAL census
#   fact: m = 11 mod 36 => D = 1 mod 6 (t312_census.json: ALL 277,778 slice
#   candidates <= 1e7 have D % 6 = 1; 1e8 run pending). D >= 5 then gives
#   D >= 7 on the slice (D = 1 mod 6 excludes 5).
# (3) slice_hm_auto: 0 < m from heq ALONE (m = 0 => heq : 1 = 0 via
#   Nat.totient_zero) - slice_uniform_identity_auto drops the hm hypothesis.
# Census context (t312_census.json / t312_census_1e8.json): odd m in [3,1e7]:
#   D | m+1 ZERO hits (t310 2e6 boundary reproduced exactly: 999,999 with
#   D >= 3); D >= 3 holds for ALL 4,999,999 odd m >= 3 (first possible
#   failure: odd primorial-8 m = 111,546,435, phi = 36,495,360, D truncates
#   to 0); D even ZERO (pinned_D_odd cross-checked at scale); slice identity
#   36*phi = 13m+1 ZERO hits over m = 11 mod 36.
-/

-- (1) 3 never divides D (no extra hypotheses: pinned_D_id_1's rhs shape)
lemma wall_D_not3 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    ¬ (3 : ℕ) ∣ 3 * m.totient - m := by
  intro h3
  have hdvd := (pinned_D_dvd r m hr hrn heq).2
  have h3d : 3 ∣ 3 * m.totient + 1 := Nat.dvd_trans h3 hdvd
  obtain ⟨k, hk⟩ := h3d
  omega

-- (2) D >= 5 (odd + not-3-divisible + >= 3)
lemma wall_D_ge_5 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hm3 : 3 ≤ m) (hmodd : m % 2 = 1)
    (hd3 : 3 ≤ 3 * m.totient - m) :
    5 ≤ 3 * m.totient - m := by
  have hgt := pinned_three_phi_gt r m hr hrn heq
  have hle : m ≤ 3 * m.totient := by omega
  have h2m : 2 < m := by omega
  have hphi : 2 ∣ m.totient := even_iff_two_dvd.mp (totient_even h2m)
  have hdodd : (3 * m.totient - m) % 2 = 1 := pinned_D_odd m hle hphi hmodd
  have hne : 3 * m.totient - m ≠ 3 := by
    intro h
    have hD3 : 3 ∣ 3 * m.totient - m := by omega
    exact wall_D_not3 r m hr hrn heq hD3
  omega

-- (3) r=13 slice: D odd
lemma slice13_D_odd (m : ℕ) (hrn : ¬ (13 : ℕ) ∣ m)
    (heq : 13 * m + 1 = 3 * (13 * m).totient) :
    (3 * m.totient - m) % 2 = 1 := by
  have h36 : 36 * m.totient = 13 * m + 1 := by
    have i1 := pinned_D_id_1 13 m (by decide) hrn heq
    omega
  have h2m : 2 < m := by omega
  have hphi : 2 ∣ m.totient := even_iff_two_dvd.mp (totient_even h2m)
  have hodd : m % 2 = 1 := by omega
  have hle : m ≤ 3 * m.totient := by omega
  exact pinned_D_odd m hle hphi hodd

-- (4) r=13 slice: m = 11 mod 24 (D odd + 12D = m+1)
lemma slice13_m_mod24 (m : ℕ) (hrn : ¬ (13 : ℕ) ∣ m)
    (heq : 13 * m + 1 = 3 * (13 * m).totient) :
    m % 24 = 11 := by
  have hdodd := slice13_D_odd m hrn heq
  have i2 : (3 * m.totient - m) * 12 = m + 1 := by
    have j := pinned_D_id_2 13 m (by decide) hrn heq
    omega
  omega

-- (5) r=13 slice: m = 11 mod 72 (CRT with slice13_m_mod36)
lemma slice13_m_mod72 (m : ℕ) (h36 : 36 * m.totient = 13 * m + 1)
    (h24 : m % 24 = 11) : m % 72 = 11 := by omega

-- (6) GENERAL: m = 11 mod 36 => D = 1 mod 6 (census-verified on ALL 277,778
-- candidates <= 1e7; hle automatic in wall contexts via pinned_three_phi_gt)
lemma mod36_D_mod6 (m : ℕ) (hle : m ≤ 3 * m.totient) (h : m % 36 = 11) :
    (3 * m.totient - m) % 6 = 1 := by
  have h2m : 2 < m := by omega
  have hphi : 2 ∣ m.totient := even_iff_two_dvd.mp (totient_even h2m)
  have hodd : m % 2 = 1 := by omega
  have hdodd : (3 * m.totient - m) % 2 = 1 := pinned_D_odd m hle hphi hodd
  omega

lemma slice13_D_mod6 (m : ℕ) (h36 : 36 * m.totient = 13 * m + 1) :
    (3 * m.totient - m) % 6 = 1 := by
  have hle : m ≤ 3 * m.totient := by omega
  have h36m : m % 36 = 11 := by omega
  exact mod36_D_mod6 m hle h36m

-- (7) 0 < m automatic (drops the hm hypothesis of slice_uniform_identity)
lemma slice_hm_auto (r m : ℕ) (_hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : 0 < m := by
  by_contra h
  have h0 : m = 0 := by omega
  subst h0
  simp only [Nat.zero_add, Nat.totient_zero, mul_zero] at heq
  omega

lemma slice_uniform_identity_auto (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (m.totient : ℚ) / (m : ℚ)
      = (r : ℚ) / (3 * ((r : ℚ) - 1)) + 1 / (3 * (m : ℚ) * ((r : ℚ) - 1)) :=
  slice_uniform_identity r m hr hrn (slice_hm_auto r m hr hrn heq) heq

/-!
# t313 SECTION - MOD-3 ELIMINATION + UNCONDITIONAL D-SPLIT (kernelized).
# All 7 patterns probe-validated FIRST (probe_t313.lean RC=0 zero warnings r2;
# compile_probe_t313_r1.log preserves the one error class: omega abstracts the
# PRODUCT (3*phi-m)*(r-1) as an opaque atom, so hD1 : D = 1 must be REWRITTEN
# into pinned_D_id_2 before omega sees it - rewrite, one_mul, then linear).
# Math: D := 3*phi(m) - m; wall context (r prime, r not-dvd m, r*m+1 = 3*phi(r*m)).
# (1) D = -m (mod 3) always (3*phi = 0 mod 3), so 3 | m => 3 | D => (pinned_D_dvd).2
#     3 | 3*phi+1 => 3 | 1: contradiction. Hence m not= 0 mod 3 - NEW, kills the
#     3 | m sub-branch of the wall surface outright (wall_m_not_dvd_3).
# (2) D odd (pinned_D_odd) + D >= 1 (pinned_three_phi_gt) + D != 3 (wall_D_not3)
#     => UNCONDITIONAL dichotomy D = 1 or D >= 5 (wall_D_split; t312's
#     wall_D_ge_5 needed hd3 : 3 <= D as a hypothesis - now discharged).
# (3) D = 1 => r = m + 2 AND 3*phi(m) = m + 1 AND m = 2 mod 3 (wall_D_eq_1_forces):
#     the rigid TWIN branch (r = m+2 prime, phi(m) = (m+1)/3). Census: zero D = 1
#     for odd m <= 2e8 (t313_census.py); ratio argument (t313_twin_bound.py, exact
#     Fractions): twin branch forces m >= 111,546,435 (odd primorial-8: <= 7
#     distinct odd prime factors => phi/m >= 0.34205 > 1/3 + 1/(3m) for m >= 39).
# (4) D >= 5 => m + 1 = D*(r-1) >= 5*(r-1) (wall_D_ge_5_m_lower, via
#     Nat.mul_le_mul_right; omega only rewrites the shared product atom):
#     m >= 5r - 6 for EVERY wall solution (t312 had this only as a hand note
#     at r >= 557).
# (5) Congruence closure: D % 6 in {1, 5} (wall_D_mod6_cases) and m % 6 in {1, 5}
#     (wall_m_mod6_cases) - the general form of t312's mod36_D_mod6 / slice facts.
# wall_dichotomy is the merge-ready normal form of the wall surface:
#   TWIN branch (D = 1, r = m+2, 3phi = m+1, m = 2 mod 3)
#   OR MAIN branch (D >= 5, m >= 5(r-1)-1, D = 1/5 mod 6, m = 1/5 mod 6).
-/

lemma wall_three_phi_eq_m_add_D (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    3 * m.totient = m + (3 * m.totient - m) := by
  have hgt := pinned_three_phi_gt r m hr hrn heq
  omega

lemma wall_D_dvd_mplus1 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (3 * m.totient - m) ∣ m + 1 :=
  (pinned_D_dvd r m hr hrn heq).1

lemma wall_m_not_dvd_3 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : ¬ 3 ∣ m := by
  intro h3m
  obtain ⟨t, ht⟩ := h3m
  have h3D : 3 ∣ 3 * m.totient - m := ⟨m.totient - t, by omega⟩
  have h3d : 3 ∣ 3 * m.totient + 1 :=
    Nat.dvd_trans h3D (pinned_D_dvd r m hr hrn heq).2
  obtain ⟨k, hk⟩ := h3d
  omega

lemma wall_m_mod3_cases (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : m % 3 = 1 ∨ m % 3 = 2 := by
  have h := wall_m_not_dvd_3 r m hr hrn heq
  have h0 : m % 3 ≠ 0 := by intro hc; apply h; exact ⟨m / 3, by omega⟩
  omega

lemma wall_m_mod6_cases (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hmodd : m % 2 = 1) :
    m % 6 = 1 ∨ m % 6 = 5 := by
  have h3 := wall_m_not_dvd_3 r m hr hrn heq
  have h0 : m % 3 ≠ 0 := by intro hc; apply h3; exact ⟨m / 3, by omega⟩
  omega

lemma wall_D_mod3_eq (m : ℕ) (hle : m ≤ 3 * m.totient) :
    (3 * m.totient - m) % 3 = (3 - m % 3) % 3 := by omega

lemma wall_D_mod6_cases (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hm3 : 3 ≤ m) (hmodd : m % 2 = 1) :
    (3 * m.totient - m) % 6 = 1 ∨ (3 * m.totient - m) % 6 = 5 := by
  have hgt := pinned_three_phi_gt r m hr hrn heq
  have hle : m ≤ 3 * m.totient := by omega
  have h2m : 2 < m := by omega
  have hphi : 2 ∣ m.totient := even_iff_two_dvd.mp (totient_even h2m)
  have hdodd : (3 * m.totient - m) % 2 = 1 := pinned_D_odd m hle hphi hmodd
  have hD3 : (3 * m.totient - m) % 3 ≠ 0 := by
    intro hc
    exact wall_D_not3 r m hr hrn heq ⟨(3 * m.totient - m) / 3, by omega⟩
  omega

lemma wall_D_split (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hm3 : 3 ≤ m) (hmodd : m % 2 = 1) :
    3 * m.totient - m = 1 ∨ 5 ≤ 3 * m.totient - m := by
  have hgt := pinned_three_phi_gt r m hr hrn heq
  have hle : m ≤ 3 * m.totient := by omega
  have h2m : 2 < m := by omega
  have hphi : 2 ∣ m.totient := even_iff_two_dvd.mp (totient_even h2m)
  have hdodd : (3 * m.totient - m) % 2 = 1 := pinned_D_odd m hle hphi hmodd
  have hne : 3 * m.totient - m ≠ 3 := by
    intro hD3
    exact wall_D_not3 r m hr hrn heq ⟨1, by omega⟩
  have hpos : 1 ≤ 3 * m.totient - m := by omega
  omega

lemma wall_D_eq_1_forces (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient)
    (hD1 : 3 * m.totient - m = 1) :
    r = m + 2 ∧ 3 * m.totient = m + 1 ∧ m % 3 = 2 := by
  have i2 := pinned_D_id_2 r m hr hrn heq
  rw [hD1] at i2
  simp only [one_mul] at i2
  have hgt := pinned_three_phi_gt r m hr hrn heq
  have h3phi : 3 * m.totient = m + 1 := by omega
  have hm3 : m % 3 = 2 := by omega
  exact ⟨by omega, h3phi, hm3⟩

lemma wall_D_ge_5_m_lower (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient)
    (hd5 : 5 ≤ 3 * m.totient - m) : m + 1 ≥ 5 * (r - 1) := by
  have i2 := pinned_D_id_2 r m hr hrn heq
  have h := Nat.mul_le_mul_right (r - 1) hd5
  omega

lemma wall_dichotomy (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hm3 : 3 ≤ m) (hmodd : m % 2 = 1) :
    (3 * m.totient - m = 1 ∧ r = m + 2 ∧ 3 * m.totient = m + 1 ∧ m % 3 = 2) ∨
      ((5 ≤ 3 * m.totient - m ∧ m + 1 ≥ 5 * (r - 1)) ∧
        ((3 * m.totient - m) % 6 = 1 ∨ (3 * m.totient - m) % 6 = 5) ∧
        (m % 6 = 1 ∨ m % 6 = 5)) := by
  rcases wall_D_split r m hr hrn heq hm3 hmodd with h1 | h5
  · obtain ⟨hr2, h3phi, hm3'⟩ := wall_D_eq_1_forces r m hr hrn heq h1
    exact Or.inl ⟨h1, hr2, h3phi, hm3'⟩
  · exact Or.inr ⟨⟨h5, wall_D_ge_5_m_lower r m hr hrn heq h5⟩,
      wall_D_mod6_cases r m hr hrn heq hm3 hmodd,
      wall_m_mod6_cases r m hr hrn heq hmodd⟩

-- ============================================================================
-- # t314 SECTION - r=547 hmut exclusion + branch-window n >= 10^6 facts
-- (mass_upper numerator condition AUTOMATIC in both D branches) + coverage
-- corollaries (2 not | m odd; 3 not | r*m). Probe: probe_t314.lean r3 RC=0
-- zero warnings (r1 classes banked: decide-recursion x14 -> norm_num path;
-- Nat.prime_eq_two_or_odd -> hr.eq_two_or_odd dot notation; push_neg
-- deprecated -> omega-derived bound; unused hr557 binder in prod_not_dvd_3
-- -> dropped, omega kills 3 = r via heq mod 3 alone - stronger lemma).
-- Exact arithmetic pre-verified (t314_product_bound.json): Pu = Bs/P0 EXACT;
-- (n+1)/(3n) <= Bs <=> n >= 10^6 EXACT (equality at 10^6); MAIN n_min =
-- 557*2779 = 1,547,903 (margin 547,903, monotone in r); TWIN n_min =
-- 111,546,437*111,546,435 = 12,442,607,384,302,095; 13/36 > Bs EXACT (the
-- m-world (13/12)-route can never reach Pu - the t312 "structural gap
-- 0.001841" was an m-world normalization artifact; the n-world mass_upper
-- route of t304 bypasses it); r=547 prime with 547 % 13 = 1 and the ONLY
-- prime in (541,557); all of [542,556]\{547} composite; 71 primes in
-- [557,1023], 72 in [542,1023] (difference = {547}).
-- ============================================================================

-- r=547 is excluded by hmut: 547 = 42*13+1 is 1 mod 13, and hmut forbids
-- b % a = 1 between prime factors when a = 13 (h13). Kernelizes the t310
-- branch-window note "r >= 557 since 547 = 42*13+1 excluded by L1".
lemma wall_r_ne_547 (n r : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ a ∈ n.primeFactors, ∀ b ∈ n.primeFactors, b % a ≠ 1)
    (hrF : r ∈ n.primeFactors) : r ≠ 547 := by
  intro h
  subst h
  exact hmut 13 h13 547 hrF (by decide)

-- The 541 -> 557 bridge: 547 is the ONLY prime in (541, 557); every other
-- integer in [542,556] is composite (norm_num per case; the decide variant
-- hits maximum recursion depth - probe r1 evidence, 14 errors).
lemma wall_r547_bridge (r : ℕ) (hr : r.Prime) (h541 : 541 < r) (hne : r ≠ 547) :
    557 ≤ r := by
  by_contra h
  have hle : r ≤ 556 := by omega
  interval_cases r
  all_goals first
    | exact hne rfl
    | exact absurd hr (by norm_num)

-- Assembly: full kernel form of the t310 branch-range justification - the
-- t312/t313 "honest residual" cap 2734/8187 at r=547 is never needed.
lemma wall_r_ge_557 (n r : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ a ∈ n.primeFactors, ∀ b ∈ n.primeFactors, b % a ≠ 1)
    (hrF : r ∈ n.primeFactors) (hr : r.Prime) (h541 : 541 < r) : 557 ≤ r :=
  wall_r547_bridge r hr h541 (wall_r_ne_547 n r h13 hmut hrF)

-- MAIN branch (D >= 5) concrete m bound: feeds off kernel wall_D_ge_5_m_lower
-- (m + 1 >= 5*(r-1)); at r >= 557 this gives m >= 5*556-1 = 2779.
lemma wall_main_m_ge_2779 (r m : ℕ) (hr557 : 557 ≤ r) (hlow : m + 1 ≥ 5 * (r - 1)) :
    2779 ≤ m := by
  omega

-- mass_upper (t304 kernel) numerator condition n >= 10^6, MAIN branch:
-- n = r*m >= 557*2779 = 1,547,903 (exact margin 547,903; n(r) monotone -
-- t314_product_bound.json). With the A-subset-W coverage condition this
-- yields P(L) <= Pu for the leaf's large-prime set.
lemma wall_main_n_ge_million (r m : ℕ) (hr557 : 557 ≤ r) (hm : 2779 ≤ m) :
    1000000 ≤ r * m :=
  le_trans (by norm_num : 1000000 ≤ 557 * 2779) (Nat.mul_le_mul hr557 hm)

-- TWIN branch (D = 1, r = m+2 by wall_D_eq_1_forces, m >= 111,546,435 by
-- the t313 exact-Fractions twin bound): n = m*(m+2) >= 111,546,435 *
-- 111,546,437 - numerator condition automatic with enormous margin.
lemma wall_twin_n_ge_million (m : ℕ) (hm : 111546435 ≤ m) :
    1000000 ≤ (m + 2) * m := by
  have h1 : 111546437 ≤ m + 2 := by omega
  exact le_trans (by norm_num : 1000000 ≤ 111546437 * 111546435) (Nat.mul_le_mul h1 hm)

-- Coverage fact (a1) for A-subset-W: m is odd in the MAIN branch (r >= 557
-- is odd, r-1 even, D*(r-1) = m+1 even via pinned_D_id_2). Gives 2 ∤ n = r*m.
lemma wall_main_m_odd (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hr557 : 557 ≤ r) : m % 2 = 1 := by
  have i2 := pinned_D_id_2 r m hr hrn heq
  have hro : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with h2' | hodd
    · omega
    · exact hodd
  have hd2 : 2 ∣ r - 1 := by omega
  have h2prod : 2 ∣ (3 * m.totient - m) * (r - 1) := hd2.mul_left _
  rw [i2] at h2prod
  omega

-- Coverage fact (a2): 3 ∤ r*m with NO side condition (probe r3: the hr557
-- binder was unused - omega kills 3 = r through heq mod 3 alone: r = 3 gives
-- 3m+1 = 3*phi => 1 = 0 mod 3). With (a1): 2,3 ∤ n - the W-side of the
-- coverage condition (W starts at 7; the E13-exclusion IS hmut; the 5-divisibility
-- and the [542,1023] prime-factor profiles remain the open coverage attack).
lemma wall_main_prod_not_dvd_3 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : ¬ 3 ∣ r * m := by
  intro h
  have h3m : ¬ 3 ∣ m := wall_m_not_dvd_3 r m hr hrn heq
  have h3r : ¬ 3 ∣ r := by
    intro h3r
    have := (Nat.dvd_prime hr).mp h3r
    omega
  rcases (Nat.prime_three.dvd_mul).mp h with h3r' | h3m'
  · exact h3r h3r'
  · exact h3m h3m'

-- ============================================================================
-- # t315 SECTION - COVERAGE PACKAGE (L'-route): A subset-of W + the product
-- bound INSTANTIATED from the LEAF's own hypotheses. MILESTONE: the t309
-- "single literature-side hypothesis" (the product bound over the large-prime
-- set) is DISCHARGED on the L'-route - wall_mass_upper_Lp is mass_upper
-- instantiated with A := wallA n, L := wallLp n from: odd n (n % 96 = 95),
-- not-3|n, not-5|n, squarefree, 13 in S, hmut, and the 244-count (the
-- n >= 10^6 route). The census (t307 ValidPrime = prime ^ 541 < q ^
-- q % 13 != 1) runs on L' = S cap (541,inf), NOT on largeP - so the
-- [542,1023] middle-window condition is NOT needed on this route
-- (largeP-based census_of_leaf_prod still needs it; quantified: 6 of the 72
-- primes in [542,1023] are hmut-killed - 547 (t314) + the five [557,1023]
-- primes 599 = 46*13+1, 677 = 52*13+1, 859 = 66*13+1, 911 = 70*13+1,
-- 937 = 72*13+1, all 1 mod 13 (t315_precheck.json); 66 remain).
-- Probe: probe_t315.lean r1 RC=0 ZERO WARNINGS first compile (21 s total
-- incl. the 535-case interval_cases; omega handles m/5 by literal).
-- Names pinned against Mathlib v4.33.1: Finset.prod_le_prod',
-- Finset.prod_le_prod_of_subset_of_one_le', Finset.prod_const,
-- Nat.pow_le_pow_right, Nat.dvd_of_mem_primeFactors,
-- Nat.prime_of_mem_primeFactors, Squarefree.squarefree_of_dvd (hdvd first),
-- Nat.prod_primeFactors_of_squarefree, Nat.totient_mul_prod_primeFactors,
-- mul_right_cancel₀, Nat.cast_sub, Nat.cast_prod.
-- ============================================================================

def wallA (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun q => 7 ≤ q ∧ q ≤ 541)
def wallLp (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun q => 541 < q)

-- generic hmut mod-13 kill: generalizes wall_r_ne_547 to ANY q = 1 mod 13
-- (the five mid-window primes below + E13 are all instances).
lemma wall_not_mem_of_mod13 (n q : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (hq13 : q % 13 = 1) : q ∉ n.primeFactors := by
  intro hqF
  exact hmut 13 h13 q hqF hq13

-- W membership: the finite characterization check (W = primes [7,541] minus
-- E13 - EXACT in t315_precheck.json; W_spec in the t304 slice is the other
-- direction). 535 interval_cases, per-case: decide for W members, absurd
-- hq13 for the 1-mod-13 residues, absurd hqP (norm_num) for composites.
lemma wall_mem_W (q : ℕ) (hq7 : 7 ≤ q) (hq541 : q ≤ 541)
    (hqP : q.Prime) (hq13 : q % 13 ≠ 1) : q ∈ W := by
  interval_cases q
  all_goals first
    | decide
    | exact absurd hq13 (by decide)
    | exact absurd hqP (by norm_num)

-- coverage (b): A subset-of W (from hmut + the filter predicate alone).
lemma wall_cov_A_subset_W (n : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1) :
    wallA n ⊆ W := by
  intro q hq
  simp only [wallA, Finset.mem_filter] at hq
  obtain ⟨hqF, hq7, hq541⟩ := hq
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hqF
  have hq13 : q % 13 ≠ 1 := fun h => wall_not_mem_of_mod13 n q h13 hmut h hqF
  exact wall_mem_W q hq7 hq541 hqP hq13

-- coverage (a): the split S = A u L' needs 2,3,5 not | n (leaf: n % 96 = 95
-- gives odd; h3; h5). Prime factors of n are then >= 7 (eq_two_or_odd +
-- omega with the three exclusions).
lemma wall_cov_split (n : ℕ) (hodd : n % 2 = 1) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    n.primeFactors = wallA n ∪ wallLp n := by
  simp only [wallA, wallLp]
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · intro hqF
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hqF
    have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hqF
    have hq2 : q ≠ 2 := by
      intro h
      subst h
      have := Nat.mod_eq_zero_of_dvd hqd
      omega
    have hq3 : q ≠ 3 := by
      intro h
      subst h
      exact h3 hqd
    have hq5 : q ≠ 5 := by
      intro h
      subst h
      exact h5 hqd
    have hro : q % 2 = 1 := by
      rcases hqP.eq_two_or_odd with h2' | ho
      · omega
      · exact ho
    have hq7 : 7 ≤ q := by
      have h2q : 2 ≤ q := hqP.two_le
      omega
    by_cases h541 : q ≤ 541
    · exact Or.inl ⟨hqF, hq7, h541⟩
    · exact Or.inr ⟨hqF, by omega⟩
  · intro h
    rcases h with ⟨h, -, -⟩ | ⟨h, -⟩
    · exact h
    · exact h

lemma wall_cov_disjoint (n : ℕ) : Disjoint (wallA n) (wallLp n) := by
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  simp only [wallA, wallLp, Finset.mem_filter] at hq1 hq2
  omega

-- squarefree Euler product (mass_upper's hn): n = prod_{A u L'} q.
lemma wall_cov_prod (n : ℕ) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    n = ∏ q ∈ wallA n ∪ wallLp n, q := by
  rw [← wall_cov_split n hodd h3 h5]
  exact (Nat.prod_primeFactors_of_squarefree hsq).symm

-- totient Euler product over reals (mass_upper's hphi): via
-- Nat.totient_mul_prod_primeFactors + squarefree cancellation, then the
-- split rewrite (h3/h5 enter there; n ≠ 0 comes from hodd alone).
lemma wall_cov_phi (n : ℕ) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    (n.totient : ℝ) = ∏ q ∈ wallA n ∪ wallLp n, ((q : ℝ) - 1) := by
  have hn0 : n ≠ 0 := by omega
  have h1 := Nat.totient_mul_prod_primeFactors n
  have h2 := Nat.prod_primeFactors_of_squarefree hsq
  rw [h2] at h1
  have hphi : n.totient = ∏ p ∈ n.primeFactors, (p - 1) :=
    mul_right_cancel₀ hn0 (h1.trans (Nat.mul_comm n _))
  have hcast : (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    calc (n.totient : ℝ)
        = ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast hphi
      _ = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
          rw [Nat.cast_prod]
          apply Finset.prod_congr rfl
          intro p hp
          have hp1 : 1 ≤ p := by
            have := (Nat.prime_of_mem_primeFactors hp).two_le
            omega
          rw [Nat.cast_sub hp1, Nat.cast_one]
  rw [wall_cov_split n hodd h3 h5] at hcast
  exact hcast

-- n >= 10^6 from the 244-count (the t304 header claim, kernelized):
-- n = prod_S >= prod_largeP >= 1024^244 >= 1024^2 > 10^6.
lemma wall_n_ge_million_of_244 (n : ℕ) (hsq : Squarefree n)
    (hbig : 244 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card) :
    1000000 ≤ n := by
  have hsub : n.primeFactors.filter (fun q => 1024 ≤ q) ⊆ n.primeFactors :=
    Finset.filter_subset _ _
  have hpoint : ∀ q ∈ n.primeFactors.filter (fun q => 1024 ≤ q),
      (1024 : ℕ) ≤ q := fun q hq => (Finset.mem_filter.mp hq).2
  have hpl : ∏ q ∈ n.primeFactors.filter (fun q => 1024 ≤ q), (1024 : ℕ)
      ≤ ∏ q ∈ n.primeFactors.filter (fun q => 1024 ≤ q), q :=
    Finset.prod_le_prod' hpoint
  have hpc : ∏ q ∈ n.primeFactors.filter (fun q => 1024 ≤ q), (1024 : ℕ)
      = (1024 : ℕ) ^ (n.primeFactors.filter (fun q => 1024 ≤ q)).card :=
    Finset.prod_const (1024 : ℕ)
  have h1 : (1024 : ℕ) ^ (n.primeFactors.filter (fun q => 1024 ≤ q)).card
      ≤ ∏ q ∈ n.primeFactors.filter (fun q => 1024 ≤ q), q := by
    rwa [hpc] at hpl
  have h2 : ∏ q ∈ n.primeFactors.filter (fun q => 1024 ≤ q), q
      ≤ ∏ q ∈ n.primeFactors, q :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub
      (fun q hqF _ => by
        have := (Nat.prime_of_mem_primeFactors hqF).two_le
        omega)
  have h3 : ∏ q ∈ n.primeFactors, q = n :=
    Nat.prod_primeFactors_of_squarefree hsq
  have h4 : (1024 : ℕ) ^ 244
      ≤ (1024 : ℕ) ^ (n.primeFactors.filter (fun q => 1024 ≤ q)).card :=
    Nat.pow_le_pow_right (by norm_num) hbig
  have h5 : (1000000 : ℕ) ≤ 1024 ^ 2 := by norm_num
  have h6 : (1024 : ℕ) ^ 2 ≤ 1024 ^ 244 :=
    Nat.pow_le_pow_right (by norm_num) (by norm_num)
  omega

-- THE MILESTONE: the product bound over L' = S cap (541,inf), instantiated
-- from the leaf's own hypotheses. For the leaf's H1: heq is the assumed
-- equation cast (exact_mod_cast from n + 1 = 3 * n.totient), hodd from
-- n % 96 = 95 (omega), hbig is the leaf's 244-count hypothesis.
theorem wall_mass_upper_Lp (n : ℕ) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (heq : (n : ℝ) + 1 = 3 * (n.totient : ℝ))
    (hbig : 244 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card) :
    ∏ q ∈ wallLp n, factor q ≤ (Pun : ℝ) / (Pud : ℝ) :=
  mass_upper (wallA n) (wallLp n) (wall_cov_disjoint n)
    (wall_cov_A_subset_W n h13 hmut) n
    (wall_cov_prod n hsq hodd h3 h5)
    (wall_cov_phi n hsq hodd h3 h5) heq
    (wall_n_ge_million_of_244 n hsq hbig)

-- equation-only mod-5 rigidity (L5-type, wall lane): if 5 | r*m with r ≠ 5
-- and 25 not | m, then (r-1)*phi(m/5) = 3 mod 5. Census filter for 5|n
-- candidates; with squarefree n (m | n squarefree => 25 not | m via
-- Squarefree.squarefree_of_dvd) this is the wall-lane L5.
lemma wall_five_rigidity (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hr5 : r ≠ 5)
    (h5 : 5 ∣ r * m) (h25 : ¬ 25 ∣ m) :
    ((r - 1) * (m / 5).totient) % 5 = 3 := by
  have h5r : ¬ 5 ∣ r := by
    intro h
    have := (Nat.dvd_prime hr).mp h
    omega
  have h5m : 5 ∣ m := (Nat.prime_five.dvd_mul.mp h5).resolve_left h5r
  obtain ⟨m5, hm5⟩ := h5m
  have h5m5 : ¬ 5 ∣ m5 := by
    intro h
    obtain ⟨k, hk⟩ := h
    exact h25 ⟨k, by rw [hm5, hk]; ring⟩
  have hcop : Nat.Coprime 5 m5 :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5m5
  have h5t : Nat.totient 5 = 4 := by
    rw [Nat.totient_prime Nat.prime_five]
  have hphi5 : m.totient = 4 * m5.totient := by
    rw [hm5, Nat.totient_mul hcop, h5t]
  have hm5d : m / 5 = m5 := by omega
  rw [hm5d]
  have ht := pinned_totient r m hr hrn
  rw [ht, hphi5] at heq
  have h : 5 * (r * m5) + 1 = 12 * ((r - 1) * m5.totient) := by
    rw [hm5] at heq
    linear_combination heq
  omega

-- t315 axiom profile evidence (expect subsets of [propext, Classical.choice,
-- Quot.sound]; no sorryAx)
#print axioms wall_mass_upper_Lp
#print axioms wall_five_rigidity
#print axioms wall_mem_W
#print axioms wall_cov_A_subset_W
