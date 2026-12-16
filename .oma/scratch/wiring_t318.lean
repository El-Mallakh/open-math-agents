-- wiring_t316.lean (t316) - L'-ROUTE CENSUS WIRING for leaf
-- oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.
-- = wall_t315.lean VERBATIM (import line stripped; 83 decls: t304 window
-- slice + wall_t314 kit + t315 coverage package incl. wall_mass_upper_Lp)
-- + wiring_t309.lean sections (t306 analysis + t307/t308 census/glue + t309
-- wiring; header/import stripped; the three colliding defs factor/Pun/Pud
-- DROPPED here - byte-identical copies in the t304 slice above win)
-- + t316 section (4 decls: valid_of_mem_wallLp, wallLp_ge_547,
-- wallLp_prod_pos, census_of_leaf_Lp = census with the product bound PROVED
-- from leaf hypotheses via wall_mass_upper_Lp - no literature-side
-- hypothesis anywhere in the census chain).
-- Deviations from pure verbatim: wiring header/import stripped; wiring-side
-- factor/Pun/Pud defs dropped (identical wall copies win); ONE rewrite
-- qualified (_root_.div_mul_div_comm - open-Nat bleed lesson, see the
-- provenance comment at the wiring section boundary).
-- Probe: probe_t316.lean (stubbed kit signatures as axioms; see compile
-- logs). Precheck: t316_precheck.json (all asserts clean). Pin: Mathlib
-- v4.33.1 (C:/fc/formal-conjectures, lake env lean).

import Mathlib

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

-- ============ wiring_t309.lean sections VERBATIM (from its line 13; header + import stripped;
-- factor/Pun/Pud defs DROPPED - the byte-identical copies in the t304 slice above win; uPu kept; ONE
-- rewrite QUALIFIED: div_mul_div_comm -> _root_. (open-Nat bleed resolves the bare name to
-- Nat.div_mul_div_comm, whose Nat-typed pattern cannot match the RD goal - r1 error
-- evidence: compile_wiring_t316_r1.log; standalone baseline RC=0: compile_wiring_t309_r2.log)) ============


set_option maxHeartbeats 800000

open Set Real

-- ============ Data (t304 literals, extracted programmatically - never hand-typed) ============




/-- u = (Pud - Pun)/Pun: -log(Pu) = log(1+u); Lemma B at this u certifies
-log(Pu) > (51607/10^6)*(25023/25000) via the quartic partial sum. -/
noncomputable def uPu : ℝ := ((Pud:ℝ) - Pun)/(Pun:ℝ)


-- ============ Lemma A (psi-monotonicity, Route B core) ============

/-- **Lemma A**: for x in (0,1), -log(1-x) <= x + x^2/(2*(1-x)).
Per-prime use (x = 1/q, q >= 547): -log(1-1/q) <= (1/q)*(1 + 1/(2*(q-1)))
<= (1/q)*(1093/1092) <= (c/q) with c = 25023/25000.
Proof: psi(t) = t + t*t/(2*(1-t)) + log(1-t) has psi(0) = 0 and psi >= 0 on
Icc 0 x via monotoneOn_of_deriv_nonneg (convex_Icc; interior_Icc; the HasDerivAt
chain for psi' = t^2/(2*(1-t)^2) >= 0 uses hasDerivAt_id'/.mul/.div/.const_sub/
.log and `convert this using 1 <;> first | rfl | (simp only [Pi.mul_apply];
field_simp; ring)` - the rfl branch closes instance residuals by defeq). -/
theorem neg_log_one_sub_le (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    -Real.log (1-x) ≤ x + x^2/(2*(1-x)) := by
  have hder : ∀ t ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun s : ℝ => s + s*s/(2*(1-s)) + Real.log (1-s)) (t^2/(2*(1-t)^2)) t := by
    intro t ht
    have ht1' : (1:ℝ) - t ≠ 0 := by have := ht.2; linarith
    have hden : HasDerivAt (fun s : ℝ => (2:ℝ)*(1-s)) (-2) t := by
      have := ((hasDerivAt_id' (x := t)).const_sub (1:ℝ)).const_mul (2:ℝ)
      convert this using 1 <;> first | rfl | ring
    have hne : (2:ℝ)*(1-t) ≠ 0 := mul_ne_zero (by norm_num) ht1'
    have hfrac := ((hasDerivAt_id' (x := t)).mul (hasDerivAt_id' (x := t))).div hden hne
    have hlog := ((hasDerivAt_id' (x := t)).const_sub (1:ℝ)).log ht1'
    have := (hasDerivAt_id' (x := t)).add hfrac |>.add hlog
    convert this using 1 <;> first | rfl | (simp only [Pi.mul_apply]; field_simp; ring)
  have hmono : MonotoneOn (fun t : ℝ => t + t*t/(2*(1-t)) + Real.log (1-t)) (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) x) ?hcont ?hdiff ?hnn
    · have hne : ∀ t ∈ Icc (0:ℝ) x, (2:ℝ)*(1-t) ≠ 0 := by
        intro t ht; have : t ≤ x := ht.2
        have : (1:ℝ) - t ≠ 0 := by linarith
        exact mul_ne_zero (by norm_num) this
      have hne2 : ∀ t ∈ Icc (0:ℝ) x, (1:ℝ)-t ≠ 0 := by
        intro t ht; have : t ≤ x := ht.2; linarith
      exact ((continuousOn_id.add
        ((continuous_id.mul continuous_id).continuousOn.div
          ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn) hne)).add
        ((continuousOn_const.sub continuousOn_id).log hne2))
    · rw [interior_Icc]
      exact fun t ht => (hder t ⟨ht.1, by linarith [ht.2, hx1]⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hder t ⟨ht.1, by linarith [ht.2, hx1]⟩).deriv]
      exact div_nonneg (sq_nonneg _) (by positivity)
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) x := ⟨le_rfl, by linarith⟩
  have hxf : x ∈ Icc (0:ℝ) x := ⟨by linarith, le_rfl⟩
  have := hmono h0 hxf (by linarith)
  have hle : (0:ℝ) ≤ x + x*x/(2*(1-x)) + Real.log (1-x) := by simpa using this
  simp only [pow_two]
  linarith



-- ============ Lemma B (quartic lower bound for log(1+u)) ============

/-- **Lemma B**: for u >= 0, S4(u) := u - u^2/2 + u^3/3 - u^4/4 <= log(1+u).
g = log(1+t) - S4(t): g(0) = 0, g'(t) = t^4/(1+t) >= 0 on (0,infty) -> g monotone
on Icc 0 u. Kernel route to `neg_log_Pu_gt` below (S4 at u = (Pud-Pun)/Pun clears
the 0.05165447844... threshold with exact margin ~4.2e-7; S2 misses by 4.7e-5). -/
theorem log_one_add_ge (u : ℝ) (hu : 0 ≤ u) :
    u - u^2/2 + u^3/3 - u^4/4 ≤ Real.log (1+u) := by
  obtain hu0 | h0 := eq_or_lt_of_le hu
  · subst hu0
    simp
  · have hder : ∀ t ∈ Ioo (0:ℝ) u,
        HasDerivAt (fun s : ℝ => Real.log (1+s) - (s - s^2/2 + s^3/3 - s^4/4))
          (t^4/(1+t)) t := by
      intro t ht
      have hne : (1:ℝ) + t ≠ 0 := by have := ht.1; linarith
      have hlog := ((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id' (x := t))).log hne
      have hp2 := (hasDerivAt_pow 2 t).div_const (2:ℝ)
      have hp3 := (hasDerivAt_pow 3 t).div_const (3:ℝ)
      have hp4 := (hasDerivAt_pow 4 t).div_const (4:ℝ)
      have hpoly := ((hasDerivAt_id' (x := t)).sub hp2 |>.add hp3).sub hp4
      have := hlog.sub hpoly
      convert this using 1 <;> first | rfl | (simp only [Pi.add_apply, show (2:ℕ)-1 = 1 from rfl, show (3:ℕ)-1 = 2 from rfl, show (4:ℕ)-1 = 3 from rfl]; field_simp; ring)
    have hmono : MonotoneOn (fun t : ℝ => Real.log (1+t) - (t - t^2/2 + t^3/3 - t^4/4)) (Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) u) ?hcont ?hdiff ?hnn
      · have hne : ∀ t ∈ Icc (0:ℝ) u, (1:ℝ)+t ≠ 0 := by
          intro t ht; have : (0:ℝ) ≤ t := ht.1; linarith
        have hlogC : ContinuousOn (fun t : ℝ => Real.log (1+t)) (Icc 0 u) :=
          (continuousOn_const.add continuousOn_id).log hne
        have hpolyC : ContinuousOn (fun t : ℝ => t - t^2/2 + t^3/3 - t^4/4) (Icc 0 u) :=
          (by continuity : Continuous (fun t : ℝ => t - t^2/2 + t^3/3 - t^4/4)).continuousOn
        exact hlogC.sub hpolyC
      · rw [interior_Icc]
        exact fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hder t ht).deriv]
        exact div_nonneg (by positivity) (by linarith [ht.1])
    have h0' : (0:ℝ) ∈ Icc (0:ℝ) u := ⟨le_rfl, by linarith⟩
    have huf : u ∈ Icc (0:ℝ) u := ⟨by linarith, le_rfl⟩
    have := hmono h0' huf (by linarith)
    have hle : (0:ℝ) ≤ Real.log (1+u) - (u - u^2/2 + u^3/3 - u^4/4) := by simpa using this
    linarith



-- ============ Per-prime sharpened bound ============

theorem factor_ne_zero (q : ℕ) (hq : 547 ≤ q) : factor q ≠ 0 := by
  have hqR : (547:ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0:ℝ) < factor q := by
    simp only [factor]
    exact div_pos (by linarith) (by linarith)
  linarith

/-- **F3-sharp (per-factor)**: for q >= 547, log(factor q) >= -(25023/25000)*(1/q).
Chain: Lemma A at x = 1/q; 1/q + (1/q)^2/(2*(1-1/q)) = (1/q)*(1 + 1/(2*(q-1)))
(field_simp + ring); 1 + 1/(2*(q-1)) <= 1093/1092 (one_div_le_one_div_of_le from
q >= 547); 1093/1092 <= 25023/25000 (norm_num, margin 29/6825000). -/
theorem factor_log_bound_sharp (q : ℕ) (hq : 547 ≤ q) :
    Real.log (factor q) ≥ -(25023/25000 : ℝ) * (1/(q:ℝ)) := by
  have hqR : (547:ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0:ℝ) < q := by linarith
  have hq0 : (q:ℝ) ≠ 0 := ne_of_gt hqpos
  have hx0 : (0 : ℝ) < 1/(q:ℝ) := by positivity
  have hx1 : 1/(q:ℝ) < 1 := (div_lt_one hqpos).mpr (by linarith)
  have hne1 : (1:ℝ) - 1/(q:ℝ) ≠ 0 := by linarith
  have hne2 : (2:ℝ)*(1 - 1/(q:ℝ)) ≠ 0 := mul_ne_zero (by norm_num) hne1
  have hqm1 : (q:ℝ) - 1 ≠ 0 := by linarith
  have hne3 : (2:ℝ)*((q:ℝ)-1) ≠ 0 := mul_ne_zero (by norm_num) hqm1
  have hA := neg_log_one_sub_le (1/(q:ℝ)) hx0 hx1
  have hfac : factor q = 1 - 1/(q:ℝ) := by
    simp only [factor]
    field_simp
  have hEq : 1/(q:ℝ) + (1/(q:ℝ))^2/(2*(1 - 1/(q:ℝ)))
      = (1/(q:ℝ)) * (1 + 1/(2*((q:ℝ)-1))) := by
    field_simp
  have hB : 1 + 1/(2*((q:ℝ)-1)) ≤ (1093:ℝ)/1092 := by
    have h1092 : (1092:ℝ) ≤ 2*((q:ℝ)-1) := by linarith
    have h2 : 1/(2*((q:ℝ)-1)) ≤ 1/(1092:ℝ) :=
      one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (1092:ℝ)) h1092
    linarith
  have hC : (1093:ℝ)/1092 ≤ (25023:ℝ)/25000 := by norm_num
  have hE : 1/(q:ℝ) + (1/(q:ℝ))^2/(2*(1 - 1/(q:ℝ)))
      ≤ (25023/25000:ℝ) * (1/(q:ℝ)) := by
    rw [hEq]
    have hBC : 1 + 1/(2*((q:ℝ)-1)) ≤ (25023:ℝ)/25000 := by linarith [hB, hC]
    have := mul_le_mul_of_nonneg_right hBC (by positivity : (0:ℝ) ≤ 1/(q:ℝ))
    linarith
  rw [hfac]
  linarith [hA, hE]


-- ============ F3 sharpened: the three sum bounds ============

/-- **F3-sharp (clean analytic)**: if every q in L is >= 547 and P = prod_L factor
satisfies 0 < P <= Pu, then sum_L 1/q >= (1-Pu)*(25000/25023) = 0.0502972666...
(t304's algebraic route gave (1-Pu)*546/547 = 0.0502515...; same spine, sharper
per-factor constant). -/
theorem sum_lower_sharp (L : Finset ℕ) (hL : ∀ q ∈ L, 547 ≤ q)
    (P : ℝ) (hPdef : P = ∏ q ∈ L, factor q) (hPpos : 0 < P)
    (hPLE : P ≤ (Pun:ℝ)/(Pud:ℝ)) :
    ∑ q ∈ L, (1:ℝ)/q ≥ (1 - (Pun:ℝ)/(Pud:ℝ)) * (25000/25023 : ℝ) := by
  have hnz : ∀ q ∈ L, factor q ≠ 0 := fun q hq => factor_ne_zero q (hL q hq)
  have hsum2 : ∑ q ∈ L, (-(25023/25000:ℝ)) * (1/(q:ℝ)) ≤ ∑ q ∈ L, Real.log (factor q) :=
    Finset.sum_le_sum (fun q hq => factor_log_bound_sharp q (hL q hq))
  have hsum3 : ∑ q ∈ L, (-(25023/25000:ℝ)) * (1/(q:ℝ))
      = (-(25023/25000:ℝ)) * ∑ q ∈ L, (1:ℝ)/q := by
    rw [← Finset.mul_sum]
  have hsum4 : (-(25023/25000:ℝ)) * ∑ q ∈ L, (1:ℝ)/q
      = -((25023/25000:ℝ) * ∑ q ∈ L, (1:ℝ)/q) := by ring
  have hlogP : Real.log P = ∑ q ∈ L, Real.log (factor q) := by
    rw [hPdef]
    exact Real.log_prod hnz
  have h3 : -Real.log P ≤ (25023/25000:ℝ) * ∑ q ∈ L, (1:ℝ)/q := by
    linarith [hsum2, hsum3, hsum4, hlogP]
  have hPu : (0:ℝ) < (Pun:ℝ)/(Pud:ℝ) := by
    simp only [Pun, Pud]
    norm_num
  have h4 : -Real.log ((Pun:ℝ)/(Pud:ℝ)) ≥ 1 - (Pun:ℝ)/(Pud:ℝ) := by
    have h6 : Real.log ((Pun:ℝ)/(Pud:ℝ)) ≤ (Pun:ℝ)/(Pud:ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hPu
    linarith
  have h7 : Real.log P ≤ Real.log ((Pun:ℝ)/(Pud:ℝ)) :=
    Real.log_le_log hPpos hPLE
  have h8 : 1 - (Pun:ℝ)/(Pud:ℝ) ≤ (25023/25000:ℝ) * ∑ q ∈ L, (1:ℝ)/q := by
    linarith [h3, h4, h7]
  have htrans : (1 - (Pun:ℝ)/(Pud:ℝ)) * (25000/25023:ℝ)
      = (1 - (Pun:ℝ)/(Pud:ℝ)) / (25023/25000:ℝ) := by
    field_simp
  rw [htrans, ge_iff_le]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < (25023:ℝ)/25000)]
  rw [mul_comm] at h8
  exact h8

/-- **F3-clean-sharp**: the human form, strengthened intermediate: sum_L 1/q >= 1/20
(certified: (1-Pu)*(25000/25023) >= 1/20 by norm_num on the 164-digit literals). -/
theorem sum_lower_clean_sharp (L : Finset ℕ) (hL : ∀ q ∈ L, 547 ≤ q)
    (P : ℝ) (hPdef : P = ∏ q ∈ L, factor q) (hPpos : 0 < P)
    (hPLE : P ≤ (Pun:ℝ)/(Pud:ℝ)) :
    ∑ q ∈ L, (1:ℝ)/q ≥ 1/20 := by
  have hR : (1 - (Pun:ℝ)/(Pud:ℝ)) * (25000/25023:ℝ) ≥ 1/20 := by
    have hPud : (0:ℝ) < (Pud:ℝ) := by
      simp only [Pud]
      norm_num
    have h1 : (1:ℝ) - (Pun:ℝ)/(Pud:ℝ) = ((Pud:ℝ) - Pun)/(Pud:ℝ) := by
      rw [← div_self (ne_of_gt hPud), sub_div]
    rw [h1, _root_.div_mul_div_comm]
    rw [ge_iff_le, div_le_div_iff₀ (by norm_num : (0:ℝ) < 20)
      (by simp only [Pud]; positivity)]
    simp only [Pun, Pud]
    norm_num
  exact hR.trans (sum_lower_sharp L hL P hPdef hPpos hPLE)

/-- **F3-analytic**: the recovered analytic bound sum_L 1/q >= -log(Pu)/c =
0.0516075020... (spine: c*sum >= -sum log(factor q) = -log P >= -log Pu; divide
by c > 0). -/
theorem sum_lower_Rlog (L : Finset ℕ) (hL : ∀ q ∈ L, 547 ≤ q)
    (P : ℝ) (hPdef : P = ∏ q ∈ L, factor q) (hPpos : 0 < P)
    (hPLE : P ≤ (Pun:ℝ)/(Pud:ℝ)) :
    ∑ q ∈ L, (1:ℝ)/q ≥ -Real.log ((Pun:ℝ)/(Pud:ℝ)) / (25023/25000:ℝ) := by
  have hnz : ∀ q ∈ L, factor q ≠ 0 := fun q hq => factor_ne_zero q (hL q hq)
  have hsum2 : ∑ q ∈ L, (-(25023/25000:ℝ)) * (1/(q:ℝ)) ≤ ∑ q ∈ L, Real.log (factor q) :=
    Finset.sum_le_sum (fun q hq => factor_log_bound_sharp q (hL q hq))
  have hsum3 : ∑ q ∈ L, (-(25023/25000:ℝ)) * (1/(q:ℝ))
      = (-(25023/25000:ℝ)) * ∑ q ∈ L, (1:ℝ)/q := by
    rw [← Finset.mul_sum]
  have hsum4 : (-(25023/25000:ℝ)) * ∑ q ∈ L, (1:ℝ)/q
      = -((25023/25000:ℝ) * ∑ q ∈ L, (1:ℝ)/q) := by ring
  have hlogP : Real.log P = ∑ q ∈ L, Real.log (factor q) := by
    rw [hPdef]
    exact Real.log_prod hnz
  have h3 : -Real.log P ≤ (25023/25000:ℝ) * ∑ q ∈ L, (1:ℝ)/q := by
    linarith [hsum2, hsum3, hsum4, hlogP]
  have h4 : -Real.log ((Pun:ℝ)/(Pud:ℝ)) ≤ -Real.log P :=
    neg_le_neg (Real.log_le_log hPpos hPLE)
  have hc : (0:ℝ) < (25023:ℝ)/25000 := by norm_num
  rw [ge_iff_le, div_le_iff₀ hc, mul_comm]
  linarith [h3, h4]


-- ============ Decimal certification: R_log > 0.051607 in the kernel ============

/-- -log(Pu) > (51607/10^6)*(25023/25000) = 0.0516544784...:
-log(Pu) = log(Pud/Pun) = log(1+uPu); Lemma B gives log(1+uPu) >= S4(uPu);
S4(uPu) > threshold by ONE norm_num on the 164-digit literals (exact margin
4.223e-07 - the quartic is the lowest viable even partial sum). -/
theorem neg_log_Pu_gt :
    -Real.log ((Pun:ℝ)/(Pud:ℝ)) > (51607/10^6 : ℝ) * (25023/25000) := by
  have hPu : (0:ℝ) < (Pun:ℝ)/(Pud:ℝ) := by
    simp only [Pun, Pud]
    norm_num
  have hPud : (0:ℝ) < (Pud:ℝ) := by
    simp only [Pud]
    norm_num
  have hPun : (0:ℝ) < (Pun:ℝ) := by
    simp only [Pun]
    norm_num
  have hinv : -Real.log ((Pun:ℝ)/(Pud:ℝ)) = Real.log ((Pud:ℝ)/(Pun:ℝ)) := by
    rw [Real.log_div (ne_of_gt hPun) (ne_of_gt hPud),
      Real.log_div (ne_of_gt hPud) (ne_of_gt hPun)]
    ring
  have hsplit : (Pud:ℝ)/(Pun:ℝ) = 1 + uPu := by
    simp only [uPu]
    field_simp
    ring
  have hu : (0:ℝ) ≤ uPu := by
    simp only [uPu]
    apply div_nonneg
    · simp only [Pun, Pud]
      norm_num
    · simp only [Pun]
      norm_num
  have hB := log_one_add_ge uPu hu
  have hnum : uPu - uPu^2/2 + uPu^3/3 - uPu^4/4 > (51607/10^6 : ℝ) * (25023/25000) := by
    simp only [uPu, Pun, Pud]
    norm_num
  rw [hinv, hsplit]
  linarith [hB, hnum]

/-- R_log > 0.051607: -log(Pu)/c > 51607/10^6 (c = 25023/25000). -/
theorem R_log_gt : -Real.log ((Pun:ℝ)/(Pud:ℝ)) / (25023/25000:ℝ) > 51607/10^6 := by
  have hc : (0:ℝ) < (25023:ℝ)/25000 := by norm_num
  rw [gt_iff_lt, lt_div_iff₀ hc]
  linarith [neg_log_Pu_gt]

/-- **CENSUS BRIDGE**: any L as in F3-sharp has sum_L 1/q > 51607/10^6 = 0.051607.
With the t305 exact-Fraction census (valid L-primes p > 541, p % 13 != 1):
the 33 smallest valid primes sum to 0.0505204 < 0.051607 (insufficient), the
34 smallest to 0.0518141 >= 0.0516545... (clears the true threshold
-log(Pu)/c = 0.0516075020...). Hence L cannot avoid the 34th valid prime -
one prime slot tighter than the algebraic route (t304: 33 slots). -/
theorem sum_lower_gt_decimal (L : Finset ℕ) (hL : ∀ q ∈ L, 547 ≤ q)
    (P : ℝ) (hPdef : P = ∏ q ∈ L, factor q) (hPpos : 0 < P)
    (hPLE : P ≤ (Pun:ℝ)/(Pud:ℝ)) :
    ∑ q ∈ L, (1:ℝ)/q > 51607/10^6 := by
  have h1 := sum_lower_Rlog L hL P hPdef hPpos hPLE
  have h2 := R_log_gt
  linarith

-- axiom profile (evidence): expect [propext, Classical.choice, Quot.sound]
#print axioms neg_log_one_sub_le
#print axioms log_one_add_ge
#print axioms factor_ne_zero
#print axioms factor_log_bound_sharp
#print axioms sum_lower_sharp
#print axioms sum_lower_clean_sharp
#print axioms sum_lower_Rlog
#print axioms neg_log_Pu_gt
#print axioms R_log_gt
#print axioms sum_lower_gt_decimal

-- ============ t307/t308 census + glue section (verbatim) ============

abbrev ValidPrime (p : ℕ) : Prop := Nat.Prime p ∧ 541 < p ∧ p % 13 ≠ 1

instance : DecidablePred ValidPrime := inferInstance

/-- The (k+1)-th valid L-prime, 0-indexed; 0 for k >= 34 (never used there). -/
def nthV (k : ℕ) : ℕ := [557, 563, 569, 571, 577, 587, 593, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773].getD k 0

/-- The bottom-34 valid L-primes as a Finset (557 ... 773). -/
def validBottom34 : Finset ℕ := (Finset.range 34).image nthV

/-- The valid L-primes below 773 (the bottom-33), as a List for membership decides. -/
def validList33 : List ℕ := [557, 563, 569, 571, 577, 587, 593, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769]

/-- Prefix mass chain: structural recursion, kernel-friendly. -/
def chain : ℕ → ℚ
  | 0 => 0
  | k + 1 => chain k + (1 : ℚ) / (nthV k : ℚ)

theorem chain_succ (k : ℕ) : chain (k + 1) = chain k + (1 : ℚ) / (nthV k : ℚ) := rfl

-- Bounded decide facts (getD evaluation only - no primality inside):
theorem nthV_le_773 : ∀ k ∈ Finset.range 34, nthV k ≤ 773 := by decide

theorem nthV_injOn_bdd : ∀ a ∈ Finset.range 34, ∀ b ∈ Finset.range 34, nthV a = nthV b → a = b := by decide

theorem nthV_pos_bdd : ∀ i ∈ Finset.range 34, 0 < nthV i := by decide

-- Primality facts: interval_cases + norm_num (the prime plugin). `decide` on
-- Nat.Prime hits maxRecDepth per the banked lesson; minFac decide gets stuck.
theorem nthV_valid : ∀ i ∈ Finset.range 34, ValidPrime (nthV i) := by
  intro i hi
  have hil : i < 34 := Finset.mem_range.mp hi
  interval_cases i
  all_goals simp [nthV]
  all_goals exact ⟨by norm_num, by norm_num, by norm_num⟩

-- Completeness of the table: every valid prime below 773 is in validList33.
-- omega discharges q <= 541 (from 541 < q) AND the q % 13 = 1 exclusions
-- (547, 599) via its literal-mod handling; norm_num refutes the composites.
theorem validList33_complete (q : ℕ) (hq : ValidPrime q) (h : q ∈ Finset.range 773) :
    q ∈ validList33 := by
  have hq773 : q < 773 := Finset.mem_range.mp h
  interval_cases q
  all_goals first
    | decide
    | (exfalso; omega)
    | (exfalso; exact absurd hq.1 (by norm_num))

-- Rank counting at full scale: the list-membership hypothesis keeps the decide
-- free of primality evaluation (short-circuit + shallow getD reduction).
set_option maxRecDepth 200000 in
theorem rank_membership_bdd :
    ∀ q ∈ Finset.range 773, q ∈ validList33 → ∀ k ∈ Finset.range 34, q < nthV k →
      q ∈ (Finset.range k).image nthV := by decide

theorem rank_membership (q k : ℕ) (hq : ValidPrime q) (hk : k < 34) (hlt : q < nthV k) :
    q ∈ (Finset.range k).image nthV := by
  have hle : nthV k ≤ 773 := nthV_le_773 k (Finset.mem_range.mpr hk)
  have hq773 : q ∈ Finset.range 773 := Finset.mem_range.mpr (by omega)
  exact rank_membership_bdd q hq773 (validList33_complete q hq hq773) k (Finset.mem_range.mpr hk) hlt

-- AUDIT + BOUNDS: the t305/t306 decimal numbers, kernel-certified by norm_num
-- (0.05052044902488441 / 0.051814110085686475).
theorem chain33_exact : chain 33 = (46695532492170885947776025892973326015981465871793935293549538514455870635376886409323561913 : ℚ) / (924289736007106418205510654188064743316812219768540867012992905885137760471625607592692872637 : ℚ) := by simp [chain, nthV]; norm_num

theorem chain34_exact : chain 34 = (37019936352455201255836378669456445753670485338665252848926786177559525761617958801999806231386 : ℚ) / (714475965933493261272859735687374046583895845881082090201043516249211488844566594669151590548401 : ℚ) := by simp [chain, nthV]; norm_num

theorem chain33_lt_bound : chain 33 < (51607 : ℚ) / 1000000 := by simp [chain, nthV]; norm_num

theorem chain34_gt_bound : (51607 : ℚ) / 1000000 < chain 34 := by simp [chain, nthV]; norm_num

theorem chain_mono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 33) : chain a ≤ chain b := by
  have key : ∀ d : ℕ, ∀ hd : d ≤ 33 - a, chain a ≤ chain (a + d) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      have hd' : d ≤ 33 - a := by omega
      have h1 : a + (d + 1) = (a + d) + 1 := by omega
      rw [h1, chain_succ]
      have hpos : 0 ≤ (1 : ℚ) / (nthV (a + d) : ℚ) := by
        have hlt : a + d < 34 := by omega
        have hnth : 0 < nthV (a + d) := nthV_pos_bdd (a + d) (Finset.mem_range.mpr hlt)
        exact le_of_lt (one_div_pos.mpr (by exact_mod_cast hnth))
      exact le_trans (ih hd') (le_add_of_nonneg_right hpos)
  obtain ⟨d, hd⟩ := Nat.le.dest hab
  have hdle : d ≤ 33 - a := by omega
  have hres := key d hdle
  rw [hd] at hres
  exact hres

-- The core greedy bound: any set of valid primes with card <= 33 has mass <= chain 33.
theorem sum_le_chain_33 (L : Finset ℕ) (hL : ∀ q ∈ L, ValidPrime q) (hcard : L.card ≤ 33) :
    ∑ q ∈ L, (1 : ℚ) / (q : ℚ) ≤ chain 33 := by
  have key : ∀ k : ℕ, k ≤ 33 → ∀ s : Finset ℕ, s.card = k → (∀ q ∈ s, ValidPrime q) →
      ∑ q ∈ s, (1 : ℚ) / (q : ℚ) ≤ chain k := by
    intro k
    induction k with
    | zero =>
      intro _ s hs _
      have : s = ∅ := Finset.card_eq_zero.mp hs
      subst this
      simp [chain]
    | succ k ih =>
      intro hk33 s hs hsL
      have hpos : 0 < s.card := by omega
      have hne : s.Nonempty := Finset.card_pos.mp hpos
      have hMmem : s.max' hne ∈ s := Finset.max'_mem _ hne
      have hsCard : (s.erase (s.max' hne)).card = k := by
        rw [Finset.card_erase_of_mem hMmem, hs]
        omega
      have hsum : ∑ q ∈ s, (1 : ℚ) / (q : ℚ)
          = (1 : ℚ) / (s.max' hne : ℚ) + ∑ q ∈ s.erase (s.max' hne), (1 : ℚ) / (q : ℚ) := by
        conv_lhs => rw [← Finset.insert_erase hMmem]
        rw [Finset.sum_insert (Finset.notMem_erase _ s)]
      have hIH : ∑ q ∈ s.erase (s.max' hne), (1 : ℚ) / (q : ℚ) ≤ chain k :=
        ih (by omega) _ hsCard (fun q hq => hsL q (Finset.mem_of_mem_erase hq))
      have hnthv : ValidPrime (nthV k) := nthV_valid k (Finset.mem_range.mpr (by omega))
      have hnthk : nthV k ≤ s.max' hne := by
        by_contra hcon
        push Not at hcon
        have hsub : s ⊆ (Finset.range k).image nthV := by
          intro q hq
          exact rank_membership q k (hsL q hq) (by omega) (by
            have := Finset.le_max' s q hq
            omega)
        have hcl : s.card ≤ ((Finset.range k).image nthV).card := Finset.card_le_card hsub
        have him : ((Finset.range k).image nthV).card ≤ k :=
          le_trans Finset.card_image_le (by rw [Finset.card_range])
        omega
      have hdiv : (1 : ℚ) / (s.max' hne : ℚ) ≤ (1 : ℚ) / (nthV k : ℚ) := by
        apply one_div_le_one_div_of_le
        · exact_mod_cast (by have := hnthv.2.1; omega : 0 < nthV k)
        · exact_mod_cast hnthk
      calc ∑ q ∈ s, (1 : ℚ) / (q : ℚ)
          = (1 : ℚ) / (s.max' hne : ℚ) + ∑ q ∈ s.erase (s.max' hne), (1 : ℚ) / (q : ℚ) := hsum
        _ ≤ (1 : ℚ) / (nthV k : ℚ) + chain k := add_le_add hdiv hIH
        _ = chain (k + 1) := by rw [add_comm]; exact (chain_succ k).symm
  exact le_trans (key L.card hcard L rfl hL) (chain_mono L.card 33 hcard (by norm_num))

/-- PUNCHLINE: mass > 51607/10^6 forces at least 34 valid L-primes. -/
theorem census_card_ge_34 (L : Finset ℕ) (hL : ∀ q ∈ L, ValidPrime q)
    (hS : (51607 : ℚ) / 1000000 < ∑ q ∈ L, (1 : ℚ) / (q : ℚ)) : 34 ≤ L.card := by
  by_contra hcon
  push Not at hcon
  have h1 : ∑ q ∈ L, (1 : ℚ) / (q : ℚ) ≤ chain 33 := sum_le_chain_33 L hL (by omega)
  have h2 : chain 33 < (51607 : ℚ) / 1000000 := chain33_lt_bound
  linarith

theorem bottom34_card : validBottom34.card = 34 := by
  show ((Finset.range 34).image nthV).card = 34
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range 34
  · intro x hx y hy hxy
    exact nthV_injOn_bdd x (Finset.mem_range.mpr (Finset.mem_range.mp hx))
      y (Finset.mem_range.mpr (Finset.mem_range.mp hy)) hxy

/-- Bounded-universe form: inside the bottom-34, excess mass forces equality. -/
theorem eq_bottom34_of_mass (L : Finset ℕ) (hsub : L ⊆ validBottom34)
    (hS : (51607 : ℚ) / 1000000 < ∑ q ∈ L, (1 : ℚ) / (q : ℚ)) : L = validBottom34 := by
  have hL : ∀ q ∈ L, ValidPrime q := by
    intro q hq
    rcases Finset.mem_image.mp (hsub hq) with ⟨i, hi, rfl⟩
    exact nthV_valid i hi
  have hcard : 34 ≤ L.card := census_card_ge_34 L hL hS
  have hle : L.card ≤ validBottom34.card := Finset.card_le_card hsub
  have h34 : validBottom34.card = 34 := bottom34_card
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

-- axiom profile (evidence): expect [propext, Classical.choice, Quot.sound]
#print axioms chain_succ
#print axioms nthV_le_773
#print axioms nthV_injOn_bdd
#print axioms nthV_pos_bdd
#print axioms nthV_valid
#print axioms validList33_complete
#print axioms rank_membership_bdd
#print axioms rank_membership
#print axioms chain33_exact
#print axioms chain34_exact
#print axioms chain33_lt_bound
#print axioms chain34_gt_bound
#print axioms chain_mono
#print axioms sum_le_chain_33
#print axioms census_card_ge_34
#print axioms bottom34_card
#print axioms eq_bottom34_of_mass

-- ============================================================
-- T308 GLUE SECTION: the R-to-Q cast step.
-- Closes the ONE documented non-kernel link (t307 NOTES item 2):
-- t306 `sum_lower_gt_decimal` certifies the real-side mass
--   sum_L 1/q > 51607/10^6  (L = large-prime Finset, R arithmetic);
-- census_card_ge_34 above consumes the rational-side
--   (51607:Q)/1000000 < sum_L 1/q.
-- `R_to_Q` is the transfer; `census_step` is the 1-line combination.
-- Pin: Mathlib v4.33.1 (C:/fc/formal-conjectures, lake env lean).
-- ============================================================

/-- Cast lemma: the rational reciprocal sum casts to the real one.
(No `Rat.cast_sum` exists at pin v4.33.1 - only Nat/Int/NNRat versions -
so this is Finset induction: sum_insert + cast_add/cast_div/cast_one/
cast_natCast. LESSON (probe r1): a single `rw [Finset.sum_insert ha]`
instantiates f ONCE (M := Q) and never touches the M := R occurrence;
`simp only [...]` traverses both sides.) -/
theorem cast_sum_one_div (L : Finset ℕ) :
    ((∑ q ∈ L, (1:ℚ)/(q:ℚ) : ℚ) : ℝ) = ∑ q ∈ L, (1:ℝ)/(q:ℝ) := by
  induction L using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Rat.cast_add, ih, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast]

/-- Literal cast: the real `51607/10^6` IS the cast of the rational
literal - plain `norm_num` (evaluates the power AND normalizes Rat.cast
of literals; `push_cast; norm_num` also passed probe r1, trimmed). -/
theorem lit_cast_t308 : ((51607/1000000 : ℚ) : ℝ) = (51607/10^6 : ℝ) := by
  norm_num

/-- **GLUE (t306 R -> t307 Q)**: the real-side mass inequality transfers
to the rational side. This is the 3-line step t307's NOTES queued.
Route: `cast_lt` (binder K, NOT alpha) backwards, then the sum-cast
lemma, then the literal cast. `exact_mod_cast` is DEAD here (t306
lesson re-confirmed at probe r1: mod_cast leaves "(51607:R)/up(10^6)"
vs "(51607:Q)/1000000" - it does not normalize the power). -/
theorem R_to_Q (L : Finset ℕ)
    (h : (51607/10^6 : ℝ) < ∑ q ∈ L, (1:ℝ)/(q:ℝ)) :
    (51607:ℚ)/1000000 < ∑ q ∈ L, (1:ℚ)/(q:ℚ) := by
  rw [← Rat.cast_lt (K := ℝ), cast_sum_one_div, lit_cast_t308]
  exact h

/-- **COMBINED (solution-side closure)**: ValidPrime membership + the
t306 R-side bridge (stated in its native `>` form - GT.gt feeds LT.lt by
defeq, probe P5) => at least 34 large primes. Any lane holding
`sum_lower_gt_decimal L hL P hPdef hPpos hPLE : sum_L 1/q > 51607/10^6`
closes with `census_step L hVP hR`. -/
theorem census_step (L : Finset ℕ) (hVP : ∀ q ∈ L, ValidPrime q)
    (hR : ∑ q ∈ L, (1:ℝ)/q > 51607/10^6) : 34 ≤ L.card :=
  census_card_ge_34 L hVP (R_to_Q L hR)

-- t308 axiom profile (evidence): expect [propext, Classical.choice, Quot.sound]
#print axioms cast_sum_one_div
#print axioms R_to_Q
#print axioms census_step

-- ============================================================================
-- t309 WIRING SECTION (new): the desk tie-in for this leaf. H1's hypotheses
-- feed the kit above as follows:
--   * h13 (13 in n.primeFactors) + hmut (mutual q % r != 1) give
--     q % 13 != 1 for every q in primeFactors  -> ValidPrime's mod clause;
--   * the >= 1024 filter bound gives 547 <= q (hence 541 < q) by omega;
--   * primality comes from Nat.prime_of_mem_primeFactors;
--   * t306's product hypothesis (P = prod factor, 0 < P <= Pun/Pud) yields
--     the mass bound sum 1/q > 51607/10^6 via sum_lower_gt_decimal;
--   * census_step then closes 34 <= (largeP n).card.
-- HONEST NOTE 1: this leaf ALSO hypothesizes 244 <= card(filter >= 1024),
-- which subsumes the 34 bound (big_subsumes below). The kit's force lands
-- on sibling nodes where the large-prime count is NOT a hypothesis.
-- HONEST NOTE 2: the remaining H1 steps - instantiating the product bound
-- for the actual large-prime set, and the final contradiction
-- n + 1 != 3 * n.totient from hdiv/h2pow/hmod/hmut - are the
-- literature-side work, outside this file.
-- ============================================================================

def largeP (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun q => 1024 ≤ q)

/-- The wiring core: H1's h13 + hmut + the filter bound make every large
prime a ValidPrime (t307's sieve predicate, verbatim). -/
theorem valid_of_mem_largeP (n : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (q : ℕ) (hq : q ∈ largeP n) : ValidPrime q := by
  obtain ⟨hqF, -⟩ := Finset.mem_filter.mp hq
  have hqB : 1024 ≤ q := (Finset.mem_filter.mp hq).2
  exact ⟨Nat.prime_of_mem_primeFactors hqF, by omega, hmut 13 h13 q hqF⟩

/-- Mass-bound route: any lane holding the t306 R-side mass bound for
largeP closes the census in one call. -/
theorem census_of_leaf_mass (n : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (hMass : ∑ q ∈ largeP n, (1:ℝ)/q > 51607/10^6) :
    34 ≤ (largeP n).card :=
  census_step (largeP n) (fun q hq => valid_of_mem_largeP n h13 hmut q hq) hMass

/-- Product-bound route: t306's product hypothesis (P = prod (q-1)/q over
largeP, positive, <= Pun/Pud) feeds sum_lower_gt_decimal, so the product
bound is the ONLY literature-side hypothesis left for the census stage. -/
theorem census_of_leaf_prod (n : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (P : ℝ) (hPdef : P = ∏ q ∈ largeP n, factor q) (hPpos : 0 < P)
    (hPLE : P ≤ (Pun:ℝ)/(Pud:ℝ)) :
    34 ≤ (largeP n).card :=
  census_step (largeP n) (fun q hq => valid_of_mem_largeP n h13 hmut q hq)
    (sum_lower_gt_decimal (largeP n) (fun q hq => by
      have h : 1024 ≤ q := (Finset.mem_filter.mp hq).2
      omega) P hPdef hPpos hPLE)

/-- The subsumption note: this leaf's own hbig hypothesis (244 <= card)
already implies the census bound. -/
theorem big_subsumes (k : ℕ) (h : 244 ≤ k) : 34 ≤ k := by omega

-- t309 axiom profile (evidence): expect subsets of [propext, Classical.choice, Quot.sound]
#print axioms valid_of_mem_largeP
#print axioms census_of_leaf_mass
#print axioms census_of_leaf_prod
#print axioms big_subsumes

-- ============================================================================
-- t316 WIRING SECTION (new): census_of_leaf_Lp - the L'-route census with the
-- product bound PROVED from leaf hypotheses (wall_mass_upper_Lp, t315
-- milestone) instead of hypothesized. Contrast census_of_leaf_prod (t309,
-- largeP route): that one takes (P, hPdef, hPpos, hPLE) as hypotheses - the
-- census's only literature-side hypothesis. Here hPLE is discharged by
-- wall_mass_upper_Lp and hPpos is kernel-proved from 547 <= q.
-- HONEST NOTE 1: for THIS leaf the conclusion is subsumed by its own hbig
-- (244-count, and wallLp n >= largeP n elementwise); the value of the chain
-- is (i) sibling nodes without a count hypothesis, (ii) a fully kernel-verified
-- census stage - when the final contradiction n + 1 != 3*phi(n) is landed,
-- nothing above it is literature-side.
-- HONEST NOTE 2: instantiation at the leaf needs heq by exact_mod_cast from
-- the Nat-form equation; hsq/h3/h5/hodd/h13/hmut/hbig come from the leaf's
-- hypothesis set (see NOTES t315/t316 for the per-hypothesis sourcing).
-- ============================================================================

/-- Every q ∈ wallLp n is a ValidPrime: primality from primeFactors,
541 < q from the filter, q % 13 ≠ 1 from hmut applied at r = 13. -/
theorem valid_of_mem_wallLp (n : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (q : ℕ) (hq : q ∈ wallLp n) : ValidPrime q := by
  obtain ⟨hqF, hq541⟩ := Finset.mem_filter.mp hq
  exact ⟨Nat.prime_of_mem_primeFactors hqF, by omega, hmut 13 h13 q hqF⟩

/-- wallLp members are >= 547: q is prime and > 541; q = 547 gives 547 ≤ q,
otherwise the kernel 541 -> 557 bridge (wall_r547_bridge) does. -/
theorem wallLp_ge_547 (n q : ℕ) (hq : q ∈ wallLp n) : 547 ≤ q := by
  obtain ⟨hqF, hq541⟩ := Finset.mem_filter.mp hq
  have hp : q.Prime := Nat.prime_of_mem_primeFactors hqF
  by_cases h : q = 547
  · omega
  · have hbridge := wall_r547_bridge q hp hq541 h
    omega

/-- The product over wallLp is positive: every factor is positive at q >= 547
(same div_pos spine as t306's factor_ne_zero, via Finset.prod_pos). -/
theorem wallLp_prod_pos (n : ℕ) (hq547 : ∀ q ∈ wallLp n, 547 ≤ q) :
    0 < ∏ q ∈ wallLp n, factor q := by
  refine Finset.prod_pos fun q hq => ?_
  have hqR : (547:ℝ) ≤ q := by exact_mod_cast hq547 q hq
  have hqpos : (0:ℝ) < q := by linarith
  have hpos : (0:ℝ) < factor q := by
    simp only [factor]
    exact div_pos (by linarith) (by linarith)
  exact hpos

/-- **census_of_leaf_Lp (t316 MILESTONE)**: the L'-route census. From the
leaf's own hypotheses - squarefree, odd, ¬3∣n, ¬5∣n, 13 ∈ primeFactors,
mutual q % r ≠ 1, the equation cast, and the 244-count - the product bound
over wallLp n = primeFactors.filter (541 < ·) is PROVED
(wall_mass_upper_Lp), so census_step fires: 34 ≤ (wallLp n).card.
No literature-side hypothesis anywhere in the chain. -/
theorem census_of_leaf_Lp (n : ℕ) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (heq : (n : ℝ) + 1 = 3 * (n.totient : ℝ))
    (hbig : 244 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card) :
    34 ≤ (wallLp n).card :=
  census_step (wallLp n) (fun q hq => valid_of_mem_wallLp n h13 hmut q hq)
    (sum_lower_gt_decimal (wallLp n) (fun q hq => wallLp_ge_547 n q hq)
      (∏ q ∈ wallLp n, factor q) rfl
      (wallLp_prod_pos n (fun q hq => wallLp_ge_547 n q hq))
      (wall_mass_upper_Lp n hsq hodd h3 h5 h13 hmut heq hbig))

-- t316 axiom profile evidence (expect subsets of [propext, Classical.choice,
-- Quot.sound]; census_of_leaf_Lp additionally shows the t315 milestone):
#print axioms valid_of_mem_wallLp
#print axioms wallLp_ge_547
#print axioms wallLp_prod_pos
#print axioms census_of_leaf_Lp

-- ============================================================================
-- t317 SECTION (new): leaf instantiation + the 245-refinement first strike.
--
-- (A) leaf_odd_of_96 / leaf_census_inst: census_of_leaf_Lp (t316 milestone)
--     instantiated at leaf oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.
--     Hypothesis sourcing (leaf brief, checked 2026-12-16):
--       hsq  <- leaf hyp 2 (Squarefree n)                     [direct]
--       hodd <- n%96=95 via omega (95 odd)                    [leaf_odd_of_96]
--       h3   <- leaf hyp 4 (also derivable from n%96=95)      [direct]
--       h5   <- leaf hyp 5                                    [direct]
--       h13  <- leaf hyp 7 (13 in primeFactors)               [direct]
--       hmut <- leaf hyp 9 (mutual q % r != 1)                [direct]
--       heq  <- the critical equation n+1 = 3*phi(n) cast to R [exact_mod_cast]
--       hbig <- leaf hyp 8 (244-count, IDENTICAL form)        [direct]
--     (hn0, hcard, heqdiv, hdiv are NOT consumed by the census; they feed
--     the contradiction stage - hn0/hcard by leaf_vbound_245 below; heqdiv/
--     hdiv are AUTOMATIC under the critical equation for squarefree n -
--     parent module's atEachPrime / powDvd, credit @k-karthik-pai.)
--
-- (B) leaf_vbound_245: FIRST STRIKE on the final contradiction n+1 != 3*phi(n).
--     Under eqn + card >= 98 (=> n >= 1024) + the T-ratio bound
--     200*prod_T q <= 493*prod_T (q-1) (the parent's headBound constant at
--     13 in s), the spaced lemma (copied verbatim from the parent module)
--     forces 245 <= card(filter 1024 <=) - one PAST the leaf's own hbig 244.
--     Exact-integer route (t317_precheck.json, zero failures):
--       |v| <= 244 + spaced(1022) + hT
--         => 1022*(200*n)^2 <= 493^2*1510*phi^2
--         => (9*eqn: 9*phi^2 = (n+1)^2) 367920000*n^2 <= 367003990*(n+1)^2
--         => (n >= 1024: 1024*(n+1) <= 1025*n, squared)
--            1024^2*367920000*n^2 <= 367003990*1025^2*n^2
--         => cancel n^2 > 0: 385792081920000 <= 385583566993750  FALSE
--            (exact margin 208514926250).
--     SHARPNESS (precheck): the spaced route STOPS at 245 (at |v| <= 245 the
--     final inequality reverses) - 245 is the sharp threshold of this kernel
--     route. The actual v-product at 244 (1.1472) kills |v| = 244 with wide
--     margin ((493/200)*1.1472 = 2.8278 < 3072/1025 = 2.9971); the spaced
--     bound (1.2155, 12.3% loose) is what makes the kill kernel-provable.
--     The T-bound hT is the parent's private headBound machinery (wheel +
--     screens at 7/11/13 + decide +kernel over range 1024) - copied as
--     t317_headbound_draft.lean for the unconditional assembly (next turn).
--     Parent boundary evidence (precheck): the parent's 599-constant route
--     holds at |v| <= 243 (493^2*1508 = 366517892 < 1022*599^2 = 366694622)
--     and DIES at 244 (367003990 > 366694622) - hence the new route.
-- ============================================================================


-- (copied verbatim from OMAReductions/R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.lean,
-- credit @k-karthik-pai; name-collision-audited against the kit: 0 identifier hits;
-- single/spaced byte-identical; totientProduct = parent body with binder `sf` renamed
-- `hsf` - bare token `sf` breaks binder parsing under the kit's `open Nat`
-- (min6 fails / min7 passes bisect; the parent module has no opens, so it is safe there)

lemma single (b q : ℕ) (h : b+3 ≤ q) :
    b * q^2 ≤ (b+2) * (q-1)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show b+3+k-1 = b+2+k by omega]
  calc
    _ ≤ b * (b+3+k)^2 + (3*b + 2*b*k + 2*k^2 + 8*k + 8) := Nat.le_add_right _ _
    _ = _ := by ring

lemma spaced (s : Finset ℕ) (b : ℕ)
    (hs : ∀ q ∈ s, b+3 ≤ q ∧ q % 2 = 1) :
    b * (∏ q ∈ s, q)^2 ≤ (b + 2*s.card) * (∏ q ∈ s, (q-1))^2 := by
  induction s using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert q s lt ih =>
    have nq : q ∉ s := fun h => (lt_self_iff_false q).mp (lt q h)
    obtain ⟨lo, res⟩ := hs q (Finset.mem_insert_self _ _)
    have tail := ih (b+2) (by
      intro r hr
      have h := lt r hr
      have hr' := hs r (Finset.mem_insert_of_mem hr)
      exact ⟨by omega, hr'.2⟩)
    rw [Finset.prod_insert nq, Finset.prod_insert nq, Finset.card_insert_of_notMem nq,
        mul_pow, mul_pow, ← mul_assoc]
    calc
      _ ≤ ((b+2)*(q-1)^2) * (∏ r ∈ s, r)^2 :=
        Nat.mul_le_mul_right _ (single b q lo)
      _ = (q-1)^2 * ((b+2) * (∏ r ∈ s, r)^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ tail
      _ = _ := by ring

theorem totientProduct {n : ℕ} (hsf : Squarefree n) (hn : 0 < n) :
    n.totient = ∏ q ∈ n.primeFactors, (q-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsf,
    Nat.div_self hn, one_mul]

-- (A) the census instantiation at the leaf
theorem leaf_odd_of_96 {n : ℕ} (h96 : n % 96 = 95) : n % 2 = 1 := by omega

theorem leaf_census_inst (n : ℕ) (hsq : Squarefree n) (h96 : n % 96 = 95)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (hbig : 244 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card)
    (eqn : n + 1 = 3 * n.totient) :
    34 ≤ (wallLp n).card :=
  census_of_leaf_Lp n hsq (leaf_odd_of_96 h96) h3 h5 h13 hmut
    (by exact_mod_cast eqn) hbig

-- (B) the 245-refinement: eqn + card >= 98 + the T-bound => 245 <= |v|
theorem leaf_vbound_245 (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (hcard : 98 ≤ n.primeFactors.card)
    (hT : 200 * (∏ q ∈ n.primeFactors.filter (fun q => q < 1024), q)
      ≤ 493 * (∏ q ∈ n.primeFactors.filter (fun q => q < 1024), (q - 1)))
    (eqn : n + 1 = 3 * n.totient) :
    245 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card := by
  by_contra! hneg
  set T := n.primeFactors.filter (fun q => q < 1024) with hTdef
  set v := n.primeFactors.filter (fun q => 1024 ≤ q) with hvdef
  have few : v.card ≤ 244 := by omega
  -- v members: prime, odd, >= 1025
  have hvp : ∀ q ∈ v, q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hvo : ∀ q ∈ v, q % 2 = 1 := by
    intro q hq
    have hd : q ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hq2 : q ≠ 2 := by
      intro h2
      rw [h2] at hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    rcases (hvp q hq).eq_two_or_odd with h2 | h
    · exact absurd h2 hq2
    · exact h
  have hv1025 : ∀ q ∈ v, 1025 ≤ q := by
    intro q hq
    have h1 : 1024 ≤ q := (Finset.mem_filter.mp hq).2
    have h2 : q % 2 = 1 := hvo q hq
    omega
  -- spaced on v, capped at |v| <= 244: 1022 + 2*|v| <= 1510
  have sp' : 1022 * (∏ q ∈ v, q)^2 ≤ 1510 * (∏ q ∈ v, (q-1))^2 :=
    (spaced v 1022 (fun q hq => ⟨hv1025 q hq, hvo q hq⟩)).trans
      (Nat.mul_le_mul_right _ (by omega : 1022 + 2 * v.card ≤ 1510))
  -- hT squared
  have hT2 : (200 * ∏ q ∈ T, q)^2 ≤ (493 * ∏ q ∈ T, (q-1))^2 :=
    Nat.pow_le_pow_left hT 2
  -- the set split: v = pf \ T
  have hvsdiff : v = n.primeFactors \ T := by
    ext q
    simp only [hvdef, hTdef, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      intro h
      obtain ⟨_, h3⟩ := h
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra h3
      exact h2 ⟨h1, by omega⟩
  have splitP : n = (∏ q ∈ T, q) * (∏ q ∈ v, q) := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq, hvsdiff,
      ← Finset.prod_sdiff (Finset.filter_subset (fun q => q < 1024) n.primeFactors)]
    ring
  have splitD : n.totient = (∏ q ∈ T, (q-1)) * (∏ q ∈ v, (q-1)) := by
    rw [totientProduct hsq (Nat.pos_of_ne_zero hn0), hvsdiff,
      ← Finset.prod_sdiff (Finset.filter_subset (fun q => q < 1024) n.primeFactors)]
    ring
  -- the key squared bound
  have key : 1022 * (200 * n)^2 ≤ 493^2 * 1510 * n.totient^2 := by
    calc
      1022 * (200 * n)^2
          = (1022 * (∏ q ∈ v, q)^2) * (200 * ∏ q ∈ T, q)^2 := by rw [splitP]; ring
      _ ≤ (1510 * (∏ q ∈ v, (q-1))^2) * (493 * ∏ q ∈ T, (q-1))^2 :=
        Nat.mul_le_mul sp' hT2
      _ = 493^2 * 1510 * ((∏ q ∈ T, (q-1)) * (∏ q ∈ v, (q-1)))^2 := by ring
      _ = 493^2 * 1510 * n.totient^2 := by rw [← splitD]
  -- 9 * eqn: 9 * phi^2 = (n+1)^2
  have h9 : 9 * n.totient^2 = (n+1)^2 := by
    calc
      9 * n.totient^2 = (3 * n.totient)^2 := by ring
      _ = (n+1)^2 := by rw [eqn]
  -- n >= 1024 (parent's big calc, card >= 98 >= 10)
  have big : 1024 ≤ n := by
    calc
      1024 = 2^10 := by decide
      _ ≤ 2^n.primeFactors.card :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ = ∏ q ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ n.primeFactors, q :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le)
      _ = n := Nat.prod_primeFactors_of_squarefree hsq
  -- 1024 * (n+1) <= 1025 * n, squared
  have hstep : 1024 * (n+1) ≤ 1025 * n := by omega
  have hsq_step : 1024^2 * (n+1)^2 ≤ 1025^2 * n^2 := by
    calc
      1024^2 * (n+1)^2 = (1024 * (n+1))^2 := by ring
      _ ≤ (1025 * n)^2 := Nat.pow_le_pow_left hstep 2
      _ = 1025^2 * n^2 := by ring
  -- chain to the exact-integer contradiction
  have key' : 1022 * 40000 * n^2 ≤ 367003990 * n.totient^2 := by
    calc
      1022 * 40000 * n^2 = 1022 * (200 * n)^2 := by ring
      _ ≤ 493^2 * 1510 * n.totient^2 := key
      _ = 367003990 * n.totient^2 := by norm_num
  have chain0 : 367920000 * n^2 ≤ 367003990 * (n+1)^2 := by
    calc
      367920000 * n^2 = 9 * (1022 * 40000 * n^2) := by ring
      _ ≤ 9 * (367003990 * n.totient^2) := Nat.mul_le_mul_left _ key'
      _ = 367003990 * (9 * n.totient^2) := by ring
      _ = 367003990 * (n+1)^2 := by rw [h9]
  have chain1 : 1024^2 * 367920000 * n^2 ≤ 1024^2 * 367003990 * (n+1)^2 := by
    calc
      1024^2 * 367920000 * n^2 = 1024^2 * (367920000 * n^2) := by ring
      _ ≤ 1024^2 * (367003990 * (n+1)^2) :=
        Nat.mul_le_mul_left _ chain0
      _ = 1024^2 * 367003990 * (n+1)^2 := by ring
  have contra : 1024^2 * 367920000 * n^2 ≤ 367003990 * 1025^2 * n^2 := by
    calc
      1024^2 * 367920000 * n^2 ≤ 1024^2 * 367003990 * (n+1)^2 := chain1
      _ = 367003990 * (1024^2 * (n+1)^2) := by ring
      _ ≤ 367003990 * (1025^2 * n^2) := Nat.mul_le_mul_left _ hsq_step
      _ = 367003990 * 1025^2 * n^2 := by ring
  -- cancel n^2 > 0, then the literals refute
  have npos : 0 < n^2 := by
    rw [pow_two]
    exact Nat.mul_pos (Nat.pos_of_ne_zero hn0) (Nat.pos_of_ne_zero hn0)
  have contra' : 1024^2 * 367920000 ≤ 367003990 * 1025^2 := by
    by_contra hbig
    push Not at hbig
    have := Nat.mul_lt_mul_of_pos_right hbig npos
    omega
  have : ¬(1024^2 * 367920000 ≤ 367003990 * 1025^2) := by decide
  exact this contra'

-- t317 axiom profiles (evidence): expect [propext, Classical.choice, Quot.sound]
-- for single/spaced/totientProduct/leaf_vbound_245; leaf_census_inst additionally
-- shows the kit deps (wallLp, census_of_leaf_Lp - real in the merge).
#print axioms single
#print axioms spaced
#print axioms totientProduct
#print axioms leaf_odd_of_96
#print axioms leaf_census_inst
#print axioms leaf_vbound_245
theorem subsetBound (s t : Finset ℕ) (sub : s ⊆ t) (C : ℕ)
    (bound : 200 * (∏ q ∈ t, q) ≤ C * ∏ q ∈ t, (q-1))
    (pos : ∀ q ∈ t, 0 < q) :
    200 * (∏ q ∈ s, q) ≤ C * ∏ q ∈ s, (q-1) := by
  have hp : 0 < ∏ q ∈ t \ s, q :=
    Finset.prod_pos fun q h => pos q (Finset.mem_sdiff.mp h).1
  have le : (∏ q ∈ t \ s, (q-1)) ≤ ∏ q ∈ t \ s, q :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [mul_left_comm _ 200, mul_left_comm _ C, Finset.prod_sdiff sub]
  exact bound.trans (Nat.mul_le_mul_left C (by
    rw [← Finset.prod_sdiff (f := fun q => q-1) sub]
    exact Nat.mul_le_mul_right _ le))

theorem noSmallDiv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    q = p ∨ q % p ≠ 0 := by
  by_cases he : q = p
  · exact Or.inl he
  · right
    intro h
    exact he (((Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left hp.ne_one).symm

def wheel (q : ℕ) : Prop :=
  q % 2 = 1 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧ q ≠ 1 ∧
  (q = 7 ∨ q % 7 ≠ 0) ∧ (q = 11 ∨ q % 11 ≠ 0)  ∧
  (q = 13 ∨ q % 13 ≠ 0) ∧ (q = 17 ∨ q % 17 ≠ 0)  ∧
  (q = 19 ∨ q % 19 ≠ 0) ∧ (q = 23 ∨ q % 23 ≠ 0)  ∧
  (q = 29 ∨ q % 29 ≠ 0) ∧ (q = 31 ∨ q % 31 ≠ 0)

instance (q : ℕ) : Decidable (wheel q) := by unfold wheel; infer_instance

def screen (p q : ℕ) (member : Bool) : Prop :=
  if member then q%p ≠ 1 else q ≠ p

instance (p q : ℕ) (member : Bool) : Decidable (screen p q member) := by
  unfold screen
  infer_instance

def headSet (u v w : Bool) : Finset ℕ :=
  (Finset.range 1024).filter fun q => wheel q ∧ screen 7 q u ∧ screen 11 q v ∧ screen 13 q w

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in

theorem headBound (u v w : Bool) :
    200 * (∏ q ∈ headSet u v w, q) ≤ (if w then 493 else 483) * ∏ q ∈ headSet u v w, (q-1) := by
  cases u <;> cases v <;> cases w <;> decide +kernel

theorem cutoff (s : Finset ℕ) (hp : ∀ q ∈ s, q.Prime ∧ Odd q)
    (no3 : 3 ∉ s) (no5 : 5 ∉ s) (excl : ∀ r ∈ s, ∀ q ∈ s, q%r ≠ 1) :
    let T := s.filter (fun q => q < 1024)
    200 * (∏ q ∈ T, q) ≤ (if 13 ∈ s then 493 else 483) * ∏ q ∈ T, (q-1) := by
  let u := decide (7 ∈ s)
  let v := decide (11 ∈ s)
  let w := decide (13 ∈ s)
  have h := headBound u v w
  have hs (r q : ℕ) (hq : q ∈ s) : screen r q (decide (r ∈ s)) := by
    by_cases hr : r ∈ s
    · simpa [screen,hr] using excl r hr q hq
    · simpa [screen,hr] using (show q ≠ r from fun h => hr (h ▸ hq))
  have sub : s.filter (fun q => q < 1024) ⊆ headSet u v w := by
    intro q hq
    obtain ⟨m,lt⟩ := Finset.mem_filter.mp hq
    have h3 := (noSmallDiv Nat.prime_three (hp q m).1).resolve_left (fun h => no3 (h ▸ m))
    have h5 := (noSmallDiv (by decide : (5:ℕ).Prime) (hp q m).1).resolve_left (fun h => no5 (h ▸ m))
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, ?_, hs 7 q m, hs 11 q m, hs 13 q m⟩
    exact ⟨Nat.odd_iff.mp (hp q m).2,h3,h5,(hp q m).1.ne_one,
      noSmallDiv (by decide : (7:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (11:ℕ).Prime) (hp q m).1,
      noSmallDiv (by decide : (13:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (17:ℕ).Prime) (hp q m).1,
      noSmallDiv (by decide : (19:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (23:ℕ).Prime) (hp q m).1,
      noSmallDiv (by decide : (29:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (31:ℕ).Prime) (hp q m).1⟩
  have pos : ∀ q ∈ headSet u v w, 0 < q := by
    intro q hq
    have hq' : wheel q := (Finset.mem_filter.mp hq).2.1
    have := hq'.1
    omega
  simpa [w] using subsetBound _ _ sub (if w then 493 else 483) h pos

-- ============================================================================
-- t317b SECTION (new): UNCONDITIONAL 245-refinement. The T-bound hypothesis
-- of leaf_vbound_245 is discharged by the parent module's cutoff+headBound
-- machinery (copied above, verbatim, credit @k-karthik-pai; the `if 13 in s`
-- resolves to 493 by h13). leaf_vbound_245_full therefore needs ONLY the
-- leaf's own hypotheses - no external bound of any kind.
-- ============================================================================

theorem leaf_vbound_245_full (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (hcard : 98 ≤ n.primeFactors.card) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (eqn : n + 1 = 3 * n.totient) :
    245 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card := by
  have hp : ∀ q ∈ n.primeFactors, q.Prime ∧ Odd q := by
    intro q hq
    have prime := Nat.prime_of_mem_primeFactors hq
    have hd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    refine ⟨prime, ?_⟩
    rcases prime.eq_two_or_odd with h2 | h
    · rw [h2] at hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    · exact Nat.odd_iff.mpr h
  have no3' : 3 ∉ n.primeFactors := fun h => h3 (Nat.dvd_of_mem_primeFactors h)
  have no5' : 5 ∉ n.primeFactors := fun h => h5 (Nat.dvd_of_mem_primeFactors h)
  have hT : 200 * (∏ q ∈ n.primeFactors.filter (fun q => q < 1024), q)
      ≤ 493 * (∏ q ∈ n.primeFactors.filter (fun q => q < 1024), (q - 1)) := by
    have := cutoff n.primeFactors hp no3' no5' hmut
    simpa [h13] using this
  exact leaf_vbound_245 n hn0 hsq hodd hcard hT eqn

-- t317b axiom profile (evidence): expect [propext, Classical.choice, Quot.sound]
#print axioms leaf_vbound_245_full

-- ============================================================================
-- t318 SECTION (new): TIGHTENED T-bound via extended wheel screens.
-- The parent's cutoff screens only r in {7,11,13}; the leaf's hmut is the FULL
-- mutual sieve (q % r != 1 for ALL r,q in primeFactors). Extending the
-- membership screens to {17,19,23,29,31} shrinks headSet' and the ratio bound:
-- Python 256-combo scan (t318_precheck.json): max 200*ratio over w=true
-- combos = 472.1448 (at 7in,11in,13in,17out,19in,23in,29out,31out) -> the
-- binding combo is kernel-verified at 473 by probe_t318a.lean (decide +kernel,
-- RC=0 15.5 s). New kill threshold: the spaced(1022) route with C=473 caps at
-- |v| <= 309 (exact-integer chain: 367920000*n^2 <= 366915560*(n+1)^2, n >=
-- 1024 -> 385792081920000 <= 385490660225000 FALSE, margin 3.01e11 - exact
-- integer check in t318_precheck.json) => leaf_vbound_310_full proves
-- 310 <= |v| UNCONDITIONALLY from the leaf's own hypotheses - SIXTY-FIVE past
-- t317's 245 and 66 past the parent's 244-era route. Advisory (Python, not
-- kernelized): full-sieve max-conflict-free product floor 200*T* >= 468.13
-- (t318_bb.json) -> C*_full in [469,473]; true-product route would reach
-- |v| >= 693 at C=473 (needs order-statistics machinery - future work).
-- ============================================================================

def headSet' (u v w x y z aa bb : Bool) : Finset ℕ :=
  (Finset.range 1024).filter fun q => wheel q ∧ screen 7 q u ∧ screen 11 q v ∧ screen 13 q w ∧
    screen 17 q x ∧ screen 19 q y ∧ screen 23 q z ∧ screen 29 q aa ∧ screen 31 q bb

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem headBound' (u v x y z aa bb : Bool) :
    200 * (∏ q ∈ headSet' u v true x y z aa bb, q) ≤
    473 * (∏ q ∈ headSet' u v true x y z aa bb, (q-1)) := by
  cases u <;> cases v <;> cases x <;> cases y <;> cases z <;> cases aa <;> cases bb <;> decide +kernel

theorem cutoff' (s : Finset ℕ) (hp : ∀ q ∈ s, q.Prime ∧ Odd q)
    (no3 : 3 ∉ s) (no5 : 5 ∉ s) (excl : ∀ r ∈ s, ∀ q ∈ s, q%r ≠ 1)
    (h13s : 13 ∈ s) :
    let T := s.filter (fun q => q < 1024)
    200 * (∏ q ∈ T, q) ≤ 473 * ∏ q ∈ T, (q-1) := by
  let u := decide (7 ∈ s)
  let v := decide (11 ∈ s)
  let x := decide (17 ∈ s)
  let y := decide (19 ∈ s)
  let z := decide (23 ∈ s)
  let aa := decide (29 ∈ s)
  let bb := decide (31 ∈ s)
  have h := headBound' u v x y z aa bb
  have hs (r q : ℕ) (hq : q ∈ s) : screen r q (decide (r ∈ s)) := by
    by_cases hr : r ∈ s
    · simpa [screen,hr] using excl r hr q hq
    · simpa [screen,hr] using (show q ≠ r from fun h => hr (h ▸ hq))
  have hs13 (q : ℕ) (hq : q ∈ s) : screen 13 q true := by
    simpa [screen] using excl 13 h13s q hq
  have sub : s.filter (fun q => q < 1024) ⊆ headSet' u v true x y z aa bb := by
    intro q hq
    obtain ⟨m,lt⟩ := Finset.mem_filter.mp hq
    have h3 := (noSmallDiv Nat.prime_three (hp q m).1).resolve_left (fun h => no3 (h ▸ m))
    have h5 := (noSmallDiv (by decide : (5:ℕ).Prime) (hp q m).1).resolve_left (fun h => no5 (h ▸ m))
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, ?_, hs 7 q m, hs 11 q m, hs13 q m,
      hs 17 q m, hs 19 q m, hs 23 q m, hs 29 q m, hs 31 q m⟩
    exact ⟨Nat.odd_iff.mp (hp q m).2,h3,h5,(hp q m).1.ne_one,
      noSmallDiv (by decide : (7:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (11:ℕ).Prime) (hp q m).1,
      noSmallDiv (by decide : (13:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (17:ℕ).Prime) (hp q m).1,
      noSmallDiv (by decide : (19:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (23:ℕ).Prime) (hp q m).1,
      noSmallDiv (by decide : (29:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (31:ℕ).Prime) (hp q m).1⟩
  have pos : ∀ q ∈ headSet' u v true x y z aa bb, 0 < q := by
    intro q hq
    have hq' : wheel q := (Finset.mem_filter.mp hq).2.1
    have := hq'.1
    omega
  exact subsetBound _ _ sub 473 h pos

theorem leaf_vbound_310 (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (hcard : 98 ≤ n.primeFactors.card)
    (hT : 200 * (∏ q ∈ n.primeFactors.filter (fun q => q < 1024), q)
      ≤ 473 * (∏ q ∈ n.primeFactors.filter (fun q => q < 1024), (q - 1)))
    (eqn : n + 1 = 3 * n.totient) :
    310 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card := by
  by_contra! hneg
  set T := n.primeFactors.filter (fun q => q < 1024) with hTdef
  set v := n.primeFactors.filter (fun q => 1024 ≤ q) with hvdef
  have few : v.card ≤ 309 := by omega
  have hvp : ∀ q ∈ v, q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hvo : ∀ q ∈ v, q % 2 = 1 := by
    intro q hq
    have hd : q ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hq2 : q ≠ 2 := by
      intro h2
      rw [h2] at hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    rcases (hvp q hq).eq_two_or_odd with h2 | h
    · exact absurd h2 hq2
    · exact h
  have hv1025 : ∀ q ∈ v, 1025 ≤ q := by
    intro q hq
    have h1 : 1024 ≤ q := (Finset.mem_filter.mp hq).2
    have h2 : q % 2 = 1 := hvo q hq
    omega
  have sp' : 1022 * (∏ q ∈ v, q)^2 ≤ 1640 * (∏ q ∈ v, (q-1))^2 :=
    (spaced v 1022 (fun q hq => ⟨hv1025 q hq, hvo q hq⟩)).trans
      (Nat.mul_le_mul_right _ (by omega : 1022 + 2 * v.card ≤ 1640))
  have hT2 : (200 * ∏ q ∈ T, q)^2 ≤ (473 * ∏ q ∈ T, (q-1))^2 :=
    Nat.pow_le_pow_left hT 2
  have hvsdiff : v = n.primeFactors \ T := by
    ext q
    simp only [hvdef, hTdef, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      intro h
      obtain ⟨_, h3⟩ := h
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra h3
      exact h2 ⟨h1, by omega⟩
  have splitP : n = (∏ q ∈ T, q) * (∏ q ∈ v, q) := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq, hvsdiff,
      ← Finset.prod_sdiff (Finset.filter_subset (fun q => q < 1024) n.primeFactors)]
    ring
  have splitD : n.totient = (∏ q ∈ T, (q-1)) * (∏ q ∈ v, (q-1)) := by
    rw [totientProduct hsq (Nat.pos_of_ne_zero hn0), hvsdiff,
      ← Finset.prod_sdiff (Finset.filter_subset (fun q => q < 1024) n.primeFactors)]
    ring
  have key : 1022 * (200 * n)^2 ≤ 473^2 * 1640 * n.totient^2 := by
    calc
      1022 * (200 * n)^2
          = (1022 * (∏ q ∈ v, q)^2) * (200 * ∏ q ∈ T, q)^2 := by rw [splitP]; ring
      _ ≤ (1640 * (∏ q ∈ v, (q-1))^2) * (473 * ∏ q ∈ T, (q-1))^2 :=
        Nat.mul_le_mul sp' hT2
      _ = 473^2 * 1640 * ((∏ q ∈ T, (q-1)) * (∏ q ∈ v, (q-1)))^2 := by ring
      _ = 473^2 * 1640 * n.totient^2 := by rw [← splitD]
  have h9 : 9 * n.totient^2 = (n+1)^2 := by
    calc
      9 * n.totient^2 = (3 * n.totient)^2 := by ring
      _ = (n+1)^2 := by rw [eqn]
  have big : 1024 ≤ n := by
    calc
      1024 = 2^10 := by decide
      _ ≤ 2^n.primeFactors.card :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ = ∏ q ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ n.primeFactors, q :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le)
      _ = n := Nat.prod_primeFactors_of_squarefree hsq
  have hstep : 1024 * (n+1) ≤ 1025 * n := by omega
  have hsq_step : 1024^2 * (n+1)^2 ≤ 1025^2 * n^2 := by
    calc
      1024^2 * (n+1)^2 = (1024 * (n+1))^2 := by ring
      _ ≤ (1025 * n)^2 := Nat.pow_le_pow_left hstep 2
      _ = 1025^2 * n^2 := by ring
  have key' : 1022 * 40000 * n^2 ≤ 366915560 * n.totient^2 := by
    calc
      1022 * 40000 * n^2 = 1022 * (200 * n)^2 := by ring
      _ ≤ 473^2 * 1640 * n.totient^2 := key
      _ = 366915560 * n.totient^2 := by norm_num
  have chain0 : 367920000 * n^2 ≤ 366915560 * (n+1)^2 := by
    calc
      367920000 * n^2 = 9 * (1022 * 40000 * n^2) := by ring
      _ ≤ 9 * (366915560 * n.totient^2) := Nat.mul_le_mul_left _ key'
      _ = 366915560 * (9 * n.totient^2) := by ring
      _ = 366915560 * (n+1)^2 := by rw [h9]
  have chain1 : 1024^2 * 367920000 * n^2 ≤ 1024^2 * 366915560 * (n+1)^2 := by
    calc
      1024^2 * 367920000 * n^2 = 1024^2 * (367920000 * n^2) := by ring
      _ ≤ 1024^2 * (366915560 * (n+1)^2) := Nat.mul_le_mul_left _ chain0
      _ = 1024^2 * 366915560 * (n+1)^2 := by ring
  have contra : 1024^2 * 367920000 * n^2 ≤ 366915560 * 1025^2 * n^2 := by
    calc
      1024^2 * 367920000 * n^2 ≤ 1024^2 * 366915560 * (n+1)^2 := chain1
      _ = 366915560 * (1024^2 * (n+1)^2) := by ring
      _ ≤ 366915560 * (1025^2 * n^2) := Nat.mul_le_mul_left _ hsq_step
      _ = 366915560 * 1025^2 * n^2 := by ring
  have npos : 0 < n^2 := by
    rw [pow_two]
    exact Nat.mul_pos (Nat.pos_of_ne_zero hn0) (Nat.pos_of_ne_zero hn0)
  have contra' : 1024^2 * 367920000 ≤ 366915560 * 1025^2 := by
    by_contra hbig
    push Not at hbig
    have := Nat.mul_lt_mul_of_pos_right hbig npos
    omega
  have : ¬(1024^2 * 367920000 ≤ 366915560 * 1025^2) := by decide
  exact this contra'

theorem leaf_vbound_310_full (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (hcard : 98 ≤ n.primeFactors.card) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (eqn : n + 1 = 3 * n.totient) :
    310 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card := by
  have hp : ∀ q ∈ n.primeFactors, q.Prime ∧ Odd q := by
    intro q hq
    have prime := Nat.prime_of_mem_primeFactors hq
    have hd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    refine ⟨prime, ?_⟩
    rcases prime.eq_two_or_odd with h2 | h
    · rw [h2] at hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    · exact Nat.odd_iff.mpr h
  have no3' : 3 ∉ n.primeFactors := fun h => h3 (Nat.dvd_of_mem_primeFactors h)
  have no5' : 5 ∉ n.primeFactors := fun h => h5 (Nat.dvd_of_mem_primeFactors h)
  have hT : 200 * (∏ q ∈ n.primeFactors.filter (fun q => q < 1024), q)
      ≤ 473 * (∏ q ∈ n.primeFactors.filter (fun q => q < 1024), (q - 1)) :=
    cutoff' n.primeFactors hp no3' no5' hmut h13
  exact leaf_vbound_310 n hn0 hsq hodd hcard hT eqn

-- t318 axiom profiles (evidence): expect [propext, Classical.choice, Quot.sound]
#print axioms headBound'
#print axioms cutoff'
#print axioms leaf_vbound_310
#print axioms leaf_vbound_310_full
