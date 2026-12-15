import Mathlib

-- generated t304: W/E13 window-prime data + exact rational literals (gen asserts clean)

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

-- ============ PROBE r3 (t304): all remaining risky patterns ============
#check @div_le_div_iff₀
#check @le_div_iff₀
#check @div_le_iff₀
#check @Finset.mul_sum
#check @Finset.sum_le_sum
#check @Finset.neg_sum
#check @mul_le_mul_of_nonneg_left
#check @Finset.prod_nonneg
#check @Finset.prod_div_distrib
#check @Finset.prod_congr

-- Q1: data facts by decide
example : Wlist.Nodup := by decide
example : ∀ q ∈ W, 7 ≤ q ∧ q ≤ 541 ∧ q % 13 ≠ 1 := by decide

-- Q2: SCALE - 90-element finset products via List.prod_toFinset + kernel rfl (200-digit GMP)
example : ∏ q ∈ W, (q - 1) = numW := by
  simp only [W]
  rw [List.prod_toFinset (f := fun q => q - 1) (by decide)]
  rfl
example : ∏ q ∈ W, q = denW := by
  simp only [W]
  rw [List.prod_toFinset (by decide)]
  rfl

-- Q3: norm_num on huge-literal REAL comparisons AFTER def unfolding
example : (Rn : ℝ) / Rd ≥ 1 / 20 := by simp only [Rn, Rd]; norm_num
example : (Pun : ℝ) / Pud < 1 := by simp only [Pun, Pud]; norm_num
example : (0 : ℝ) < (P0n : ℝ) / P0d := by simp only [P0n, P0d]; norm_num

-- Q4: Pu equality via field_simp (with unfolding)
example : (BsNum : ℝ) / BsDen / ((P0n : ℝ) / (P0d : ℝ)) = (Pun : ℝ) / (Pud : ℝ) := by
  simp only [BsNum, BsDen, P0n, P0d, Pun, Pud]
  field_simp

-- Q5: F1 monotone-window pattern (small, ∈ notation)
example : ∏ q ∈ ({7, 11, 13} : Finset ℕ), ((q - 1 : ℝ) / q) ≤
    ∏ q ∈ ({7, 11, 13, 53} : Finset ℕ), ((q - 1 : ℝ) / q) := by
  refine Finset.prod_le_prod_of_subset_of_le_one' (by decide) ?_
  intro i _ _
  rcases Nat.eq_zero_or_pos i with hi | hi
  · simp [hi]
  · rw [div_le_one (by positivity : (0 : ℝ) < i)]
    linarith

-- Q6: pointwise cast step (q:ℝ) - 1 = ↑(q-1)
example (q : ℕ) (hq1 : 1 ≤ q) : (q : ℝ) - 1 = ((q - 1 : ℕ) : ℝ) := by
  rw [← Nat.cast_one, Nat.cast_sub hq1]

-- Q7: Nat.cast_prod direction (∏ ↑f = ↑∏ f via ←)
example : ∏ q ∈ ({7, 11} : Finset ℕ), ((q - 1 : ℕ) : ℝ) =
    ((∏ q ∈ ({7, 11} : Finset ℕ), (q - 1 : ℕ)) : ℝ) := by
  rw [← Nat.cast_prod]

-- Q8: per-q log bound at q = 557 (F3 key step, symbolic q version)
example (q : ℕ) (hq : 547 ≤ q) : Real.log (((q - 1 : ℝ)) / q) ≥ -(547 / 546 : ℝ) * (1 / (q : ℝ)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by linarith : 1 < q)
  have hne1 : ((q - 1 : ℝ)) ≠ 0 := by linarith
  have hne2 : (q : ℝ) ≠ 0 := by linarith
  have h1 : Real.log (((q - 1 : ℝ)) / q) = -Real.log ((q : ℝ) / ((q - 1 : ℝ))) := by
    rw [Real.log_div hne1 hne2, Real.log_inv]
    ring
  rw [h1]
  have h2 : Real.log ((q : ℝ) / ((q - 1 : ℝ))) ≤ (q : ℝ) / ((q - 1 : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h3 : (q : ℝ) / ((q - 1 : ℝ)) - 1 = 1 / ((q : ℝ) - 1) := by field_simp
  rw [h3] at h2
  have h4 : (1 : ℝ) / ((q : ℝ) - 1) ≤ (547 : ℝ) / (546 * (q : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) - 1) (by positivity : (0 : ℝ) < 546 * (q : ℝ))]
    have : (547 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have h5 : (547 : ℝ) / (546 * (q : ℝ)) = (547 / 546 : ℝ) * (1 / (q : ℝ)) := by field_simp
  rw [h5] at h4
  linarith

-- Q9: -log Pu >= 1 - Pu route
example : -(Real.log ((Pun : ℝ) / (Pud : ℝ))) ≥ 1 - (Pun : ℝ) / (Pud : ℝ) := by
  have hPu : (0 : ℝ) < (Pun : ℝ) / (Pud : ℝ) := by simp only [Pun, Pud]; norm_num
  have h6 : Real.log ((Pun : ℝ) / (Pud : ℝ)) ≤ (Pun : ℝ) / (Pud : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hPu
  linarith

-- Q10: R >= 1/20 bridge (Nat decide + field_simp + div_le_div_iff₀ + exact_mod_cast)
example : (1 - (Pun : ℝ) / (Pud : ℝ)) * (546 / 547 : ℝ) ≥ 1 / 20 := by
  have hnat : 20 * 546 * (Pud - Pun) ≥ 547 * Pud := by decide
  have h1 : (1 : ℝ) - (Pun : ℝ) / (Pud : ℝ) = ((Pud : ℝ) - Pun) / (Pud : ℝ) := by field_simp
  rw [h1]
  have h2 : (((Pud : ℝ) - Pun) / (Pud : ℝ)) * (546 / 547 : ℝ) =
      (((Pud : ℝ) - Pun) * 546) / ((Pud : ℝ) * 547) := by field_simp
  rw [h2, ge_iff_le, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 20)
    (by have : (0 : ℝ) < Pud := by simp only [Pud]; norm_num; positivity)]
  push_cast
  exact_mod_cast (by nlinarith : 547 * Pud ≤ 20 * 546 * (Pud - Pun))

-- Q11: prod_div_distrib applies to ℝ (CommMonoidWithZero, not DivisionCommMonoid?)
example : ∏ q ∈ ({7, 11} : Finset ℕ), ((q - 1 : ℝ) / q) =
    (∏ q ∈ ({7, 11} : Finset ℕ), (q - 1 : ℝ)) / ∏ q ∈ ({7, 11} : Finset ℕ), (q : ℝ) := by
  rw [Finset.prod_div_distrib]

-- Q12: prod_union on ℝ factors (small)
example : ∏ q ∈ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ), ((q - 1 : ℝ) / q) =
    (∏ q ∈ ({7} : Finset ℕ), ((q - 1 : ℝ) / q)) * ∏ q ∈ ({11} : Finset ℕ), ((q - 1 : ℝ) / q) := by
  rw [Finset.prod_union (by decide)]

-- Q13: sum rearrangement pieces
example (L : Finset ℕ) (hL : ∀ q ∈ L, 547 ≤ q) :
    ∑ q ∈ L, (547 / 546 : ℝ) * (1 / (q : ℝ)) = (547 / 546 : ℝ) * ∑ q ∈ L, (1 / (q : ℝ)) := by
  rw [← Finset.mul_sum]
