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

-- ============ PROBE SECTION (t304) ============
-- P1: lemma name existence
#check @div_eq_div_iff
#check @le_div_iff'
#check @div_le_div_of_le_left
#check @div_div_eq_div_mul
#check @Finset.prod_pos
#check @Real.one_sub_inv_le_log_of_pos
#check @Real.log_le_log
#check @Real.log_prod
#check @Finset.prod_le_prod_of_subset_of_le_one'
#check @List.prod_toFinset
#check @Finset.prod_union
#check @Nat.cast_prod

-- P2: nodup + small-scale finset product evaluation
def Sm : List ℕ := [7, 11, 13]
example : Sm.Nodup := by decide
example : ∏ q in Sm.toFinset, (q - 1) = 720 := by
  rw [List.prod_toFinset (f := fun q => q - 1) (by decide)]
  rfl

-- P3: SCALE - W nodup + 90-element Nat product by kernel evaluation (200-digit GMP)
example : Wlist.Nodup := by decide
example : ∏ q in W, (q - 1) = numW := by
  rw [List.prod_toFinset (f := fun q => q - 1) (by decide)]
  rfl
example : ∏ q in W, q = denW := by
  rw [List.prod_toFinset (by decide)]
  rfl

-- P4: cross-mult Nat decide with huge literals (360-digit)
example : numW * P0d = P0n * denW := by decide
example : BsNum * P0d * Pud = Pun * BsDen * P0n := by decide

-- P5: norm_num on concrete REAL comparisons/divisions with 164-digit literals
example : (Rn : ℝ) / Rd ≥ 1 / 20 := by norm_num
example : (Pun : ℝ) / Pud < 1 := by norm_num
example : (0 : ℝ) < (P0n : ℝ) / P0d := by norm_num
example : (0 : ℝ) < (Rn : ℝ) / Rd := by norm_num

-- P6: real division equality routes (Pu = Bs / P0 as reals, huge literals)
example : (BsNum : ℝ) / BsDen / ((P0n : ℝ) / (P0d : ℝ)) = (Pun : ℝ) / (Pud : ℝ) := by
  field_simp
  norm_cast
  decide
-- P7: F1 monotone-window pattern at small scale (subset product, factors <= 1)
example : ∏ q in Sm.toFinset, ((q - 1 : ℝ) / q) ≤ ∏ q in ({7, 11, 13, 53} : Finset ℕ), ((q - 1 : ℝ) / q) := by
  refine Finset.prod_le_prod_of_subset_of_le_one' (by decide) ?_
  intro i _ _
  rcases Nat.eq_zero_or_pos i with hi | hi
  · simp [hi]
  · rw [div_le_one (by positivity)]
    linarith
-- P8: log lemma micro-patterns
example : (0:ℝ) < 1/2 → 1 - (2:ℝ) ≤ Real.log (1/2) := fun h => Real.one_sub_inv_le_log_of_pos (by norm_num)
example : Real.log ((2:ℝ)/1) ≤ (2:ℝ)/1 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
