import Mathlib

-- t319 probe: certification-cost tests for the true-product order-statistics route.
-- Q1: does `decide` prove compositeness at default options? (standing lesson: NO)
example : ¬ Nat.Prime 1032 := by decide

-- Q2: with bumped recursion?
set_option maxRecDepth 200000 in
example : ¬ Nat.Prime 6700 := by decide

-- Q3: per-gap ball via decide, default options (1-element interval)
example : ∀ m ∈ Finset.Ico 1032 1033, ¬ Nat.Prime m := by decide

-- Q4: the MAX gap (width 34, between 1327 and 1361) via decide, bumped options
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
example : ∀ m ∈ Finset.Ico 1328 1361, ¬ Nat.Prime m := by decide

-- Q5: norm_num baseline on one composite
example : ¬ Nat.Prime 1032 := by norm_num

-- Q6: primality cert via norm_num
example : Nat.Prime 1031 := by norm_num

-- Q7: subrange filter equality via decide (Ico 1031 1200 vs the 24 primes)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
example : (Finset.Ico 1031 1200).filter Nat.Prime =
    ([1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193] : List ℕ).toFinset := by decide

-- Q8: List.get plumbing sanity (order-statistics data access)
#example : ([1031,1033,1039,1049,1051,1061] : List ℕ).get ⟨2, by decide⟩ = 1039 := by rfl
