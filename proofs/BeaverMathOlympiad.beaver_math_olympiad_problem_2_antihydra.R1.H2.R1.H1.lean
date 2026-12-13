import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1

-- Step BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.R1.H2.R1.H1: hypothesis H1 of reduction BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.R1.H2.R1
-- Credit: @El-Mallakh
-- H1 := ∀ (a : Nat → Nat), a 0 = 8 → (∀ n, a (n + 1) = 3 * a n / 2) →     ∀ n, 100000 < n → n ≤ 4 * (2 * (List.range (n - 1)).countP (fun i => a i % 4 == 0) +       (List.range (n - 2)).countP (fun i => a i % 8 == 2))

theorem OMA.solution : OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1.H1 := by
  sorry

