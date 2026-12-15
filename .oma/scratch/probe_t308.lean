import Mathlib

-- t308 probe r2: r1 fixed P1's insert case (rw instantiates f ONCE - the
-- second-side occurrence with M := R never matched the M := Q pattern;
-- simp only traverses both sides). P4 exact_mod_cast REMOVED (dead route,
-- r1 lesson: "(51607:R)/up(10^6) vs (51607:Q)/1000000" - OfNat mismatch).

#check @Finset.sum_insert
#check @Rat.cast_lt

-- P1 (fixed): sum-cast via Finset induction (NO Rat.cast_sum at this pin)
theorem cast_sum_one_div_probe (L : Finset ℕ) :
    ((∑ q ∈ L, (1:ℚ)/(q:ℚ) : ℚ) : ℝ) = ∑ q ∈ L, (1:ℝ)/(q:ℝ) := by
  induction L using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Rat.cast_add, ih, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast]

-- P2: literal cast via plain norm_num (push_cast route also passed r1; trimmed)
example : ((51607/1000000 : ℚ) : ℝ) = (51607/10^6 : ℝ) := by
  norm_num

-- P3: the glue, explicit route (cast_lt binder K)
theorem R_to_Q_probe (L : Finset ℕ)
    (h : (51607/10^6 : ℝ) < ∑ q ∈ L, (1:ℝ)/(q:ℝ)) :
    (51607:ℚ)/1000000 < ∑ q ∈ L, (1:ℚ)/(q:ℚ) := by
  rw [← Rat.cast_lt (K := ℝ), cast_sum_one_div_probe]
  have lit : ((51607/1000000 : ℚ) : ℝ) = (51607/10^6 : ℝ) := by
    norm_num
  rw [lit]
  exact h

-- P5: gt-form hypothesis feeds lt-form theorem (t306 conclusion is `>`)
example (s t : ℝ) (h : s > t) : t < s := h

#print axioms cast_sum_one_div_probe
#print axioms R_to_Q_probe
