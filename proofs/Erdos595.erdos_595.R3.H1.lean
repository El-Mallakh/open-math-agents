import OMAReductions.R_Erdos595_erdos_595_R3

-- Step Erdos595.erdos_595.R3.H1: hypothesis H1 of reduction Erdos595.erdos_595.R3
-- Credit: @El-Mallakh
-- H1 := ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Infinite I),     ∀ paint : I → Set (I × I) → I → ℕ,       ∃ G : SimpleGraph I, G.CliqueFree 4 ∧         ∃ a b c : I, a < b ∧ b < c ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧           let past := fun j => {p : I × I | p.1 ≤ j ∧ p.2 ≤ j ∧ G.Adj p.1 p.2}           paint b (past b) a = paint c (past c) a ∧ paint b (past b) a = paint c (past c) b

theorem OMA.solution : OMA.R_Erdos595_erdos_595_R3.H1 := by
  sorry

