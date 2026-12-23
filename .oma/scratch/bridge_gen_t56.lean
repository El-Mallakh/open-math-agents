import Mathlib

namespace OMA.BridgeGenT56

theorem foldr_append_getD_block_gen (l : List (List Nat)) (d : Nat) (i : Nat)
    (hl : ∃ m s, l = m ++ [s] ∧ (∀ b ∈ m, b.length = 500) ∧ s.length ≤ 500) :
    (l.foldr (fun a b => a ++ b) []).getD i d
      = (l.getD (i / 500) []).getD (i % 500) d := by
  obtain ⟨m, s, hls, hm, hs⟩ := hl
  have aux : ∀ (m : List (List Nat)) (s : List Nat),
      (∀ b ∈ m, b.length = 500) → s.length ≤ 500 →
      ∀ (i : Nat),
      ((m ++ [s]).foldr (fun a b => a ++ b) []).getD i d
        = ((m ++ [s]).getD (i / 500) []).getD (i % 500) d := by
    intro m
    induction m with
    | nil =>
      intro s _ hs i
      simp only [List.nil_append]
      by_cases hi5 : i < 500
      · have e1 : i / 500 = 0 := Nat.div_eq_of_lt hi5
        have e2 : i % 500 = i := Nat.mod_eq_of_lt hi5
        rw [e1, e2]
        simp [List.foldr]
      · have hge : s.length ≤ i := by omega
        have e1 : i / 500 ≠ 0 := by omega
        obtain ⟨j, hij⟩ := Nat.exists_eq_succ_of_ne_zero e1
        rw [hij, List.getD_cons_succ]
        simp [List.foldr]
        exact s.getD_eq_default d hge
    | cons b t ih =>
      intro s hm hs i
      have hbl : b.length = 500 := hm b (List.mem_cons_self (a := b) (l := t))
      have ht : ∀ x ∈ t, x.length = 500 := fun x hx =>
        hm x (List.mem_cons_of_mem b hx)
      rw [List.cons_append]
      by_cases hi : i < b.length
      · have e1 : i / 500 = 0 := Nat.div_eq_of_lt (by omega)
        have e2 : i % 500 = i := Nat.mod_eq_of_lt (by omega)
        rw [List.foldr_cons, List.getD_append _ _ _ _ hi, e1, e2]
        rfl
      · have hge5 : b.length ≤ i := by omega
        have e1 : i / 500 = (i / 500 - 1) + 1 := by omega
        have hrec := ih s ht hs (i - 500)
        have e2 : (i - 500) / 500 = i / 500 - 1 := by omega
        have e3 : (i - 500) % 500 = i % 500 := by omega
        rw [e2, e3] at hrec
        rw [List.foldr_cons, List.getD_append_right _ _ _ _ hge5, hbl]
        have key : ((b :: (t ++ [s]) : List (List Nat)).getD (i / 500) [])
            = ((t ++ [s]).getD (i / 500 - 1) []) := by
          rw [e1, List.getD_cons_succ]
          congr 1
        rw [key]
        exact hrec
  rw [hls]
  exact aux m s hm hs i

end OMA.BridgeGenT56
