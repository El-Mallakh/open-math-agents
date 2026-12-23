import Mathlib

/- t53 GENERATED (hand): the uniform-block getD bridge - the ONE new proof object
   the wire tail needs. All certificate blocks are EXACTLY 500 wide (asserted in
   every generator), so getD on the flattened foldr-append list equals the
   two-level block-getD access yAt/zAt use. Induction on the block list,
   case split i < 500 vs i >= 500, omega closes the div/mod arithmetic
   (omega handles / and % by literals). Credit: @El-Mallakh. -/

namespace OMA.A254576BridgeT53

theorem foldr_append_getD_block (l : List (List Nat)) (d : Nat) (i : Nat)
    (hl : ∀ b ∈ l, b.length = 500) :
    (l.foldr (fun a b => a ++ b) []).getD i d
      = (l.getD (i / 500) []).getD (i % 500) d := by
  induction l generalizing i with
  | nil => simp [List.getD]
  | cons b t ih =>
    have hb : b.length = 500 := hl b (List.mem_cons_self (a := b) (l := t))
    have ht : ∀ x ∈ t, x.length = 500 :=
      fun x hx => hl x (List.mem_cons_of_mem b hx)
    by_cases hi : i < b.length
    · -- i < 500: first block, in-block index
      have h1 : i / 500 = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : i % 500 = i := Nat.mod_eq_of_lt (by omega)
      rw [List.foldr_cons, List.getD_append _ _ _ _ hi, h1, h2]
      rfl
    · -- i >= 500: skip the first block, recurse on t
      rw [List.foldr_cons, List.getD_append_right _ _ _ _ (by omega), hb]
      rw [ih (i - 500) ht]
      have h1 : (i - 500) / 500 = i / 500 - 1 := by omega
      have h2 : (i - 500) % 500 = i % 500 := by omega
      rw [h1, h2]
      rw [show i / 500 = (i / 500 - 1) + 1 by omega]
      rfl

end OMA.A254576BridgeT53
