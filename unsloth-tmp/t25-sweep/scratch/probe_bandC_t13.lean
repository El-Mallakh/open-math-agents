import Mathlib

-- API probes
example (m n : ℕ) : m / n * n ≤ m := Nat.div_mul_le_self m n
example (m k : ℕ) : m % k + k * (m / k) = m := Nat.mod_add_div m k
example (a b c : ℕ) (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := Nat.le_div_iff_mul_le hc
example (x : ℕ) (l : List ℕ) : (x :: l).head! = x := by simp
example {l : List ℕ} (h : l ≠ []) : ∃ a as, l = a :: as := List.exists_cons_of_ne_nil h
example (s n a : ℕ) : a ∈ List.range' s n ↔ s ≤ a ∧ a < s + n := List.mem_range'
example {α : Type} (p : α → Bool) (l : List α) (a : α) :
    a ∈ l.filter p ↔ p a = true ∧ a ∈ l := List.mem_filter
example {α : Type} (f : α → α) (l : List α) (a : α) :
    f a ∈ l.map f ↔ ∃ b, b ∈ l ∧ f b = f a := List.mem_map
example {α β : Type} (a : α) (b : β) : (some a : Option α) = some b → a = b := fun h => Option.some.inj h
example {a b c d : ℕ} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := Nat.mul_le_mul h1 h2
example (n : ℕ) (h : n ≠ 0) : 0 < n := Nat.pos_of_ne_zero h
example (a b c : ℕ) : max a b ≤ c ↔ a ≤ c ∧ b ≤ c := max_le_iff
example (b : Bool) : (if b then 1 else 2 : ℕ) = (if b = true then 1 else 2) := rfl
example (a b : ℕ) : min a b ≤ a := Nat.min_le_left a b
example (n : ℕ) : n = 0 ∨ 0 < n := Nat.eq_zero_or_pos n

-- mock of bandCRec shape: structural recursion, lets, if, match, nested ifs
def rec1 (f : ℕ) : ℕ → Bool × ℕ
  | 0 => (true, 1)
  | f + 1 =>
    let D2 := 2 * f
    let k := D2 - f
    if k == 0 then (true, 1)
    else
      let lo := max 41 (max (f + 2) (D2 / k + 1))
      match (if f == 3 then some 7 else some 9) : Option ℕ with
      | none => (true, 1)
      | some cap =>
        let okp := fun _ => true
        let X0 := f + 4
        if okp lo = false then (true, 1)
        else
          let bnd := lo
          let hiScan := if cap < 100 then min bnd cap else bnd
          if lo > hiScan then (true, 1)
          else
            let xs := (List.range' lo (hiScan - lo + 1)).filter (fun _ => true)
            let results := xs.map (fun x =>
              if f == 0 then (true, 0)
              else (rec1 f x, 0))
            (results.all Prod.fst, 1 + results.foldr (fun r acc => r.2 + acc) 0)

example (f c : ℕ) : rec1 (f + 1) c =
    (let D2 := 2 * f
     let k := D2 - f
     if k == 0 then (true, 1)
     else
       let lo := max 41 (max (f + 2) (D2 / k + 1))
       match (if f == 3 then some 7 else some 9) : Option ℕ with
       | none => (true, 1)
       | some cap =>
         let okp := fun _ => true
         let X0 := f + 4
         if okp lo = false then (true, 1)
         else
           let bnd := lo
           let hiScan := if cap < 100 then min bnd cap else bnd
           if lo > hiScan then (true, 1)
           else
             let xs := (List.range' lo (hiScan - lo + 1)).filter (fun _ => true)
             let results := xs.map (fun x =>
               if f == 0 then (true, 0)
               else (rec1 f x, 0))
             (results.all Prod.fst, 1 + results.foldr (fun r acc => r.2 + acc) 0)) := rfl

-- what does simp only [rec1] produce? (zeta behavior probe)
example (f c : ℕ) (h : (rec1 (f+1) c).1 = true) : True := by
  simp only [rec1] at h
  trace_state
  trivial

-- test if_pos/if_neg on Bool-cond if (cond)
example (f c : ℕ) (h1 : ((2 * f - f) == 0) = false) :
    (if (2 * f - f) == 0 then (1,2) else (3,4)) = (3,4) := by
  simp only [h1]

example (f c : ℕ) (hlt : f < 100) :
    (if f < 100 then (1,2) else (3,4)) = (1,2) := by
  simp only [hlt]
