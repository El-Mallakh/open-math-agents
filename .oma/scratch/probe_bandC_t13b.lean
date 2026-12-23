import Mathlib

#check @List.mem_range'
#check @List.range'
#check @List.mem_filter
#check @List.getD_cons_succ
#check @Nat.div_mul_le_self
#check @List.exists_cons_of_ne_nil
#check @Option.some.inj
#check @Nat.le_div_iff_mul_le
#check @List.one_le_prod_of_one_le
#check @Bool.not_eq_true
#check @Nat.Prime.eq_two_or_odd
#check @Nat.gcd_pos_of_pos_left

def rec1 (f : ℕ) : ℕ → Bool × ℕ
  | 0 => (true, 1)
  | f + 1 =>
    let D2 := 2 * f
    let k := D2 - f
    if k == 0 then (true, 1)
    else
      let lo := max 41 (max (f + 2) (D2 / k + 1))
      let opt : Option ℕ := if f == 3 then some 7 else some 9
      match opt with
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

-- zeta probe: full trace after simp only
example (f c : ℕ) (h : (rec1 (f+1) c).1 = true) : True := by
  simp only [rec1] at h
  trace_state
  trivial

-- dsimp probe
example (f c : ℕ) (h : (rec1 (f+1) c).1 = true) : True := by
  simp only [rec1] at h
  dsimp only at h
  trace_state
  trivial

-- membership via mem_range' actual form
example (s n a : ℕ) (h1 : s ≤ a) (h2 : a < s + n) : a ∈ List.range' s n := by
  rw [List.mem_range']
  exact ⟨a - s, by omega, by omega⟩
