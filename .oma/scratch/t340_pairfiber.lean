import Mathlib

-- t340 scratch: partner double count / local degree consistency (queue item 2).
-- Generic incidence lemma, pure counting, NO geometry:
-- In an incidence structure Inc : Finset (points x circles), suppose
--   * every partner-incidence fiber over a circle through `a` has exactly 2 points
--     (hpar:  "each radius-R circle through a carries exactly 2 other points"), and
--   * every other point b shares exactly 2 circles with a (hcommon:
--     "each pair {a,b} lies on exactly 2 circles"),
-- then   #(circles through a) * 2 = #(X.erase a) * 2,
-- i.e. 2 * #circles(a) = 2 * (n-1)  ==>  #circles(a) = n-1.
-- For the census use case (n = 37): 36 partners * 2 = 72 = 2 * 36 circles.

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- circles of the incidence structure passing through `a` -/
def circlesThrough (Inc : Finset (α × β)) (a : α) : Finset β :=
  (Inc.image Prod.snd).filter (fun c => (a, c) ∈ Inc)

/-- partner incidences of `a`: the incidences (b, c) with b ≠ a -/
def partnerInc (Inc : Finset (α × β)) (a : α) : Finset (α × β) :=
  Inc.filter (fun p => p.1 ≠ a)

theorem partner_double_count (Inc : Finset (α × β)) (X : Finset α) (a : α) (_ha : a ∈ X)
    (hInc : ∀ p ∈ Inc, p.1 ∈ X)
    (hpar : ∀ c ∈ circlesThrough Inc a,
      ((partnerInc Inc a).filter (fun p => p.2 = c)).card = 2)
    (hcommon : ∀ b ∈ X.erase a,
      ((circlesThrough Inc a).filter (fun c => (b, c) ∈ Inc)).card = 2) :
    (circlesThrough Inc a).card * 2 = (X.erase a).card * 2 := by
  -- T := incidences (b,c) with b ∈ X.erase a and (a,c) ∈ Inc, counted both ways
  set S1 := Inc.filter (fun p => p.1 ∈ X.erase a) with hS1
  set S2 := Inc.filter (fun p => p.2 ∈ circlesThrough Inc a) with hS2
  have hS1' : S1 = partnerInc Inc a := by
    ext p; simp only [hS1, partnerInc, mem_filter]
    constructor
    · rintro ⟨hp, hpX⟩; exact ⟨hp, (Finset.mem_erase.mp hpX).1⟩
    · rintro ⟨hp, hne⟩; exact ⟨hp, Finset.mem_erase.mpr ⟨hne, hInc p hp⟩⟩
  have hT : S1.filter (fun p => p.2 ∈ circlesThrough Inc a)
          = S2.filter (fun p => p.1 ∈ X.erase a) := by
    ext p; simp only [hS1, hS2, mem_filter]; tauto
  -- Route A (circles): #T = Σ_{c ∈ circlesThrough} #fiber = #circlesThrough * 2
  have hA : (S1.filter (fun p => p.2 ∈ circlesThrough Inc a)).card
      = (circlesThrough Inc a).card * 2 := by
    rw [← sum_card_fiberwise_eq_card_filter (κ := β) (t := circlesThrough Inc a) (g := Prod.snd)]
    have : ∀ c ∈ circlesThrough Inc a,
        #{p ∈ S1 | p.2 = c} = 2 := by
      intro c hc
      rw [hS1', hpar c hc]
    rw [sum_congr rfl this]
    exact sum_const_nat (fun _ _ => rfl)
  -- Route B (points): #T = Σ_{b ∈ X.erase a} #fiber = (X.erase a).card * 2
  have hB : (S2.filter (fun p => p.1 ∈ X.erase a)).card
      = (X.erase a).card * 2 := by
    rw [← sum_card_fiberwise_eq_card_filter (κ := α) (t := X.erase a) (g := Prod.fst)]
    have : ∀ b ∈ X.erase a,
        #{p ∈ S2 | p.1 = b} = 2 := by
      intro b hb
      have hbij : (S2.filter (fun p => p.1 = b)).card
          = ((circlesThrough Inc a).filter (fun c => (b, c) ∈ Inc)).card := by
        apply Finset.card_bij (fun (p : α × β) _ => p.2)
        · intro p hp
          have hp' := Finset.mem_filter.mp hp
          obtain ⟨x, y⟩ := p
          have hx : x = b := by simpa using hp'.2
          have hy : y ∈ circlesThrough Inc a := (Finset.mem_filter.mp hp'.1).2
          have hInc' : (x, y) ∈ Inc := (Finset.mem_filter.mp hp'.1).1
          simp only [mem_filter]
          refine ⟨hy, ?_⟩
          rw [← hx]; exact hInc'
        · intro p1 hp1 p2 hp2 h
          obtain ⟨x, y⟩ := p1; obtain ⟨u, v⟩ := p2
          have hx : x = b := by simpa using (Finset.mem_filter.mp hp1).2
          have hu : u = b := by simpa using (Finset.mem_filter.mp hp2).2
          exact Prod.ext (hx.trans hu.symm) h
        · intro c hc
          simp only [mem_filter] at hc
          refine ⟨(b, c), ?_, rfl⟩
          simp only [hS2, mem_filter]
          exact ⟨⟨hc.2, hc.1⟩, trivial⟩
      have hgoal : #{p ∈ S2 | p.1 = b} = (S2.filter (fun p => p.1 = b)).card := rfl
      rw [hgoal, hbij, hcommon b hb]
    rw [sum_congr rfl this]
    exact sum_const_nat (fun _ _ => rfl)
  rw [hT] at hA
  omega

/-- cancel the 2: local degree consistency - #circles(a) = #partners -/
theorem card_circlesThrough_eq (Inc : Finset (α × β)) (X : Finset α) (a : α) (ha : a ∈ X)
    (hInc : ∀ p ∈ Inc, p.1 ∈ X)
    (hpar : ∀ c ∈ circlesThrough Inc a,
      ((partnerInc Inc a).filter (fun p => p.2 = c)).card = 2)
    (hcommon : ∀ b ∈ X.erase a,
      ((circlesThrough Inc a).filter (fun c => (b, c) ∈ Inc)).card = 2) :
    (circlesThrough Inc a).card = (X.erase a).card := by
  have h := partner_double_count Inc X a ha hInc hpar hcommon
  omega

/-- census numeric pin (n = 37): 36 partners * 2 = 72 = 2 * 36 -/
theorem pin_72 : (37 - 1) * 2 = 72 := by norm_num

#print axioms partner_double_count
#print axioms card_circlesThrough_eq
#print axioms pin_72
