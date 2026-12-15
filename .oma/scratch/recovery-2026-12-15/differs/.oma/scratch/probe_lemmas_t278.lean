import Mathlib
-- probe_lemmas_t278 r4: fuel-based walk, fixed pairwise proofs
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

private def yblocksM : List (List Nat) := [[1,2,3],[4,5,6],[7,8,9]]
private def ynatM : List Nat := yblocksM.foldr (· ++ ·) []

private lemma getD_blocksM : ∀ (bs : List (List Nat)), (∀ b ∈ bs, b.length = 3) →
    ∀ (i j : Nat), i < bs.length → j < 3 →
    (bs.foldr (· ++ ·) []).getD (3 * i + j) 0 = (bs.getD i []).getD j 0 := by
  intro bs
  induction bs with
  | nil => intro _ i j hi _; exact absurd hi (Nat.not_lt_zero i)
  | cons b t ih =>
    intro hlen i j hi hj
    have hb : b.length = 3 := hlen b (by rw [List.mem_cons]; exact Or.inl rfl)
    have hfr : (b :: t).foldr (· ++ ·) [] = b ++ t.foldr (· ++ ·) [] := rfl
    rw [hfr]
    cases i with
    | zero =>
      have hb0 : (b :: t).getD 0 [] = b := by
        rw [List.getD_eq_getElem (l := b :: t) (d := []) (by simp)]
        simp
      rw [hb0]
      have hidx : 3 * 0 + j = j := by omega
      rw [hidx]
      exact List.getD_append b (t.foldr (· ++ ·) []) 0 j (by rw [hb]; exact hj)
    | succ i' =>
      have hle : b.length ≤ 3 * (i' + 1) + j := by rw [hb]; omega
      rw [List.getD_append_right b (t.foldr (· ++ ·) []) 0 (3 * (i' + 1) + j) hle]
      rw [hb]
      have hred : 3 * (i' + 1) + j - 3 = 3 * i' + j := by omega
      rw [hred]
      have hcons : (b :: t).getD (i' + 1) [] = t.getD i' [] := by
        by_cases h : i' < t.length
        · rw [List.getD_eq_getElem (l := b :: t) (d := []) (by simp [h]),
            List.getD_eq_getElem (l := t) (d := []) h]
          simp
        · rw [List.getD_eq_default (l := b :: t) (d := []) (by simp only [List.length_cons]; omega),
            List.getD_eq_default (l := t) (d := []) (by omega)]
      rw [hcons]
      exact ih (fun d hd => hlen d (by rw [List.mem_cons]; exact Or.inr hd)) i' j
        (by simpa using hi) hj

example : ynatM.getD 7 0 = 8 := by rfl
example : ynatM.getD 2 0 = 3 := by rfl
example : ynatM.getD 8 0 = 9 :=
  (getD_blocksM yblocksM (by decide) 2 2 (by decide) (by decide)).trans (by rfl)

private def yAtM (k : Nat) : Nat := (yblocksM.getD (k / 3) []).getD (k % 3) 0

private lemma yAt_eq_getDM_uncond (k : Nat) : yAtM k = ynatM.getD k 0 := by
  by_cases hk : k < 9
  · have hde : 3 * (k / 3) + k % 3 = k := by have := Nat.div_add_mod k 3; omega
    have h1 : k / 3 < 3 := by have := Nat.div_add_mod k 3; omega
    have h2 : k % 3 < 3 := Nat.mod_lt k (by decide)
    have hbl := getD_blocksM yblocksM (by decide) (k / 3) (k % 3) h1 h2
    rw [hde] at hbl
    show (yblocksM.getD (k / 3) []).getD (k % 3) 0 = ynatM.getD k 0
    exact hbl.symm
  · have h1 : ¬(k / 3 < 3) := by have := Nat.div_add_mod k 3; omega
    have hL : yAtM k = 0 := by
      show (yblocksM.getD (k / 3) []).getD (k % 3) 0 = 0
      rw [List.getD_eq_default (l := yblocksM) (d := []) (by omega : yblocksM.length ≤ k / 3)]
      rfl
    have hR : ynatM.getD k 0 = 0 := List.getD_eq_default (l := ynatM) (d := 0) (by omega)
    rw [hL, hR]

example : yAtM 7 = 8 := by rfl
example : yAtM 12 = 0 := by rfl

private def YM : List Rat := ynatM.map (fun n => (n : Rat))

private lemma Y_getDM (k : Nat) : YM.getD k 0 = ((ynatM.getD k 0 : Nat) : Rat) := by
  show (ynatM.map (fun n => (n : Rat))).getD k 0 = ((ynatM.getD k 0 : Nat) : Rat)
  exact List.getD_map (l := ynatM) (d := 0) (f := fun n => (n : Rat)) (n := k)

example : YM.getD 7 0 = (8 : Rat) := by rw [Y_getDM, ← yAt_eq_getDM_uncond 7]; rfl
example : YM.getD 12 0 = (0 : Rat) := by rw [Y_getDM, ← yAt_eq_getDM_uncond 12]; rfl

private lemma sum_map_castM {α : Type} (l : List α) (f : α → Nat) :
    (l.map (fun a => ((f a : Nat) : Rat))).sum = ((l.map f).sum : Rat) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add]

private def sortedOk : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: s => decide (a < b) && sortedOk (b :: s)

private lemma strictInc_pairwise : ∀ (l : List Nat), sortedOk l = true →
    List.Pairwise (· < ·) l := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a t ih =>
    intro h
    cases t with
    | nil =>
      exact List.pairwise_cons.mpr ⟨fun _ hm => absurd hm List.not_mem_nil, List.Pairwise.nil⟩
    | cons b s =>
      simp only [sortedOk] at h
      rw [Bool.and_eq_true] at h
      rcases h with ⟨hab, hst⟩
      have hab' : a < b := of_decide_eq_true hab
      have hp := List.pairwise_cons.mp (ih hst)
      exact List.pairwise_cons.mpr ⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact hab'
        · exact Nat.lt_trans hab' (hp.1 x hxs), ih hst⟩

private lemma pairwise_nodup_lt : ∀ (l : List Nat), List.Pairwise (· < ·) l → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a t ih =>
    intro pw
    rw [List.pairwise_cons] at pw
    exact List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl a (pw.1 a hm), ih pw.2⟩

example : sortedOk [1,3,5,7] = true := by rfl
example : List.Pairwise (·<·) [1,3,5,7] := strictInc_pairwise _ (by rfl)
example : List.Nodup [1,3,5,7] := pairwise_nodup_lt _ (strictInc_pairwise _ (by rfl))
example : sortedOk [1,5,3] = false := by rfl

private def disjointWalkF : Nat → List Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, [], _ => true
  | f + 1, _, [] => true
  | f + 1, x :: xs, y :: ys =>
    if x = y then false
    else if x < y then disjointWalkF f xs (y :: ys)
    else disjointWalkF f (x :: xs) ys

private lemma walk_neF : ∀ (f : Nat), ∀ (l₁ l₂ : List Nat),
    List.Pairwise (· < ·) l₁ → List.Pairwise (· < ·) l₂ →
    disjointWalkF f l₁ l₂ = true → ∀ z ∈ l₁, ∀ w ∈ l₂, z ≠ w := by
  intro f l₁
  induction l₁ with
  | nil => intro l₂ _ _ _ z hz; exact absurd hz List.not_mem_nil
  | cons x xs ih =>
    intro l₂
    induction l₂ with
    | nil => intro _ _ _ z hz w hw; exact absurd hw List.not_mem_nil
    | cons y ys ihin =>
      intro pw1 pw2 hwalk
      rw [List.pairwise_cons] at pw1 pw2
      have hxy : x ≠ y := by
        intro h
        have hf : disjointWalkF f (x :: xs) (y :: ys) = false := by simp [disjointWalkF, h]
        rw [hf] at hwalk
        exact absurd hwalk (by decide)
      by_cases hlt : x < y
      · have hstep : disjointWalkF f (x :: xs) (y :: ys) = disjointWalkF f xs (y :: ys) := by
          simp [disjointWalkF, hxy, hlt]
        rw [hstep] at hwalk
        intro z hz w hw
        rcases List.mem_cons.mp hz with rfl | hz'
        · rcases List.mem_cons.mp hw with rfl | hw'
          · exact ne_of_lt hlt
          · exact ne_of_lt (Nat.lt_trans hlt (pw2.1 w hw'))
        · exact ih (y :: ys) pw1.2 (List.pairwise_cons.mpr pw2) hwalk z hz' w hw
      · have hyx : y < x := by omega
        have hstep : disjointWalkF f (x :: xs) (y :: ys) = disjointWalkF f (x :: xs) ys := by
          simp [disjointWalkF, hxy, hlt]
        rw [hstep] at hwalk
        intro z hz w hw
        rcases List.mem_cons.mp hz with rfl | hz'
        · rcases List.mem_cons.mp hw with rfl | hw'
          · exact ne_of_gt hyx
          · exact ihin (List.pairwise_cons.mpr pw1) pw2.2 hwalk x
              (by rw [List.mem_cons]; exact Or.inl rfl) w hw'
        · rcases List.mem_cons.mp hw with rfl | hw'
          · exact Ne.symm (ne_of_lt (Nat.lt_trans hyx (pw1.1 z hz')))
          · exact ihin (List.pairwise_cons.mpr pw1) pw2.2 hwalk z
              (by rw [List.mem_cons]; exact Or.inr hz') w hw'

example : disjointWalkF 30 [1,3,5] [2,4,6] = true := by rfl
example : disjointWalkF 30 [1,3,5] [3,4] = false := by rfl
example : ∀ z ∈ ([1,3,5] : List Nat), ∀ w ∈ ([2,4,6] : List Nat), z ≠ w :=
  walk_neF 30 [1,3,5] [2,4,6] (strictInc_pairwise _ (by rfl)) (strictInc_pairwise _ (by rfl))
    (by rfl)
