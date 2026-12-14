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
      have hlen : yblocksM.length = 3 := by rfl
      rw [List.getD_eq_default (l := yblocksM) (d := []) (by omega : yblocksM.length ≤ k / 3)]
      rfl
    have hlen2 : ynatM.length = 9 := by rfl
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
  | _f + 1, [], _ => true
  | _f + 1, _, [] => true
  | f + 1, x :: xs, y :: ys =>
    if x = y then false
    else if x < y then disjointWalkF f xs (y :: ys)
    else disjointWalkF f (x :: xs) ys

private lemma walk_neF : ∀ (f : Nat), ∀ (l₁ l₂ : List Nat),
    List.Pairwise (· < ·) l₁ → List.Pairwise (· < ·) l₂ →
    disjointWalkF f l₁ l₂ = true → ∀ z ∈ l₁, ∀ w ∈ l₂, z ≠ w := by
  intro f
  induction f with
  | zero =>
    intro l₁ l₂ _ _ h
    have hf : disjointWalkF 0 l₁ l₂ = false := by rfl
    rw [hf] at h
    exact absurd h (by decide)
  | succ f ih =>
    have heq : ∀ (a b : Nat) (as bs : List Nat),
        disjointWalkF (f + 1) (a :: as) (b :: bs) =
          if a = b then false
          else if a < b then disjointWalkF f as (b :: bs)
          else disjointWalkF f (a :: as) bs := by
      intro a b as bs
      rfl
    intro l₁ l₂ pw1 pw2 hwalk
    cases l₁ with
    | nil => intro z hz; exact absurd hz List.not_mem_nil
    | cons x xs =>
      cases l₂ with
      | nil => intro z _ w hw; exact absurd hw List.not_mem_nil
      | cons y ys =>
        intro z hz w hw
        have hp1 := List.pairwise_cons.mp pw1
        have hp2 := List.pairwise_cons.mp pw2
        by_cases hxy : x = y
        · have hf : disjointWalkF (f + 1) (x :: xs) (y :: ys) = false := by
            rw [heq]
            simp [hxy]
          rw [hf] at hwalk
          exact absurd hwalk (by decide)
        · have hne : disjointWalkF (f + 1) (x :: xs) (y :: ys) =
              if x < y then disjointWalkF f xs (y :: ys) else disjointWalkF f (x :: xs) ys := by
            rw [heq]
            simp [hxy]
          rw [hne] at hwalk
          by_cases hlt : x < y
          · have hstep : disjointWalkF f xs (y :: ys) = true := by simpa [hlt] using hwalk
            rcases List.mem_cons.mp hz with rfl | hz'
            · rcases List.mem_cons.mp hw with rfl | hw'
              · exact ne_of_lt hlt
              · exact ne_of_lt (Nat.lt_trans hlt (hp2.1 w hw'))
            · exact ih xs (y :: ys) hp1.2 pw2 hstep z hz' w hw
          · have hyx : y < x := by omega
            have hstep : disjointWalkF f (x :: xs) ys = true := by simpa [hlt] using hwalk
            rcases List.mem_cons.mp hw with rfl | hw'
            · rcases List.mem_cons.mp hz with rfl | hz'
              · exact ne_of_gt hyx
              · exact Ne.symm (ne_of_lt (Nat.lt_trans hyx (hp1.1 z hz')))
            · exact ih (x :: xs) ys pw1 hp2.2 hstep z hz w hw'

example : disjointWalkF 30 [1,3,5] [2,4,6] = true := by rfl
example : disjointWalkF 30 [1,3,5] [3,4] = false := by rfl
example : ∀ z ∈ ([1,3,5] : List Nat), ∀ w ∈ ([2,4,6] : List Nat), z ≠ w :=
  walk_neF 30 [1,3,5] [2,4,6] (strictInc_pairwise _ (by rfl)) (strictInc_pairwise _ (by rfl))
    (by rfl)

-- ===================== part B (r4): folds + PER-NODE split =====================
-- node-split design: each node's certificate is its OWN `decide` theorem
-- (kernel-cheap, isolated recompile); each node's bound is its OWN lemma citing
-- its own certificate; the lifts (hnode_all/hcons_all/hidx_all/hnd_all/hdisj_all)
-- do a 3-case rcases onto the separate per-node lemmas.

example : Disjoint (([1,3,5] : List Nat).toFinset) (([2,4,6] : List Nat).toFinset) := by
  rw [Finset.disjoint_left]
  intro x hx
  rw [List.mem_toFinset] at hx
  rw [List.mem_toFinset]
  intro hx2
  exact walk_neF 30 [1,3,5] [2,4,6] (strictInc_pairwise _ (by rfl)) (strictInc_pairwise _ (by rfl))
    (by rfl) x hx x hx2 rfl

example : ∀ b ∈ ([[1,2,3],[4,5,6]] : List (List Nat)), b.length = 3 := by decide
example : List.Pairwise (·<·) ([1,3,5]) := by decide
example : List.Nodup [1,3,5] := by decide
example : (5 : Nat) ≤ ([1,2,3,4]).sum + 3 := by decide

private lemma all_appendM {α : Type} (p : α → Bool) : ∀ (l₁ l₂ : List α),
    (l₁ ++ l₂).all p = (l₁.all p && l₂.all p) := by
  intro l₁
  induction l₁ with
  | nil => intro _; rfl
  | cons a t ih =>
    intro l₂
    rw [show ((a :: t) ++ l₂).all p = (p a && (t ++ l₂).all p) from rfl,
        show (a :: t).all p = (p a && t.all p) from rfl, ih]
    cases p a <;> simp

private lemma forall_of_allM {α : Type} (p : α → Bool) : ∀ (l : List α),
    l.all p = true → ∀ x ∈ l, p x = true := by
  intro l
  induction l with
  | nil => intro _ _ hx; exact absurd hx List.not_mem_nil
  | cons a t ih =>
    intro hall x hx
    have hal : (a :: t).all p = (p a && t.all p) := rfl
    rw [hal] at hall
    rw [Bool.and_eq_true] at hall
    rcases hall with ⟨ha, hta⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ha
    · exact ih hta x hxt

private lemma all_of_chunksM {α : Type} (p : α → Bool) : ∀ (cs : List (List α)),
    (∀ c ∈ cs, c.all p = true) → (cs.foldr (· ++ ·) []).all p = true := by
  intro cs
  induction cs with
  | nil => intro _; rfl
  | cons b t ih =>
    intro h
    have hfr : (b :: t).foldr (· ++ ·) [] = b ++ t.foldr (· ++ ·) [] := rfl
    rw [hfr, all_appendM]
    have hb : b.all p = true := h b (by rw [List.mem_cons]; exact Or.inl rfl)
    have ht : (t.foldr (· ++ ·) []).all p = true :=
      ih (fun d hd => h d (by rw [List.mem_cons]; exact Or.inr hd))
    simp [hb, ht]

private def zAllM : List Nat := [1,2,3]
private def ZM : List Rat := zAllM.map (fun n => (n : Rat))

-- per-node incidence data: (edge index, dual value), values consistent with yAtM
private def incNat0M : List (Nat × Nat) := [(0,1),(1,2),(2,3)]
private def incNat1M : List (Nat × Nat) := [(3,4),(4,5)]
private def incNat2M : List (Nat × Nat) := [(5,6)]
private def inc0M : List (Nat × Rat) := (incNat0M).map (fun p => (p.1, (p.2 : Rat)))
private def inc1M : List (Nat × Rat) := (incNat1M).map (fun p => (p.1, (p.2 : Rat)))
private def inc2M : List (Nat × Rat) := (incNat2M).map (fun p => (p.1, (p.2 : Rat)))

-- NODE SPLIT: each node's certificate is its own theorem
private theorem node0_cert : (5 : Nat) ≤ (incNat0M.map Prod.snd).sum + zAllM.getD 0 0 := by decide
private theorem node1_cert : (8 : Nat) ≤ (incNat1M.map Prod.snd).sum + zAllM.getD 1 0 := by decide
private theorem node2_cert : (5 : Nat) ≤ (incNat2M.map Prod.snd).sum + zAllM.getD 2 0 := by decide

private def incNatQM : Nat → List (Nat × Nat)
  | 0 => incNat0M
  | 1 => incNat1M
  | 2 => incNat2M
  | _ => []
private def incQM : Nat → List (Nat × Rat)
  | q => (incNatQM q).map (fun p => (p.1, (p.2 : Rat)))
private def uArrM : List Nat := [5,8,5]
private def W : Nat → Rat := fun q => ((uArrM.getD q 0 : Nat) : Rat)
private def kapM : Nat → Rat := fun q => ((zAllM.getD q 0 : Nat) : Rat)
private def S : List Nat := [0,1,2]

-- NODE SPLIT: each node's bound is its own lemma, citing its own certificate
private lemma node0_bound : W 0 ≤ ((incQM 0).map Prod.snd).sum + kapM 0 := by
  show ((uArrM.getD 0 0 : Nat) : Rat) ≤ ((incQM 0).map Prod.snd).sum + ((zAllM.getD 0 0 : Nat) : Rat)
  have hmap : (incQM 0).map Prod.snd = incNat0M.map (fun p => (p.2 : Rat)) := by
    simp [incQM, incNatQM, List.map_map]
  rw [hmap, sum_map_castM, ← Nat.cast_add]
  exact_mod_cast node0_cert

private lemma node1_bound : W 1 ≤ ((incQM 1).map Prod.snd).sum + kapM 1 := by
  show ((uArrM.getD 1 0 : Nat) : Rat) ≤ ((incQM 1).map Prod.snd).sum + ((zAllM.getD 1 0 : Nat) : Rat)
  have hmap : (incQM 1).map Prod.snd = incNat1M.map (fun p => (p.2 : Rat)) := by
    simp [incQM, incNatQM, List.map_map]
  rw [hmap, sum_map_castM, ← Nat.cast_add]
  exact_mod_cast node1_cert

private lemma node2_bound : W 2 ≤ ((incQM 2).map Prod.snd).sum + kapM 2 := by
  show ((uArrM.getD 2 0 : Nat) : Rat) ≤ ((incQM 2).map Prod.snd).sum + ((zAllM.getD 2 0 : Nat) : Rat)
  have hmap : (incQM 2).map Prod.snd = incNat2M.map (fun p => (p.2 : Rat)) := by
    simp [incQM, incNatQM, List.map_map]
  rw [hmap, sum_map_castM, ← Nat.cast_add]
  exact_mod_cast node2_cert

-- the lift matching certificate_duality's hnode shape
private lemma hnode_all : ∀ q ∈ S, W q ≤ ((incQM q).map Prod.snd).sum + kapM q := by
  intro q hq
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 := by simp [S] at hq; exact hq
  rcases hq' with rfl | rfl | rfl
  · exact node0_bound
  · exact node1_bound
  · exact node2_bound

-- NODE SPLIT: per-node consistency (hcons) + bound-index (hidx) lemmas
private lemma hcons0 : ∀ kv ∈ inc0M, kv.2 = YM.getD kv.1 0 := by
  intro kv hkv
  simp only [inc0M, List.mem_map] at hkv
  obtain ⟨p, hp, hpe⟩ := hkv
  have hfold : incNat0M.all (fun q => decide (yAtM q.1 = q.2)) = true := by rfl
  have hall := forall_of_allM (fun q => decide (yAtM q.1 = q.2)) incNat0M hfold p hp
  have hp2 : yAtM p.1 = p.2 := of_decide_eq_true hall
  have hfst : p.1 = kv.1 := congrArg Prod.fst hpe
  have hsnd : (p.2 : Rat) = kv.2 := congrArg Prod.snd hpe
  rw [← hfst, ← hsnd, Y_getDM, ← yAt_eq_getDM_uncond p.1, hp2]

private lemma hcons1 : ∀ kv ∈ inc1M, kv.2 = YM.getD kv.1 0 := by
  intro kv hkv
  simp only [inc1M, List.mem_map] at hkv
  obtain ⟨p, hp, hpe⟩ := hkv
  have hfold : incNat1M.all (fun q => decide (yAtM q.1 = q.2)) = true := by rfl
  have hall := forall_of_allM (fun q => decide (yAtM q.1 = q.2)) incNat1M hfold p hp
  have hp2 : yAtM p.1 = p.2 := of_decide_eq_true hall
  have hfst : p.1 = kv.1 := congrArg Prod.fst hpe
  have hsnd : (p.2 : Rat) = kv.2 := congrArg Prod.snd hpe
  rw [← hfst, ← hsnd, Y_getDM, ← yAt_eq_getDM_uncond p.1, hp2]

private lemma hcons2 : ∀ kv ∈ inc2M, kv.2 = YM.getD kv.1 0 := by
  intro kv hkv
  simp only [inc2M, List.mem_map] at hkv
  obtain ⟨p, hp, hpe⟩ := hkv
  have hfold : incNat2M.all (fun q => decide (yAtM q.1 = q.2)) = true := by rfl
  have hall := forall_of_allM (fun q => decide (yAtM q.1 = q.2)) incNat2M hfold p hp
  have hp2 : yAtM p.1 = p.2 := of_decide_eq_true hall
  have hfst : p.1 = kv.1 := congrArg Prod.fst hpe
  have hsnd : (p.2 : Rat) = kv.2 := congrArg Prod.snd hpe
  rw [← hfst, ← hsnd, Y_getDM, ← yAt_eq_getDM_uncond p.1, hp2]

private lemma hcons_all : ∀ q ∈ S, ∀ kv ∈ incQM q, kv.2 = YM.getD kv.1 0 := by
  intro q hq kv hkv
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 := by simp [S] at hq; exact hq
  rcases hq' with rfl | rfl | rfl
  · exact hcons0 kv hkv
  · exact hcons1 kv hkv
  · exact hcons2 kv hkv

private lemma hidx0 : ∀ kv ∈ inc0M, kv.1 < YM.length := by
  intro kv hkv
  simp only [inc0M, List.mem_map] at hkv
  obtain ⟨p, hp, hpe⟩ := hkv
  have hfold : incNat0M.all (fun q => decide (q.1 < 9)) = true := by rfl
  have hall := forall_of_allM (fun q => decide (q.1 < 9)) incNat0M hfold p hp
  have hlt : p.1 < 9 := of_decide_eq_true hall
  have hfst : p.1 = kv.1 := congrArg Prod.fst hpe
  have hlen : YM.length = 9 := by rfl
  rw [hlen, ← hfst]
  exact hlt

private lemma hidx1 : ∀ kv ∈ inc1M, kv.1 < YM.length := by
  intro kv hkv
  simp only [inc1M, List.mem_map] at hkv
  obtain ⟨p, hp, hpe⟩ := hkv
  have hfold : incNat1M.all (fun q => decide (q.1 < 9)) = true := by rfl
  have hall := forall_of_allM (fun q => decide (q.1 < 9)) incNat1M hfold p hp
  have hlt : p.1 < 9 := of_decide_eq_true hall
  have hfst : p.1 = kv.1 := congrArg Prod.fst hpe
  have hlen : YM.length = 9 := by rfl
  rw [hlen, ← hfst]
  exact hlt

private lemma hidx2 : ∀ kv ∈ inc2M, kv.1 < YM.length := by
  intro kv hkv
  simp only [inc2M, List.mem_map] at hkv
  obtain ⟨p, hp, hpe⟩ := hkv
  have hfold : incNat2M.all (fun q => decide (q.1 < 9)) = true := by rfl
  have hall := forall_of_allM (fun q => decide (q.1 < 9)) incNat2M hfold p hp
  have hlt : p.1 < 9 := of_decide_eq_true hall
  have hfst : p.1 = kv.1 := congrArg Prod.fst hpe
  have hlen : YM.length = 9 := by rfl
  rw [hlen, ← hfst]
  exact hlt

private lemma hidx_all : ∀ q ∈ S, ∀ kv ∈ incQM q, kv.1 < YM.length := by
  intro q hq kv hkv
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 := by simp [S] at hq; exact hq
  rcases hq' with rfl | rfl | rfl
  · exact hidx0 kv hkv
  · exact hidx1 kv hkv
  · exact hidx2 kv hkv

-- NODE SPLIT: per-node nodup (hnd)
private lemma hnd0 : List.Nodup ((incQM 0).map Prod.fst) :=
  pairwise_nodup_lt _ (strictInc_pairwise _ (by rfl))
private lemma hnd1 : List.Nodup ((incQM 1).map Prod.fst) :=
  pairwise_nodup_lt _ (strictInc_pairwise _ (by rfl))
private lemma hnd2 : List.Nodup ((incQM 2).map Prod.fst) :=
  pairwise_nodup_lt _ (strictInc_pairwise _ (by rfl))

private lemma hnd_all : ∀ q ∈ S, List.Nodup ((incQM q).map Prod.fst) := by
  intro q hq
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 := by simp [S] at hq; exact hq
  rcases hq' with rfl | rfl | rfl
  · exact hnd0
  · exact hnd1
  · exact hnd2

-- NODE SPLIT: pairwise edge-set disjointness (hdisj) via walk_neF
private lemma hdisj01 : Disjoint ((inc0M.map Prod.fst).toFinset) ((inc1M.map Prod.fst).toFinset) := by
  rw [Finset.disjoint_left]
  intro x hx
  rw [List.mem_toFinset] at hx
  rw [List.mem_toFinset]
  intro hx2
  exact walk_neF 30 (inc0M.map Prod.fst) (inc1M.map Prod.fst)
    (strictInc_pairwise _ (by rfl)) (strictInc_pairwise _ (by rfl)) (by rfl) x hx x hx2 rfl

private lemma hdisj02 : Disjoint ((inc0M.map Prod.fst).toFinset) ((inc2M.map Prod.fst).toFinset) := by
  rw [Finset.disjoint_left]
  intro x hx
  rw [List.mem_toFinset] at hx
  rw [List.mem_toFinset]
  intro hx2
  exact walk_neF 30 (inc0M.map Prod.fst) (inc2M.map Prod.fst)
    (strictInc_pairwise _ (by rfl)) (strictInc_pairwise _ (by rfl)) (by rfl) x hx x hx2 rfl

private lemma hdisj12 : Disjoint ((inc1M.map Prod.fst).toFinset) ((inc2M.map Prod.fst).toFinset) := by
  rw [Finset.disjoint_left]
  intro x hx
  rw [List.mem_toFinset] at hx
  rw [List.mem_toFinset]
  intro hx2
  exact walk_neF 30 (inc1M.map Prod.fst) (inc2M.map Prod.fst)
    (strictInc_pairwise _ (by rfl)) (strictInc_pairwise _ (by rfl)) (by rfl) x hx x hx2 rfl

private lemma hdisj10 : Disjoint ((inc1M.map Prod.fst).toFinset) ((inc0M.map Prod.fst).toFinset) :=
  hdisj01.symm
private lemma hdisj20 : Disjoint ((inc2M.map Prod.fst).toFinset) ((inc0M.map Prod.fst).toFinset) :=
  hdisj02.symm
private lemma hdisj21 : Disjoint ((inc2M.map Prod.fst).toFinset) ((inc1M.map Prod.fst).toFinset) :=
  hdisj12.symm

private lemma hdisj_all : ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ →
    Disjoint (((incQM q₁).map Prod.fst).toFinset) (((incQM q₂).map Prod.fst).toFinset) := by
  intro q₁ hq1 q₂ hq2 hne
  have hq1' : q₁ = 0 ∨ q₁ = 1 ∨ q₁ = 2 := by simp [S] at hq1; exact hq1
  have hq2' : q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 := by simp [S] at hq2; exact hq2
  rcases hq1' with rfl | rfl | rfl <;> rcases hq2' with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact hdisj01
  · exact hdisj02
  · exact hdisj10
  · exact absurd rfl hne
  · exact hdisj12
  · exact hdisj20
  · exact hdisj21
  · exact absurd rfl hne

private lemma Z_getDM (k : Nat) : ZM.getD k 0 = ((zAllM.getD k 0 : Nat) : Rat) := by
  show (zAllM.map (fun n => (n : Rat))).getD k 0 = ((zAllM.getD k 0 : Nat) : Rat)
  exact List.getD_map (l := zAllM) (d := 0) (f := fun n => (n : Rat)) (n := k)

-- hkap: kap q = Z.getD q 0 (r3's `rw [Z_getDM]` left an unsolved goal; now .symm exact)
private lemma hkapM (q : Nat) : kapM q = ZM.getD q 0 := by
  show ((zAllM.getD q 0 : Nat) : Rat) = ZM.getD q 0
  exact (Z_getDM q).symm

example : kapM 0 = ZM.getD 0 0 := hkapM 0

-- hY / hZ nonnegativity
private lemma hYM : ∀ k < YM.length, 0 ≤ YM.getD k 0 := by
  intro k _
  rw [Y_getDM]
  exact Nat.cast_nonneg _

private lemma hZM : ∀ k < ZM.length, 0 ≤ ZM.getD k 0 := by
  intro k _
  rw [Z_getDM]
  exact Nat.cast_nonneg _

example : ∀ q ∈ S, q < ZM.length := by
  intro q hq
  have hlen : ZM.length = 3 := by rfl
  rw [hlen]
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 := by simp [S] at hq; exact hq
  rcases hq' with rfl | rfl | rfl <;> omega

example : S.Nodup := by decide
