import Mathlib

/- t53 probe r3: MINI END-TO-END wire-tail discharge, Design B' at scale 1.
   Abstract S, uniform block-getD access, chunk all-theorems, all ten
   certificate_duality hypothesis shapes. Mini data: nodes 0:[0,2] 1:[1,3]
   2:[4,5], Y blocks [10,20,30]/[40,50,60], kappa [7,11,13], c [40,60,80]
   (File-A consistent: 40<=47, 60<=71, 80<=123). LESSONS applied: sentinel
   (999999,[]) not (-1,[]) (Neg Nat trap); Pairwise.imp single binder;
   explicit `decide (x < 6)` predicates + of_decide_eq_true extraction
   ((· < 6) in all-position elaborates awkwardly); no Bool.and_eq_true -
   cases-based .all decomposition. Credit: @El-Mallakh. -/

namespace OMA.A254576WireProbeT53

/- ==== the B=3 foldr-append getD bridge (same script as the banked 500 one) ==== -/
theorem foldr_append_getD_block3 (l : List (List Nat)) (d : Nat) (i : Nat)
    (hl : ∀ b ∈ l, b.length = 3) :
    (l.foldr (fun a b => a ++ b) []).getD i d
      = (l.getD (i / 3) []).getD (i % 3) d := by
  induction l generalizing i with
  | nil => simp [List.getD]
  | cons b t ih =>
    have hb : b.length = 3 := hl b (List.mem_cons_self (a := b) (l := t))
    have ht : ∀ x ∈ t, x.length = 3 := fun x hx => hl x (List.mem_cons_of_mem b hx)
    by_cases hi : i < b.length
    · have h1 : i / 3 = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : i % 3 = i := Nat.mod_eq_of_lt (by omega)
      rw [List.foldr_cons, List.getD_append _ _ _ _ hi, h1, h2]
      rfl
    · rw [List.foldr_cons, List.getD_append_right _ _ _ _ (by omega), hb]
      rw [ih (i - 3) ht]
      have h1 : (i - 3) / 3 = i / 3 - 1 := by omega
      have h2 : (i - 3) % 3 = i % 3 := by omega
      rw [h1, h2]
      rw [show i / 3 = (i / 3 - 1) + 1 by omega]
      rfl

/- ==== mini data ==== -/
def yb0 : List Nat := [10, 20, 30]
def yb1 : List Nat := [40, 50, 60]
def yblocks : List (List Nat) := [yb0, yb1]
def ynat : List Nat := yblocks.foldr (· ++ ·) []
def yAt (k : Nat) : Nat := (yblocks.getD (k / 3) []).getD (k % 3) 0
def zb0 : List Nat := [7, 11, 13]
def zAt (k : Nat) : Nat := ([zb0] : List (List Nat)).getD (k / 3) [] |>.getD (k % 3) 0
def Zl : List Nat := [7, 11, 13]
def cblocksLL : List (List Nat) := [[40, 60, 80]]
def cAt (q : Nat) : Nat := (cblocksLL.getD (q / 3) []).getD (q % 3) 0
def nd0 : List (Nat × List Nat) := [(0, [0, 2]), (1, [1, 3])]
def nd1 : List (Nat × List Nat) := [(2, [4, 5])]
def ndchunks : List (List (Nat × List Nat)) := [nd0, nd1]

def nodeIdx (q : Nat) : List Nat :=
  ((ndchunks.getD (q / 2) []).getD (q % 2) (999999, [])) |>.2
def inc (q : Nat) : List (Nat × ℚ) := (nodeIdx q).map (fun e => (e, (yAt e : ℚ)))
def YQ : List ℚ := ynat.map (fun x => (x : ℚ))
def ZQ : List ℚ := Zl.map (fun x => (x : ℚ))
def W (q : Nat) : ℚ := (cAt q : ℚ)
def kap (q : Nat) : ℚ := (zAt q : ℚ)

def sortedLt : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => a < b && sortedLt (b :: t)

-- PROJECTION form + explicit decide predicate
def okND (e : Nat × List Nat) : Bool := sortedLt e.2
def okRng (e : Nat × List Nat) : Bool := e.2.all (fun x => decide (x < 6))

theorem f_nd0 : nd0.all okND = true ∧ nd0.all okRng = true := by decide
theorem f_nd1 : nd1.all okND = true ∧ nd1.all okRng = true := by decide

/- ==== discharge machinery ==== -/
theorem pairwise_lt_of_sortedLt : ∀ (l : List Nat), sortedLt l = true → List.Pairwise (· < ·) l
  | [], _ => .nil
  | [_], _ => List.Pairwise.cons (by simp) .nil
  | a :: b :: t, h => by
    simp [sortedLt, Bool.and_eq_true] at h
    obtain ⟨hab, ht⟩ := h
    have hpt : List.Pairwise (· < ·) (b :: t) := pairwise_lt_of_sortedLt (b :: t) ht
    have hhead : ∀ y ∈ t, b < y := (List.pairwise_cons.mp hpt).1
    refine List.Pairwise.cons (fun x hx => ?_) hpt
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hab
    · exact Nat.lt_trans hab (hhead x hx')

theorem nodup_of_sortedLt {l : List Nat} (h : sortedLt l = true) : l.Nodup :=
  (pairwise_lt_of_sortedLt l h).imp (fun h => Nat.ne_of_lt h)

theorem all_true_of_mem {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.all p = true → ∀ x ∈ l, p x = true := by
  intro l
  induction l with
  | nil => intro _ x hx; exact absurd hx (by simp)
  | cons a t ih =>
    intro h x hx
    have ha : p a = true := by
      cases hpa : p a
      · simp [hpa] at h
      · rfl
    have ht : t.all p = true := by
      cases hpa : p a
      · simp [hpa] at h
      · simpa [hpa] using h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact ih ht x hx'

theorem sortedLt_node (q : Nat) (hq : q < 4) : sortedLt (nodeIdx q) = true := by
  interval_cases q <;> simp [nodeIdx, ndchunks, nd0, nd1, sortedLt]

theorem rng_node (q : Nat) (hq : q < 4) :
    (nodeIdx q).all (fun x => decide (x < 6)) = true := by
  interval_cases q <;> simp [nodeIdx, ndchunks, nd0, nd1]

-- bridge: yAt access = flattened-list getD
theorem yAt_eq_getD (e : Nat) : yAt e = ynat.getD e 0 := by
  have hb : ∀ b ∈ yblocks, b.length = 3 := by
    intro b hb; simp [yblocks] at hb; rcases hb with rfl | rfl <;> rfl
  have h := foldr_append_getD_block3 yblocks 0 e hb
  show (yblocks.getD (e / 3) []).getD (e % 3) 0 = (yblocks.foldr (fun a b => a ++ b) []).getD e 0
  exact h.symm

/- ==== the ten hypothesis shapes, abstract S ==== -/
variable {S : List Nat}

theorem cast_getD_nonneg (l : List Nat) :
    ∀ (j : Nat), j < l.length → 0 ≤ (l.map (fun x => (x : ℚ))).getD j 0 := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons a t ih =>
    intro j hj
    cases j with
    | zero =>
      show (0 : ℚ) ≤ ((a : ℚ))
      exact_mod_cast Nat.zero_le a
    | succ j =>
      have hjt : j < t.length := by
        have : (t.map (fun x => (x : ℚ))).length = t.length := by simp
        simpa using hj
      simpa using ih j hjt

theorem hY_shape : ∀ k < YQ.length, 0 ≤ YQ.getD k 0 :=
  fun k hk => cast_getD_nonneg ynat k hk

theorem hZ_shape : ∀ k < ZQ.length, 0 ≤ ZQ.getD k 0 :=
  fun k hk => cast_getD_nonneg Zl k hk

theorem hkap_shape (hS : ∀ q ∈ S, q < 3) : ∀ q ∈ S, kap q = ZQ.getD q 0 := by
  intro q hq
  have hq3 : q < 3 := hS q hq
  interval_cases q <;> decide

theorem hSlt_shape (hS : ∀ q ∈ S, q < 3) : ∀ q ∈ S, q < ZQ.length := by
  intro q hq
  have hq3 : q < 3 := hS q hq
  have : ZQ.length = 3 := by decide
  omega

-- shared range fact for the index-shape discharges
theorem idx_lt_six (hS : ∀ q ∈ S, q < 4) (q : Nat) (hq : q ∈ S) (e : Nat)
    (he : e ∈ nodeIdx q) : e < 6 := by
  have hr : (nodeIdx q).all (fun x => decide (x < 6)) = true := rng_node q (by exact hS q hq)
  exact of_decide_eq_true (all_true_of_mem (fun x => decide (x < 6)) (nodeIdx q) hr e he)

theorem hidx_shape (hS : ∀ q ∈ S, q < 4) :
    ∀ q ∈ S, ∀ kv ∈ inc q, kv.1 < YQ.length := by
  intro q hq kv hkv
  rcases List.mem_map.mp hkv with ⟨e, he, rfl⟩
  have hrng := idx_lt_six hS q hq e he
  have hlen : YQ.length = 6 := by decide
  show e < YQ.length
  omega

theorem hcons_shape (hS : ∀ q ∈ S, q < 4) :
    ∀ q ∈ S, ∀ kv ∈ inc q, kv.2 = YQ.getD kv.1 0 := by
  intro q hq kv hkv
  rcases List.mem_map.mp hkv with ⟨e, he, rfl⟩
  have h4 : YQ.getD e 0 = (ynat.getD e 0 : ℚ) := by
    show (ynat.map (fun x => (x : ℚ))).getD e 0 = (ynat.getD e 0 : ℚ)
    have hm := List.getD_map (f := fun x => (x : ℚ)) (l := ynat) (n := e) (d := 0)
    rw [Nat.cast_zero] at hm
    exact hm
  calc ((e, (yAt e : ℚ)) : Nat × ℚ).2 = (yAt e : ℚ) := by rfl
    _ = (ynat.getD e 0 : ℚ) := by exact_mod_cast yAt_eq_getD e
    _ = YQ.getD e 0 := h4.symm

theorem inc_fst (q : Nat) : (inc q).map Prod.fst = nodeIdx q := by
  simp only [inc, List.map_map]
  rw [show (Prod.fst ∘ fun e => (e, (yAt e : ℚ))) = id from by funext x; rfl,
    List.map_id]

theorem hnd_shape (hS : ∀ q ∈ S, q < 4) :
    ∀ q ∈ S, List.Nodup ((inc q).map Prod.fst) := by
  intro q hq
  rw [inc_fst q]
  exact nodup_of_sortedLt (sortedLt_node q (by exact hS q hq))

theorem hdisj_shape (hS : ∀ q ∈ S, q < 4) :
    ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ →
      Disjoint (((inc q₁).map Prod.fst).toFinset) (((inc q₂).map Prod.fst).toFinset) := by
  intro q₁ hq₁ q₂ hq₂ hne
  rw [inc_fst q₁, inc_fst q₂]
  have hq₁4 : q₁ < 4 := hS q₁ hq₁
  have hq₂4 : q₂ < 4 := hS q₂ hq₂
  interval_cases q₁ <;> interval_cases q₂
  all_goals first
    | exact absurd rfl hne
    | decide

theorem cast_sum_yAt (l : List Nat) :
    (l.map (fun e => (yAt e : ℚ))).sum = (((l.map yAt).sum : ℕ) : ℚ) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih]

theorem inc_snd (q : Nat) :
    (inc q).map Prod.snd = (nodeIdx q).map (fun e => (yAt e : ℚ)) := by
  simp only [inc, List.map_map]
  congr 1

theorem hnode_shape (hS : ∀ q ∈ S, q < 3) :
    ∀ q ∈ S, W q ≤ ((inc q).map Prod.snd).sum + kap q := by
  intro q hq
  have hq3 : q < 3 := hS q hq
  have hnat : cAt q ≤ ((nodeIdx q).map yAt).sum + zAt q := by
    interval_cases q <;> decide
  have hc := (Nat.cast_le (α := ℚ)).mpr hnat
  rw [Nat.cast_add] at hc
  -- hc : (cAt q : ℚ) ≤ ((nodeIdx q).map yAt).sum + (zAt q : ℚ)
  have h1 : ((inc q).map Prod.snd).sum
      = ((((nodeIdx q).map yAt).sum : ℕ) : ℚ) := by
    rw [inc_snd q, cast_sum_yAt]
  rw [h1]
  exact hc

end OMA.A254576WireProbeT53
