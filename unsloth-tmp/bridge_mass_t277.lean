import Mathlib

/-!
# t277: the MASS/COUNTING step of the X=1.8e6 certificate bridge
(closes the t242 "attempted and diagnosed" gap; the duality assembly is now complete)

Context (t242 docstring, bridge_listed_t242.lean): `weak_duality_listed` needs the
mass bound `hmass : (S.map (fun i => incSum i + z i)).sum <= B`. The counting step
failed there at the NIL case because the induction invariant did not carry the
"used budget". The route diagnosed at t242 is taken here in full:

  the incidence indices of distinct nodes are pairwise-disjoint subsets of
  `Finset.range Y.length`, so summing the node bounds counts each dual value at
  most once and the total is <= Y.sum + Z.sum - NO kernel computation anywhere.

Proven here (all abstract, no data - the 6 MB certificate injection is the next step):

* `sum_range_getD`           : sum over range Y.length of Y.getD . 0 = Y.sum.
* `sum_getD_le_of_nodup`     : a Nodup list of indices < Y.length sums (via getD)
                               to at most Y.sum  [core counting lemma].
* `mass_bound_edge_aux`      : the accumulator induction (private): for every U of
                               already-consumed dual indices,
                               (S.map incSum).sum + sum_U Y.getD <= Y.sum.
* `mass_bound_edge`          : the edge-mass step (U = empty).
* `weak_duality_listed_mass` : hmass in exactly the weak_duality_listed shape.
* `certificate_duality`      : the full assembly - node certificate (File A form)
                               + emitted-pair consistency + disjointness
                               => (S.map W).sum <= Y.sum + Z.sum.

INSTANTIATION PLAN (next step; the data is already kernel-checked, t276):
  nodes = admissible primes q (7 <= q < 1.8e6, q % 5 != 1), indexed 0..101324;
  Y = List of all 142857 edge duals y_e (1e-15 grid integers, viewed in Q);
  Z = List of all 101325 node slacks kappa_q (>= 0);
  inc q = the emitted pairs [edgeIdx, y_e] (cert_check_data_t276.json `nodes`);
  W q = c_q / 10^15 with c_q the File-A node weight ceiling;
  S = the node indices of primeFactors(m) that are admissible and < 1.8e6, for a
      hypothetical solution m of 12*phi(m) = 5*m+1 (the leaf's m-world, omega>=96).
  hnode  = File A (cert_check_full_t276.lean, RC=0): c_q <= sum(incidents) + kappa_q.
  hcons  = the emitted pair values ARE the global duals at their edge indices.
  hidx   = edgeIdx < n_edges (emitter construction).
  hnd    = each edge appears once per node incidence list (emitter invariant).
  hdisj  = S is INDEPENDENT in the witness graph: an edge (r, q), r | q-1, lies in
           inc r and inc q; both endpoints in S would contradict l1_pair_kill_m /
           pairwise_no_dvd_pred (no prime factor of m divides another's q-1), so no
           edge index is shared by two node lists of S.
  hkap   = kappa_q = Z.getD q 0 (Z emitted in node-index order).
  Then: sum_{q in S} log(q/(q-1)) <= sum_{q in S} U_q <= sum c_q/10^15
        = (S.map W).sum <= Y.sum + Z.sum = (E + Z)/10^15 = Btilde
        (dualSumEq : 608145378634098 + 247758819199653 = 855904197833751,
         dual_sum_v2_t276.lean RC=0), with the log <= U_q chain = Lemma L +
        the 32-chunk analytic push (all 101325 instances RC=0, collected t277).
  The remaining counting step (k >= 35217 large factors) is the directed-100-digit
  Decimal argument of cert_regen_t276.py:
      k * log(q_min/(q_min-1)) >= log(12/5) - log(1+2e-81) - Btilde,
  to be kernel-ized as exact rational log bounds (alternating-series sandwiches
  a la Lemma L) + the exact ceiling computation (raw_low 35216.4939 -> J = 35217).

Credit: @El-Mallakh. Compile: lake env lean from /c/fc/formal-conjectures.
-/

namespace OMA.A254576BridgeMass

-- ============ carry-over helpers (private in t242; re-proven here, alpha-polymorphic) ============

private lemma map_sum_congr {α : Type*} {l : List α} {f g : α → ℚ}
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h a (List.mem_cons_self (a := a) (l := t)) ]
      rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private lemma sum_map_le (W z : ℕ → ℚ) (S : List ℕ) (inc : ℕ → List (ℕ × ℚ))
    (hnode : ∀ i ∈ S, W i ≤ ((inc i).map Prod.snd).sum + z i) :
    (S.map W).sum ≤ (S.map (fun i => ((inc i).map Prod.snd).sum + z i)).sum := by
  induction S with
  | nil => simp
  | cons i S' ih =>
      simp only [List.map_cons, List.sum_cons]
      have hi : W i ≤ ((inc i).map Prod.snd).sum + z i :=
        hnode i (List.mem_cons_self (a := i) (l := S'))
      have hrest : (S'.map W).sum
          ≤ (S'.map (fun j => ((inc j).map Prod.snd).sum + z j)).sum :=
        ih (fun j hj => hnode j (List.mem_cons_of_mem i hj))
      linarith

private lemma sum_map_add (l : List ℕ) (f g : ℕ → ℚ) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      abel

-- ============ the range-getD identity ============

lemma sum_range_getD (Y : List ℚ) :
    ∑ k ∈ Finset.range Y.length, Y.getD k 0 = Y.sum := by
  induction Y with
  | nil => simp
  | cons a l ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      have h1 : ∑ k ∈ Finset.range l.length, (a :: l).getD (k + 1) 0
          = ∑ k ∈ Finset.range l.length, l.getD k 0 := by
        apply Finset.sum_congr rfl
        intro k _
        exact List.getD_cons_succ
      have h2 : (a :: l).getD 0 0 = a := List.getD_cons_zero
      rw [h1, h2, ih]
      simp only [List.sum_cons]
      abel

-- ============ core counting lemma ============

lemma sum_getD_le_of_nodup (Y : List ℚ) (l : List ℕ)
    (hY : ∀ k < Y.length, 0 ≤ Y.getD k 0)
    (hlt : ∀ k ∈ l, k < Y.length) (hnd : l.Nodup) :
    (l.map (fun k => Y.getD k 0)).sum ≤ Y.sum := by
  have h1 : (l.map (fun k => Y.getD k 0)).sum = ∑ k ∈ l.toFinset, Y.getD k 0 :=
    (List.sum_toFinset _ hnd).symm
  rw [h1]
  have h2 : ∑ k ∈ l.toFinset, Y.getD k 0
      ≤ ∑ k ∈ Finset.range Y.length, Y.getD k 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_range.mpr (hlt k (List.mem_toFinset.mp hk)))
      (fun i hi _ => hY i (Finset.mem_range.mp hi))
  rw [sum_range_getD] at h2
  exact h2

-- ============ incSum <-> Finset sum ============

private lemma incSum_eq_finsetSum (Y : List ℚ) (l : List (ℕ × ℚ))
    (_hlt : ∀ kv ∈ l, kv.1 < Y.length)
    (hcons : ∀ kv ∈ l, kv.2 = Y.getD kv.1 0)
    (hnd : List.Nodup (l.map Prod.fst)) :
    (l.map Prod.snd).sum = ∑ k ∈ (l.map Prod.fst).toFinset, Y.getD k 0 := by
  have h1 : (l.map Prod.snd).sum = (l.map (fun kv => Y.getD kv.1 0)).sum :=
    map_sum_congr (fun kv hkv => hcons kv hkv)
  have h2 : (l.map (fun kv => Y.getD kv.1 0))
      = (l.map Prod.fst).map (fun k => Y.getD k 0) := by
    rw [List.map_map]
    congr 1
  rw [h1, h2, ← List.sum_toFinset (fun k => Y.getD k 0) hnd]

-- ============ the edge-mass step (accumulator induction; the t242 invariant) ============

private theorem mass_bound_edge_aux (Y : List ℚ) (hY : ∀ k < Y.length, 0 ≤ Y.getD k 0)
    (inc : ℕ → List (ℕ × ℚ)) :
    ∀ (S : List ℕ), S.Nodup →
    (∀ q ∈ S, ∀ kv ∈ inc q, kv.1 < Y.length) →
    (∀ q ∈ S, ∀ kv ∈ inc q, kv.2 = Y.getD kv.1 0) →
    (∀ q ∈ S, List.Nodup ((inc q).map Prod.fst)) →
    (∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ →
      Disjoint (((inc q₁).map Prod.fst).toFinset) (((inc q₂).map Prod.fst).toFinset)) →
    ∀ (U : Finset ℕ), (∀ k ∈ U, k < Y.length) →
      (∀ q ∈ S, Disjoint U (((inc q).map Prod.fst).toFinset)) →
      (S.map (fun q => ((inc q).map Prod.snd).sum)).sum + ∑ k ∈ U, Y.getD k 0 ≤ Y.sum := by
  intro S
  induction S with
  | nil =>
      intro _ _ _ _ _ U hU _
      have h1 : ∑ k ∈ U, Y.getD k 0
          ≤ ∑ k ∈ Finset.range Y.length, Y.getD k 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => Finset.mem_range.mpr (hU k hk))
          (fun i hi _ => hY i (Finset.mem_range.mp hi))
      rw [sum_range_getD] at h1
      simpa using h1
  | cons i S' ih =>
      intro hSnd hidx hcons hnd hdisj U hU hfree
      obtain ⟨hiNotMem, hS'nd⟩ := List.nodup_cons.mp hSnd
      have him : i ∈ (i :: S') := List.mem_cons_self (a := i) (l := S')
      have hi_idx : ∀ kv ∈ inc i, kv.1 < Y.length := fun kv hk => hidx i him kv hk
      have hi_cons : ∀ kv ∈ inc i, kv.2 = Y.getD kv.1 0 := fun kv hk => hcons i him kv hk
      have hi_nd : List.Nodup ((inc i).map Prod.fst) := hnd i him
      have hidx' : ∀ q ∈ S', ∀ kv ∈ inc q, kv.1 < Y.length :=
        fun q hq => hidx q (List.mem_cons_of_mem i hq)
      have hcons' : ∀ q ∈ S', ∀ kv ∈ inc q, kv.2 = Y.getD kv.1 0 :=
        fun q hq => hcons q (List.mem_cons_of_mem i hq)
      have hnd' : ∀ q ∈ S', List.Nodup ((inc q).map Prod.fst) :=
        fun q hq => hnd q (List.mem_cons_of_mem i hq)
      have hdisj' : ∀ q₁ ∈ S', ∀ q₂ ∈ S', q₁ ≠ q₂ →
          Disjoint (((inc q₁).map Prod.fst).toFinset) (((inc q₂).map Prod.fst).toFinset) :=
        fun q₁ hq₁ q₂ hq₂ hne =>
          hdisj q₁ (List.mem_cons_of_mem i hq₁) q₂ (List.mem_cons_of_mem i hq₂) hne
      have hidxK : ∀ k ∈ (inc i).map Prod.fst, k < Y.length := by
        intro k hk
        rcases List.mem_map.mp hk with ⟨kv, hkv, rfl⟩
        exact hi_idx kv hkv
      have hU' : ∀ k ∈ U ∪ ((inc i).map Prod.fst).toFinset, k < Y.length := by
        intro k hk
        rw [Finset.mem_union] at hk
        rcases hk with hk | hk
        · exact hU k hk
        · exact hidxK k (List.mem_toFinset.mp hk)
      have hfree' : ∀ q ∈ S',
          Disjoint (U ∪ ((inc i).map Prod.fst).toFinset)
            (((inc q).map Prod.fst).toFinset) := by
        intro q hq
        rw [Finset.disjoint_union_left]
        refine ⟨hfree q (List.mem_cons_of_mem i hq), ?_⟩
        exact hdisj i him q (List.mem_cons_of_mem i hq)
          (fun h => by subst h; exact hiNotMem hq)
      have hIH := ih hS'nd hidx' hcons' hnd' hdisj'
        (U ∪ ((inc i).map Prod.fst).toFinset) hU' hfree'
      have hKi : ((inc i).map Prod.snd).sum
          = ∑ k ∈ ((inc i).map Prod.fst).toFinset, Y.getD k 0 :=
        incSum_eq_finsetSum Y (inc i) hi_idx hi_cons hi_nd
      have hsumUnion : ∑ k ∈ U ∪ ((inc i).map Prod.fst).toFinset, Y.getD k 0
          = ∑ k ∈ U, Y.getD k 0
            + ∑ k ∈ ((inc i).map Prod.fst).toFinset, Y.getD k 0 :=
        Finset.sum_union (hfree i him)
      have hgoal : ((i :: S').map (fun q => ((inc q).map Prod.snd).sum)).sum
          = ((inc i).map Prod.snd).sum
            + (S'.map (fun q => ((inc q).map Prod.snd).sum)).sum := by
        simp [List.map_cons, List.sum_cons]
      rw [hsumUnion] at hIH
      rw [hgoal, hKi]
      linarith

theorem mass_bound_edge (Y : List ℚ) (hY : ∀ k < Y.length, 0 ≤ Y.getD k 0)
    (S : List ℕ) (inc : ℕ → List (ℕ × ℚ))
    (hSnd : S.Nodup)
    (hidx : ∀ q ∈ S, ∀ kv ∈ inc q, kv.1 < Y.length)
    (hcons : ∀ q ∈ S, ∀ kv ∈ inc q, kv.2 = Y.getD kv.1 0)
    (hnd : ∀ q ∈ S, List.Nodup ((inc q).map Prod.fst))
    (hdisj : ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ →
      Disjoint (((inc q₁).map Prod.fst).toFinset) (((inc q₂).map Prod.fst).toFinset)) :
    (S.map (fun q => ((inc q).map Prod.snd).sum)).sum ≤ Y.sum := by
  have h := mass_bound_edge_aux Y hY inc S hSnd hidx hcons hnd hdisj ∅
    (fun k hk => (Finset.notMem_empty k hk).elim)
    (fun q _ => Finset.disjoint_empty_left _)
  simpa using h

-- ============ hmass in the weak_duality_listed shape ============

theorem weak_duality_listed_mass (kap : ℕ → ℚ) (Y Z : List ℚ) (S : List ℕ)
    (inc : ℕ → List (ℕ × ℚ))
    (hY : ∀ k < Y.length, 0 ≤ Y.getD k 0)
    (hZ : ∀ k < Z.length, 0 ≤ Z.getD k 0)
    (hkap : ∀ q ∈ S, kap q = Z.getD q 0)
    (hSlt : ∀ q ∈ S, q < Z.length) (hSnd : S.Nodup)
    (hidx : ∀ q ∈ S, ∀ kv ∈ inc q, kv.1 < Y.length)
    (hcons : ∀ q ∈ S, ∀ kv ∈ inc q, kv.2 = Y.getD kv.1 0)
    (hnd : ∀ q ∈ S, List.Nodup ((inc q).map Prod.fst))
    (hdisj : ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ →
      Disjoint (((inc q₁).map Prod.fst).toFinset) (((inc q₂).map Prod.fst).toFinset)) :
    (S.map (fun q => ((inc q).map Prod.snd).sum + kap q)).sum ≤ Y.sum + Z.sum := by
  have h3 : (S.map (fun q => ((inc q).map Prod.snd).sum)).sum ≤ Y.sum :=
    mass_bound_edge Y hY S inc hSnd hidx hcons hnd hdisj
  have h4 : (S.map kap).sum ≤ Z.sum := by
    have hke : (S.map kap).sum = (S.map (fun q => Z.getD q 0)).sum :=
      map_sum_congr (fun q hq => hkap q hq)
    rw [hke]
    exact sum_getD_le_of_nodup Z S hZ hSlt hSnd
  have h2 : (S.map (fun q => ((inc q).map Prod.snd).sum)).sum + (S.map kap).sum
      = (S.map (fun q => ((inc q).map Prod.snd).sum + kap q)).sum :=
    (sum_map_add S (fun q => ((inc q).map Prod.snd).sum) kap).symm
  linarith

-- ============ the full duality assembly ============

theorem certificate_duality (W kap : ℕ → ℚ) (Y Z : List ℚ) (S : List ℕ)
    (inc : ℕ → List (ℕ × ℚ))
    (hY : ∀ k < Y.length, 0 ≤ Y.getD k 0)
    (hZ : ∀ k < Z.length, 0 ≤ Z.getD k 0)
    (hnode : ∀ q ∈ S, W q ≤ ((inc q).map Prod.snd).sum + kap q)
    (hkap : ∀ q ∈ S, kap q = Z.getD q 0)
    (hSlt : ∀ q ∈ S, q < Z.length) (hSnd : S.Nodup)
    (hidx : ∀ q ∈ S, ∀ kv ∈ inc q, kv.1 < Y.length)
    (hcons : ∀ q ∈ S, ∀ kv ∈ inc q, kv.2 = Y.getD kv.1 0)
    (hnd : ∀ q ∈ S, List.Nodup ((inc q).map Prod.fst))
    (hdisj : ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ →
      Disjoint (((inc q₁).map Prod.fst).toFinset) (((inc q₂).map Prod.fst).toFinset)) :
    (S.map W).sum ≤ Y.sum + Z.sum := by
  have h1 : (S.map W).sum
      ≤ (S.map (fun q => ((inc q).map Prod.snd).sum + kap q)).sum :=
    sum_map_le W kap S inc hnode
  have h2 : (S.map (fun q => ((inc q).map Prod.snd).sum + kap q)).sum
      ≤ Y.sum + Z.sum :=
    weak_duality_listed_mass kap Y Z S inc hY hZ hkap hSlt hSnd
      hidx hcons hnd hdisj
  linarith

end OMA.A254576BridgeMass
