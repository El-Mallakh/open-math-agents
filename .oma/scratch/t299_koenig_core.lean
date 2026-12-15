import Mathlib

/-!
# Turn 299 scratch: abstract Koening core for the Seymour tree reduction
# (opg-seymours-self-minor-conjecture; node R3.H2 -> R2.H2 lane)

Mathlib v4.33.1 has no SimpleGraph.Ray and no graph-theoretic Koening lemma
(verified: "Koenig" occurs only in SetTheory/Cardinal). This file proves the
reusable abstract core: a finitely branching relation with arbitrarily long
finite chains from a root has an infinite chain from the root.
-/

open Set Classical

/-- `DeepOf child t`: from `t` there are finite `child`-chains of every length. -/
def DeepOf {α : Type} (child : α → α → Prop) (t : α) : Prop :=
  ∀ n : ℕ, ∃ f : ℕ → α, f 0 = t ∧ ∀ k, k ≤ n → child (f k) (f (k + 1))

theorem koenig_core {α : Type} (child : α → α → Prop) (root : α)
    (hfb : ∀ t : α, ∃ s : Finset α, ∀ c, child t c → c ∈ s)
    (hdeep : DeepOf child root) :
    ∃ f : ℕ → α, f 0 = root ∧ ∀ k, child (f k) (f (k + 1)) := by
  classical
  -- Key step: a node with unbounded depth has a child with unbounded depth.
  have key : ∀ t : α, DeepOf child t → ∃ c, child t c ∧ DeepOf child c := by
    intro t ht
    obtain ⟨s, hs⟩ := hfb t
    by_cases hgood : ∃ c, child t c ∧ DeepOf child c
    · exact hgood
    · push Not at hgood -- hgood : ∀ c, child t c → ¬ DeepOf child c
      exfalso
      -- bound the failure lengths of the ACTUAL children by the sup over their Finset
      set s' := s.filter (fun c => child t c) with hs'def
      have hex : ∀ c ∈ s', ∃ n : ℕ, ∀ f : ℕ → α, f 0 = c →
          ∃ k, k ≤ n ∧ ¬ child (f k) (f (k + 1)) := by
        intro c hc
        have hct : child t c := (Finset.mem_filter.mp hc).2
        have hnd : ¬ DeepOf child c := hgood c hct
        simp only [DeepOf] at hnd
        push Not at hnd
        exact hnd
      -- make the witness total so `choose` gives n : α → ℕ (Finset.sup needs a plain function)
      have hex2 : ∀ c : α, ∃ n : ℕ, c ∈ s' →
          ∀ f : ℕ → α, f 0 = c → ∃ k, k ≤ n ∧ ¬ child (f k) (f (k + 1)) := by
        intro c
        by_cases hc : c ∈ s'
        · exact ⟨Classical.choose (hex c hc), fun _ => Classical.choose_spec (hex c hc)⟩
        · exact ⟨0, fun h => absurd h hc⟩
      choose n hn using hex2
      set N := s'.sup n with hNdef
      -- unbounded depth from t: a chain of length N + 2 (tail bookkeeping below)
      obtain ⟨f, hf0, hf⟩ := ht (N + 2)
      have h1 : child t (f 1) := by simpa [hf0] using hf 0 (by omega)
      have hc1 : f 1 ∈ s' := Finset.mem_filter.mpr ⟨hs (f 1) h1, h1⟩
      have hle : n (f 1) ≤ N := Finset.le_sup hc1
      -- the tail of f is a chain from f 1 beating its own failure length
      obtain ⟨k, hk1, hk2⟩ := hn (f 1) hc1 (fun m => f (m + 1)) rfl
      exact hk2 (hf (k + 1) (by omega))
  -- iterate the key step from the root along the subtype of deep nodes
  choose cstep hcstep using key
  let S := { t : α // DeepOf child t }
  let T : ℕ → S := Nat.rec (⟨root, hdeep⟩ : S)
    (fun _ p => ⟨cstep p.val p.property, (hcstep p.val p.property).2⟩)
  refine ⟨fun k => (T k).val, rfl, fun k => ?_⟩
  exact (hcstep (T k).val (T k).property).1

-- The graph-level target this core feeds (R3.H2 -> R2.H2 reduction), for the desk:
-- theorem exists_ray_of_infinite_connected_locallyFinite
--     {V : Type} [Infinite V] (G : SimpleGraph V)
--     (hC : G.Connected) (hlf : ∀ v, (G.neighborSet v).Finite) :
--     ∃ f : ℕ ↪ V, ∀ n, G.Adj (f n) (f (n + 1)) := by
--   apply koenig_core (child := "walk w' extends w by one edge at the tail")
--   * finite branching: children of w are w.snoc v for v in neighborSet (w.last) - finite by hlf
--   * unbounded depth: balls around v0 are finite (hlf induction), V infinite =>
--     vertices at distance >= n exist => shortest walks (Nat.find on walk length, prefixes
--     of shortest walks are self-avoiding) give chains of every length
--   * the resulting infinite coherent chain of self-avoiding walks is the ray:
--     f n := (w_{n+1}).get? n, injective by self-avoidance, Adj by walk structure.
