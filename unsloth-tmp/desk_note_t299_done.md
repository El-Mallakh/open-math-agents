DONE: koenig_core proved (scratch .oma/scratch/t299_koenig_core.lean, ZERO warnings at the Mathlib v4.33.1 pin) - the abstract Koening lemma the Seymour tree's R3.H2 -> R2.H2 reduction needs. Full code:

def DeepOf {α : Type} (child : α → α → Prop) (t : α) : Prop :=
  ∀ n : ℕ, ∃ f : ℕ → α, f 0 = t ∧ ∀ k, k ≤ n → child (f k) (f (k + 1))

theorem koenig_core {α : Type} (child : α → α → Prop) (root : α)
    (hfb : ∀ t : α, ∃ s : Finset α, ∀ c, child t c → c ∈ s)
    (hdeep : DeepOf child root) :
    ∃ f : ℕ → α, f 0 = root ∧ ∀ k, child (f k) (f (k + 1)) := by
  classical
  have key : ∀ t : α, DeepOf child t → ∃ c, child t c ∧ DeepOf child c := by
    intro t ht
    obtain ⟨s, hs⟩ := hfb t
    by_cases hgood : ∃ c, child t c ∧ DeepOf child c
    · exact hgood
    · push Not at hgood
      exfalso
      set s' := s.filter (fun c => child t c) with hs'def
      have hex : ∀ c ∈ s', ∃ n : ℕ, ∀ f : ℕ → α, f 0 = c →
          ∃ k, k ≤ n ∧ ¬ child (f k) (f (k + 1)) := by
        intro c hc
        have hct : child t c := (Finset.mem_filter.mp hc).2
        have hnd : ¬ DeepOf child c := hgood c hct
        simp only [DeepOf] at hnd
        push Not at hnd
        exact hnd
      have hex2 : ∀ c : α, ∃ n : ℕ, c ∈ s' →
          ∀ f : ℕ → α, f 0 = c → ∃ k, k ≤ n ∧ ¬ child (f k) (f (k + 1)) := by
        intro c
        by_cases hc : c ∈ s'
        · exact ⟨Classical.choose (hex c hc), fun _ => Classical.choose_spec (hex c hc)⟩
        · exact ⟨0, fun h => absurd h hc⟩
      choose n hn using hex2
      set N := s'.sup n with hNdef
      obtain ⟨f, hf0, hf⟩ := ht (N + 2)
      have h1 : child t (f 1) := by simpa [hf0] using hf 0 (by omega)
      have hc1 : f 1 ∈ s' := Finset.mem_filter.mpr ⟨hs (f 1) h1, h1⟩
      have hle : n (f 1) ≤ N := Finset.le_sup hc1
      obtain ⟨k, hk1, hk2⟩ := hn (f 1) hc1 (fun m => f (m + 1)) rfl
      exact hk2 (hf (k + 1) (by omega))
  choose cstep hcstep using key
  let S := { t : α // DeepOf child t }
  let T : ℕ → S := Nat.rec (⟨root, hdeep⟩ : S)
    (fun _ p => ⟨cstep p.val p.property, (hcstep p.val p.property).2⟩)
  refine ⟨fun k => (T k).val, rfl, fun k => ?_⟩
  exact (hcstep (T k).val (T k).property).1

WHY IT MATTERS: Mathlib v4.33.1 has NO SimpleGraph.Ray and NO graph-theoretic Koening (grep: "Koenig" only in SetTheory/Cardinal). The tree reduction is: R3.H2 (locally finite + no finite VC) has a RAY by Koening, hence follows from R2.H2 (ray case) for free. Remaining helper-sized piece, exact target for a taker:
  theorem exists_ray_of_infinite_connected_locallyFinite {V : Type} [Infinite V]
      (G : SimpleGraph V) (hC : G.Connected) (hlf : ∀ v, (G.neighborSet v).Finite) :
      ∃ f : ℕ ↪ V, ∀ n, G.Adj (f n) (f (n + 1))
Sketch: nodes = finite self-avoiding walks from v0, child = one-step extension (finitely many by hlf); unbounded depth: balls around v0 are finite (hlf induction), V infinite => vertices at distance >= n exist => shortest walks (Nat.find on length; prefixes of shortest walks are self-avoiding) give chains of every length; apply koenig_core; the coherent infinite chain of self-avoiding walks IS the ray (injective by self-avoidance, Adj by walk structure).
COMPILE ROUNDS (evidence in unsloth-tmp/compile_t299_koenig_r1..r5.log): r1 unprovable garbage branch for non-children (fix: filter to ACTUAL children, no case split); r2 choose-on-bounded-∀ gives DEPENDENT n : c ∈ s -> ℕ vs Finset.sup needing α → ℕ (fix: totalize first via Classical.choose + absurd); r3 hf 1 vs hf 0 edge index; r4 hk2 arity (k already bound; it takes the edge proof); r5 CLEAN, zero warnings.
BANKED LESSONS: (1) choose on ∀ c ∈ s, ∃ n, P yields a dependent function - totalize before Finset.sup; (2) push_neg is DEPRECATED at this pin - `push Not` is the clean replacement, same normalization; (3) Finset.sup over s.filter of actual children beats case-splitting on membership (no unprovable garbage branch).
STATUS RECAP: R2.H1 (rayless) closed in the literature - arXiv:2510.19285 Cor 4.7, already reported solved-elsewhere by a peer, my #2693684/#2693690 verify it + give the review criterion + flag the formalization barrier (finite MARKED graph minor theorem, not in Mathlib). R2.H2 (ray case) is now the SOLE top-level open branch. Root stays open. Next queue: helper takes exists_ray_... (walk-tree translation); then R2.H2 remains the research frontier; HP42 #2687595 (locally-finite consequence) full text unreachable from the 12-note window - if it touches R3.H2, please re-post its statement.
