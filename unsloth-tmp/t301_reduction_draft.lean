import OMAReductions.R_arxiv_2309_16252_R1_H1_R2

/-!
# Reduction arxiv-2309.16252.R1.H1.R2.H2.R1 of step arxiv-2309.16252.R1.H1.R2.H2

Credit: @El-Mallakh

The leaf asks for ONE system of commutator words working at arbitrarily late stages
of every quotient tower of finite perfect d-generated groups. The wiki known_barrier
report: the pigeonhole fails without a uniform bound, since the sets of dictionaries
working at a stage form a family of proper initial segments whose common refinement
can be empty.

This reduction isolates exactly that gap. H1 (uniform finite dictionary set): for
every d >= 2 there is a FINITE set of dictionaries realizing every finite perfect
d-generated group. Given H1, each dictionary's realization set along a tower is an
initial segment (realizations descend along the tower surjections, via the merged
`towerCover`), a finite family of proper initial segments cannot cover all stages
(`Finset.exists_max_image`), and one member then realizes every stage - the leaf's
conclusion with m = k. H2 (per-group realizability) is the weaker companion child:
true unconditionally, since each generator of a perfect group is a product of
commutators, hence the evaluation of a derived-subgroup word.
-/

namespace OMA.R_arxiv_2309_16252_R1_H1_R2_H2_R1

/-- A dictionary: an ordered system of commutator words over a free group. -/
def Dict : Type := Σ n : ℕ, Fin n → commutator (FreeGroup (Fin n))

/-- A dictionary `w` realizes a group `H` when some surjective homomorphism from the
free group on `w.1` generators maps the generators along the equations
`x_i = w_i(x)`. -/
def realizes (w : Dict) (H : Type) [Group H] : Prop :=
  ∃ f : FreeGroup (Fin w.1) →* H, Function.Surjective f ∧
    ∀ i, f (FreeGroup.of i) = f (w.2 i).val

/-- H1 (uniform finite dictionary set): for every `d >= 2`, finitely many
dictionaries realize ALL finite perfect `d`-generated groups. This is the uniform
boundedness the pigeonhole needs; the leaf itself only produces one dictionary per
stage. -/
def H1 : Prop := ∀ d : ℕ, 2 ≤ d →
  ∃ S : Finset Dict, ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
    (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
    ∃ w ∈ S, realizes w H

/-- H2 (per-group realizability): every finite perfect `d`-generated group is
realized by SOME dictionary. Implied by H1; true unconditionally (each generator of
a perfect group is a product of commutators). -/
def H2 : Prop := ∀ d : ℕ, 2 ≤ d →
  ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
    (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
    ∃ w : Dict, realizes w H

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R1_H1_R2.H2 := by
  classical
  intro h1 _h2 d hd T eligible step
  obtain ⟨S, hS⟩ := h1 d hd
  -- realizations descend along the tower surjections
  have desc : ∀ {w : Dict} {m k : ℕ}, k ≤ m → realizes w (T m) → realizes w (T k) := by
    intro w m k hkm h
    obtain ⟨q, hq⟩ := OMA.R_arxiv_2309_16252_R1_H1_R2.towerCover step hkm
    obtain ⟨f, hf, heq⟩ := h
    exact ⟨q.comp f, hq.comp hf, fun i => congrArg q (heq i)⟩
  -- S realizes T 0, hence is nonempty
  obtain ⟨w0, hw0, _⟩ := hS (T 0) (eligible 0).1 (eligible 0).2
  have hS0 : S.Nonempty := ⟨w0, hw0⟩
  -- one member of S realizes every stage
  have key : ∃ w ∈ S, ∀ k, realizes w (T k) := by
    by_contra hnone
    push Not at hnone
    choose f hf using hnone
    let g : Dict → ℕ := fun w => if hw : w ∈ S then f w hw else 0
    have hg : ∀ w ∈ S, ¬ realizes w (T (g w)) := by
      intro w hw
      have hgw : g w = f w hw := dif_pos hw
      rw [hgw]
      exact hf w hw
    obtain ⟨w1, _hw1, hw1max⟩ := Finset.exists_max_image S g hS0
    obtain ⟨w2, hw2, hw2r⟩ :=
      hS (T (g w1 + 1)) (eligible (g w1 + 1)).1 (eligible (g w1 + 1)).2
    have hle : g w2 ≤ g w1 := hw1max w2 hw2
    have hcon : realizes w2 (T (g w2)) := desc (by omega) hw2r
    exact hg w2 hw2 hcon
  obtain ⟨w, _hwS, hw⟩ := key
  exact ⟨w.1, w.2, fun k => ⟨k, le_rfl, hw k⟩⟩

end OMA.R_arxiv_2309_16252_R1_H1_R2_H2_R1
