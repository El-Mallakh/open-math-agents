import OMAReductions.R_arxiv_2309_16252_R3

/-!
# B2 split: universal-group case + quotient transfer

Credit: @El-Mallakh

Reduction of Nikolov's B2 (hypothesis H2 of the merged reduction R3, step
arxiv-2309.16252.R3.H2): every topologically finitely generated perfect profinite group
contains a dense finitely generated perfect abstract subgroup.

Context: Pagano-Shusterman (arXiv:2609.30200, Thm 1.4) SETTLED B1 - for each d >= 2 a
unique universal d-generated perfect profinite group exists; it is projective and has a
balanced profinite presentation with d generators and d relations. So B2 is the only open
content left in the tree. H1 isolates that content on the canonical universal groups (one
explicit family, known structure theory); H2 is the quotient-transfer lemma, a
formalization of the settled Pagano-Shusterman structure theory rather than new
mathematics. Proving both closes arxiv-2309.16252.R3.H2, hence R3, hence the root.
-/

namespace OMA.R_arxiv_2309_16252_R3_H2_R1

/-- H1 (restricted B2 - the open content): every universal d-generated perfect profinite
 group contains a dense finitely generated perfect abstract subgroup. Nikolov's B2
 quantifies over ALL topologically finitely generated perfect profinite groups; here only
 over the canonical Pagano-Shusterman universal groups. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Q : ProfiniteGrp.{0},
    (∃ t : Finset Q, Dense (Subgroup.closure (t : Set Q) : Set Q)) →
    commutator Q = ⊤ →
    (∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
      (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
      ∃ f : Q →* H, @Continuous Q H _ ⊥ f ∧ Function.Surjective f) →
    ∃ S : Subgroup Q, Dense (S : Set Q) ∧ Group.FG S ∧ commutator S = ⊤

/-- H2 (transfer - formalization of settled literature): every topologically finitely
 generated perfect profinite group is a continuous quotient of a universal group.
 Proof route: P is the inverse limit of its open quotients; each is finite perfect
 (quotients of perfect groups are perfect) and m-generated where m is P's topological
 generating number (m >= 2 unless P is trivial, a perfect profinite group is not
 procyclic); the universal group U_d is projective (arXiv:2609.30200 Thm 1.4), so
 compatible surjections U_d -> P/N_i lift along the cofinal system of open normal
 subgroups to a continuous surjection U_d -> P. -/
def H2 : Prop :=
  ∀ P : ProfiniteGrp.{0},
    (∃ t : Finset P, Dense (Subgroup.closure (t : Set P) : Set P)) →
    commutator P = ⊤ →
    ∃ d : ℕ, 2 ≤ d ∧ ∃ Q : ProfiniteGrp.{0},
      (∃ t : Finset Q, Dense (Subgroup.closure (t : Set Q) : Set Q)) ∧
      commutator Q = ⊤ ∧
      (∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
        (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
        ∃ f : Q →* H, @Continuous Q H _ ⊥ f ∧ Function.Surjective f) ∧
      ∃ f : Q →* P, Continuous f ∧ Function.Surjective f

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R3.H2 := by
  intro h1 h2 P hgen hperf
  obtain ⟨d, hd, Q, hQgen, hQperf, hQuniv, f, hfcont, hfsurj⟩ := h2 P hgen hperf
  obtain ⟨S, hSdense, hSfg, hSperf⟩ := h1 d hd Q hQgen hQperf hQuniv
  refine ⟨Subgroup.map f S, ?_, ?_, ?_⟩
  · -- a continuous surjection sends a dense subgroup to a dense subgroup
    have hu : closure (S : Set Q) = Set.univ := hSdense.closure_eq
    have hsub : Set.univ ⊆ closure (f '' (S : Set Q)) := by
      rw [← Set.image_univ_of_surjective hfsurj, ← hu]
      exact image_closure_subset_closure_image hfcont
    rw [dense_iff_closure_eq, Subgroup.coe_map]
    exact Set.Subset.antisymm (Set.subset_univ _) hsub
  · -- the image of a finitely generated group along a surjection is finitely generated
    let g : S →* P := f.comp S.subtype
    let g' : S →* ↥(Subgroup.map f S) :=
      MonoidHom.codRestrict g _ (fun x => Subgroup.mem_map_of_mem f x.prop)
    have hg' : Function.Surjective g' := by
      intro z
      obtain ⟨y, hy, hxy⟩ := Subgroup.mem_map.mp z.prop
      refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
      exact hxy
    exact Group.fg_of_surjective (hG := hSfg) hg'
  · -- surjective images of perfect groups are perfect
    exact Group.isPerfect_def.mp
      (@Group.IsPerfect.map Q P _ _ S f (Group.isPerfect_def.mpr hSperf))

end OMA.R_arxiv_2309_16252_R3_H2_R1
