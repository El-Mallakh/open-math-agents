import bandCRecDiv_stage

-- r3/r4 LESSON: the default 200k heartbeats deterministically timeout at
-- `whnf` on the zeta-inlined body (bandBsearch/range' literals repeated on
-- both sides); the sound theorem in bandCRecDiv_stage already needed 4M.
-- (Bare command BEFORE any docstring -- docstring-then-set_option is the
-- known parse bug, r5.)
set_option maxHeartbeats 4000000

/-
t37_split_reduction_t37.lean (t37)

SPLIT-CERTIFICATE REDUCTION for the two big skeleton rootRuns.

Context: t36's negative result -- a single native_decide on the whole DFS
(136,133 / 406,107 nodes; leaf-level scan-width sums ~7.0e10 / 1.1e10, exact
via t37_splitcensus.py) does not complete at any practical timeout, guarded or
not. The t37 census (exact clamped mirror; 5/5 smoke checks vs the t29 probe
counts; gap-leaf sets 8,278 / 5,965 EXACT vs census) shows the trees factor
cleanly at level 3: 581 / 4,180 cut states.

This file is the KERNEL HALF of the split route. `bandCRecCut` is `bandCRecDiv`
verbatim except that at states listed in an abstract certification table `cut`
the recursion is REPLACED by the certified Bool. The count component of a cut
state is set to 0 -- only `.1` is ever consumed (the `all Prod.fst` combinator
and `bandCRecDiv_sound` both read `.1` only), so the theorem tracks `.1`.

THEOREM (bandCRecCut_fst_eq): if `cut` is CORRECT on every state it lists
(hcut: the certified value equals the real subtree's `.1`), then
`bandCRecCut cut ...` and `bandCRecDiv ...` agree on `.1` at EVERY state.
Consumption (bandC_elimDiv_via_chunks):
  * per-chunk obligations: `(bandCRecDiv m C D f i prev P Q).1 = true`, one
    SMALL native_decide per cut state (subtree-local, parallelizable);
  * trunk obligation: `(bandCRecCut cut m C D (m-1) 0 39 1 1).1 = true` --
    the DFS above the cut level only (scan-width sum ~1.1e6 at levels <= 3,
    table lookups instead of subtrees), ONE small native_decide;
  * glue via bandCRecDiv_sound gives not BandCSol -- the t29 drop-in
    conclusion.
No computation happens in this file; it is pure transfer. The generator
(gen_t37_split.py) emits the chunk/trunk native_decide files and the cut table.
-/

/-- `bandCRecDiv` with cut-state certification spliced in: at any state whose
`(f, i, prev, P, Q)` key is listed in `cut`, the whole subtree is replaced by
the certified Bool (`.1`); the count component is 0 (irrelevant downstream).
Body verbatim from `bandCRecDiv` (bandCRecDiv_stage, t27) except the two
recursive call sites, which call back into `bandCRecCut`. -/
def bandCRecCut (cut : ℕ → ℕ → ℕ → ℕ → ℕ → Option Bool) (m C D : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, _, _, _ => (true, 1)
  | f + 1, i, prev, P, Q =>
    match cut (f + 1) i prev P Q with
    | some b => (b, 0)
    | none =>
      let D2 := 2 * D
      let k := D2 * Q - C * P
      if k == 0 then (true, 1)
      else
        let lo := max 41 (max (prev + 2) (D2 * Q / k + 1))
        match bandCapAt m C D i with
        | none => (true, 1)
        | some cap =>
          let okp := bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q
          let X0 := f + 1 + 3 + (f + 2) * C * P / k
          if okp lo = false then (true, 1)
          else
            let bnd := bandBsearch okp lo X0 (X0 - lo)
            if f == 0 then
              let hiScan := min bnd (min cap 1000000)
              if lo > hiScan then
                (if 1000000 ≤ cap then
                   (if 1000000 < bnd then gapCheckDiv C D P Q lo bnd else true) else true, 1)
              else
                let xs := (List.range' lo (hiScan - lo + 1)).filter Nat.Prime
                let results := xs.map (fun x => (bandC_leafNoSol C D P Q x, 0))
                (results.all Prod.fst &&
                   (if 1000000 ≤ cap then
                     (if 1000000 < bnd then gapCheckDiv C D P Q lo bnd else true) else true),
                  1 + results.foldr (fun r acc => r.2 + acc) 0)
            else
              let hiScan := if cap < 1000000 then min bnd cap else bnd
              if lo > hiScan then (true, 1)
              else
                let xs := (List.range' lo (hiScan - lo + 1)).filter Nat.Prime
                let results :=
                  xs.map (fun x => bandCRecCut cut m C D f (i + 1) x (P * x) (Q * (x - 1)))
                (results.all Prod.fst, 1 + results.foldr (fun r acc => r.2 + acc) 0)

/-- Pointwise-first-component congruence for `all Prod.fst` over mapped lists
(the only combinator through which child values flow upward). -/
theorem bandCRecCut_listAux {α : Type} {l : List α} {g h : α → Bool × ℕ}
    (hg : ∀ x ∈ l, (g x).1 = (h x).1) :
    (l.map g).all Prod.fst = (l.map h).all Prod.fst := by
  induction l with
  | nil => rfl
  | cons a as ihl =>
    have ha : (g a).1 = (h a).1 := hg a List.mem_cons_self
    have has : ∀ x ∈ as, (g x).1 = (h x).1 := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.all_cons, ha, ihl has]

/-- THE SPLIT REDUCTION. If the certification table `cut` is correct on every
state it lists, the cut DFS agrees with the real DFS on `.1` at every state,
by induction on the fuel argument (the recursion decreases fuel; cut states
are absorbed by `hcut`, all other states reduce to identical guarded bodies
and the recursive leaves are discharged by the IH through `bandCRecCut_listAux`). -/
-- r3/r4/r5 LESSONS: (1) docstring-then-`set_option` (bare or `... in`) is the
-- known parse bug ("unexpected token 'set_option'; expected 'lemma'") -- the
-- set_option moved to right after the imports instead;
-- (2) the LEAF branch's `1000000 < bnd` dike is a 1e6-unrolling trap for
-- `Nat.decLt`'s instance on a literal vs symbolic bandBsearch (r3 timeout),
-- and splitting it produced an ASYMMETRIC `true = gapCheckDiv` goal (r4) --
-- so we case on f FIRST: f = 0 closes by plain rfl (identical bodies), and
-- the recursive branch's remaining dikes all have symbolic/stuck conditions
-- (cheap and symmetric under split);
-- (3) r5: simp commutes `(filter p xs).map g).all Prod.fst` into
-- `xs.all (fun a => !p a || (g a).1)` -- hence the second auxiliary congruence
-- lemma below (pointwise on the combined predicate).
theorem bandCRecCut_allAux {α : Type} {l : List α} {f g : α → Bool}
    (hfg : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a as ihl =>
    simp only [List.all_cons, hfg a List.mem_cons_self,
      ihl (fun x hx => hfg x (List.mem_cons_of_mem _ hx))]

theorem bandCRecCut_fst_eq (m C D : ℕ) (cut : ℕ → ℕ → ℕ → ℕ → ℕ → Option Bool)
    (hcut : ∀ f i prev P Q b, cut f i prev P Q = some b → (bandCRecDiv m C D f i prev P Q).1 = b) :
    ∀ f i prev P Q, (bandCRecCut cut m C D f i prev P Q).1 = (bandCRecDiv m C D f i prev P Q).1 := by
  intro f
  induction f with
  | zero => intro i prev P Q; rfl
  | succ f ih =>
    intro i prev P Q
    cases hc : cut (f + 1) i prev P Q with
    | some b =>
      simp only [bandCRecCut, hc]
      rw [hcut (f + 1) i prev P Q b hc]
    | none =>
      simp only [bandCRecCut, hc, bandCRecDiv]
      cases hcap : bandCapAt m C D i
      · rfl                                              -- cap = none: both (true, 1)
      · cases f with
        | zero => rfl                                    -- `if 0 == 0` reduces; bodies identical
        | succ f' =>
          -- resolve the `if f'+1 == 0` dike (plain simp: beq-to-false rewrite,
          -- then the literal-False condition reduces the dite)
          simp [show ((f' + 1 : ℕ) == 0) = false from rfl]
          -- every remaining dike has a symbolic/stuck condition; each `split`
          -- resolves the SAME condition on both sides at once and `try rfl`
          -- closes the non-recursive branches; repeat' runs until none is left
          repeat' (split <;> try rfl)
          -- remaining goals: the recursive branch(es); children differ only
          -- below `.1`; `Prod.fst` of a literal pair reduces by its equation
          all_goals (first
            | rfl
            | (simp only [Prod.fst]
               first
               | (apply bandCRecCut_listAux
                  intro x _
                  exact ih (i + 1) x (P * x) (Q * (x - 1)))
               | (apply bandCRecCut_allAux
                  intro x _
                  rw [ih (i + 1) x (P * x) (Q * (x - 1))])))

/-- CONSUMPTION: per-chunk certificates + one trunk certificate on `bandCRecCut`
⇒ the t29 drop-in elimination. `hm`/`hG` are exactly bandC_elimDiv's premises. -/
theorem bandC_elimDiv_via_chunks (m C D : ℕ) (hm : 2 ≤ m) (hG : m - 1 ≤ bandCG.length)
    (cut : ℕ → ℕ → ℕ → ℕ → ℕ → Option Bool)
    (hcut : ∀ f i prev P Q b, cut f i prev P Q = some b → (bandCRecDiv m C D f i prev P Q).1 = b)
    (hrun : (bandCRecCut cut m C D (m - 1) 0 39 1 1).1 = true) : ¬ BandCSol m C D := by
  have h1 : (bandCRecDiv m C D (m - 1) 0 39 1 1).1 = true :=
    (bandCRecCut_fst_eq m C D cut hcut (m - 1) 0 39 1 1).symm.trans hrun
  exact bandCRecDiv_sound m C D (m - 1) 0 39 1 1 (by omega) (by omega) (by omega) h1