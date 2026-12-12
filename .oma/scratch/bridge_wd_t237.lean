import Mathlib

/-!
# Parametric weak duality for the L1-MWIS certificate (t237)

This is the piece the t235/t236 notes deferred: the GENERAL assembly theorem,
stated over an abstract finite instance so that any emitted certificate
(X=200, X=1000, or the real X) instantiates it. No data, no reals - only
nonnegative rational duals.

    edge_mass_le : the counting step. Summing the node bounds over a set S
                   costs at most the total edge-dual mass, because S touches
                   each edge at most once (hcount - exactly what L1
                   independence gives: an edge (a,b) has both endpoints in S
                   only if a and b are adjacent).
    weak_duality : the assembly. Node certificate + nonnegative duals + hcount
                   give  sum_{i in S} W i <= sum_e y e + sum_i z i,
                   i.e. the certificate's bound Btilde.

Together with the emitted data (ratPrimes/ratW/ratInc/ratZ/ratB at X=200 and
bigPrimes/bigW/bigInc/bigZ/bigB at X=1000) and the analytic step
log(q/(q-1)) <= 1/(q-1), this closes the bridge: for every L1-independent set
of primes in [7,X),  sum log(q/(q-1)) <= sum 1/(q-1) <= Btilde.
-/

namespace OMA.A254576BridgeWD

/-- COUNTING STEP: summing the per-node edge duals over S is bounded by the
total edge-dual mass, because each edge contributes at most one endpoint. -/
lemma edge_mass_le (y : ℕ × ℕ → ℚ) (E : Finset (ℕ × ℕ)) (S : Finset ℕ)
    (hy : ∀ e ∈ E, 0 ≤ y e)
    (hcount : ∀ e ∈ E, (S.filter (fun i => e.1 = i ∨ e.2 = i)).card ≤ 1) :
    ∑ i ∈ S, ∑ e ∈ E.filter (fun e => e.1 = i ∨ e.2 = i), y e ≤ ∑ e ∈ E, y e := by
  calc ∑ i ∈ S, ∑ e ∈ E.filter (fun e => e.1 = i ∨ e.2 = i), y e
      = ∑ i ∈ S, ∑ e ∈ E, if e.1 = i ∨ e.2 = i then y e else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_filter]
    _ = ∑ e ∈ E, ∑ i ∈ S, if e.1 = i ∨ e.2 = i then y e else 0 := Finset.sum_comm
    _ ≤ ∑ e ∈ E, y e := by
          apply Finset.sum_le_sum
          intro e he
          have h0 : (0 : ℚ) ≤ y e := hy e he
          have hc : (S.filter (fun i => e.1 = i ∨ e.2 = i)).card ≤ 1 := hcount e he
          calc ∑ i ∈ S, (if e.1 = i ∨ e.2 = i then y e else 0)
              = ∑ i ∈ S.filter (fun i => e.1 = i ∨ e.2 = i), y e := by
                  rw [Finset.sum_filter]
            _ = (S.filter (fun i => e.1 = i ∨ e.2 = i)).card • y e := by
                  rw [Finset.sum_const]
            _ ≤ 1 • y e := by
                  rw [nsmul_eq_mul, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) h0
            _ = y e := by simp

set_option maxHeartbeats 800000 in
/-- WEAK DUALITY (the assembly theorem): node certificate + nonnegative duals +
each edge touching S at most once gives the certificate's bound. -/
theorem weak_duality (W z : ℕ → ℚ) (y : ℕ × ℕ → ℚ)
    (E : Finset (ℕ × ℕ)) (S : Finset ℕ)
    (hy : ∀ e ∈ E, 0 ≤ y e)
    (hnode : ∀ i ∈ S, W i ≤ (∑ e ∈ E.filter (fun e => e.1 = i ∨ e.2 = i), y e) + z i)
    (hcount : ∀ e ∈ E, (S.filter (fun i => e.1 = i ∨ e.2 = i)).card ≤ 1) :
    ∑ i ∈ S, W i ≤ ∑ e ∈ E, y e + ∑ i ∈ S, z i := by
  calc ∑ i ∈ S, W i
      ≤ ∑ i ∈ S, ((∑ e ∈ E.filter (fun e => e.1 = i ∨ e.2 = i), y e) + z i) :=
          Finset.sum_le_sum hnode
    _ = (∑ i ∈ S, ∑ e ∈ E.filter (fun e => e.1 = i ∨ e.2 = i), y e) + ∑ i ∈ S, z i := by
          rw [Finset.sum_add_distrib]
    _ ≤ (∑ e ∈ E, y e) + ∑ i ∈ S, z i :=
          add_le_add (edge_mass_le y E S hy hcount)
            (le_rfl : ∑ i ∈ S, z i ≤ ∑ i ∈ S, z i)

/-- COUNTING FROM INDEPENDENCE (t238): if no edge of E has both endpoints in S,
then every edge of E has at most one endpoint in S - the hypothesis hcount that
edge_mass_le needs. This is the exact shape L1 independence gives in the
sibling/H1 leaves (pairwise_no_dvd_pred: no prime factor of n divides another's
q - 1, i.e. no conflict edge (r,s) has both endpoints among n's prime factors).
-/ lemma hcount_of_independent (E : Finset (ℕ × ℕ)) (S : Finset ℕ)
    (hind : ∀ e ∈ E, ¬(e.1 ∈ S ∧ e.2 ∈ S)) :
    ∀ e ∈ E, (S.filter (fun i => e.1 = i ∨ e.2 = i)).card ≤ 1 := by
  intro e he
  by_contra h
  push_neg at h
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp h
  rw [Finset.mem_filter] at ha hb
  have haS : a ∈ S := ha.1
  have hbS : b ∈ S := hb.1
  have ha' : e.1 = a ∨ e.2 = a := ha.2
  have hb' : e.1 = b ∨ e.2 = b := hb.2
  have hboth : e.1 ∈ S ∧ e.2 ∈ S := by
    rcases ha' with h1 | h1
    · have h1S : e.1 ∈ S := by rw [h1]; exact haS
      rcases hb' with h2 | h2
      · exact absurd (h1.symm.trans h2) hne
      · exact ⟨h1S, by rw [h2]; exact hbS⟩
    · have h2S : e.2 ∈ S := by rw [h1]; exact haS
      rcases hb' with h2 | h2
      · exact ⟨by rw [h2]; exact hbS, h2S⟩
      · exact absurd (h1.symm.trans h2) hne
  exact hind e he hboth

set_option maxHeartbeats 800000 in
/-- THE BRIDGE'S FINAL FORM (t238): weak duality for an INDEPENDENT set, with
the counting hypothesis discharged from graph independence. Combined with the
emitted pure-rational certificates and log_le_w (log(q/(q-1)) <= 1/(q-1)) this
is the complete kernel chain for the large-prime-factor gates. -/
theorem weak_duality_independent (W z : ℕ → ℚ) (y : ℕ × ℕ → ℚ)
    (E : Finset (ℕ × ℕ)) (S : Finset ℕ)
    (hy : ∀ e ∈ E, 0 ≤ y e)
    (hnode : ∀ i ∈ S, W i ≤ (∑ e ∈ E.filter (fun e => e.1 = i ∨ e.2 = i), y e) + z i)
    (hind : ∀ e ∈ E, ¬(e.1 ∈ S ∧ e.2 ∈ S)) :
    ∑ i ∈ S, W i ≤ ∑ e ∈ E, y e + ∑ i ∈ S, z i :=
  weak_duality W z y E S hy hnode (hcount_of_independent E S hind)

end OMA.A254576BridgeWD
