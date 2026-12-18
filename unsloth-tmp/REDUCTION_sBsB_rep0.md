# REDUCTION PROOF: sBsB (spreadB x spreadB) rep0 kill — Erdős-827 leaf node
# Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3
# Consolidated t362-t372 (El-Mallakh, lead; lease 43ee8115). All artifacts in
# .oma/scratch/ (t362_*..t372_*), all Lean commits on oma/handoff-2026-12-11.

## Statement

The spreadB x spreadB coexistence system on rep0 — the polynomial system
{M = 0, Q13 = 0, Q8 = 0, Q14 = 0} in (s0..s4) over R, obtained by
cross-multiplying the F2 ratio equations of the t362 dictionary

  P(t) = ((1-t^2)/(1+t^2), 2t/(1+t^2))   (unit circle at origin)
  p0 = P(s0), p1 = P(s1), p2 = P(s2)
  p3 = (p0 + p1) + P(s3),  p4 = (p0 + p2) + P(s4)

— has NO GP-valid real solution: every real solution yields a point
configuration that is GP-degenerate (two points coincide, or four points are
concyclic). M = cap factor / (-8 prod(s_i^2+1)), deg 8, irreducible, deg 2 per
variable; Q13/Q8/Q14 = ratio residuals deg 13/8/14, irreducible, pairwise
coprime; Q8 bilinear in (s0,s3): Q8 = C(s0 s3 - 1) + A1 s0 + A2 s3.

## Reduction chain (status per link)

1. EXACT factor architecture (t363/t364/t367) — COMPLETE:
   N1 = common1 * (-4096)(s1-s2) * Q13
   N2 = nodeA * commonB * (-256)(s0s3+1)(s1-s2)(s1-s4) * Q8,
        nodeA = 4(s2s4+1)^2(s2^2+1)(s4^2+1) > 0 over R (nodeA=0 <=> s2s4+1=0)
   N3 = common3 * (-4096) * Q14
   => nondegenerate coexistence <=> {M,Q13,Q8,Q14} = 0.
   Family scan (exhaustive): the ONLY nontrivial identically-vanishing family
   is T1 = {s1=s4, s2=s3} (+ diagonal, T7 = {s0s1+1, s1=s2=s4}).

2. system => K = 0 (t367 + t371 certification sweep) — NUMERICAL (the only
   non-exact link): 1524 total multi-starts (404 + 1200), 418 roots polished
   to residual < 1e-25 (mpmath dps 60 Newton), ZERO roots with |K| >= 1e-20,
   where the 13-factor locus product is
     K = (s0-s1)(s0-s2)(s1-s2)(s1-s4)(s0-s3)(s2-s3)(s3-s4)
         (s0s3+1)(s1s3+1)(s2s4+1)(s0s4+1)(s0s2+1)(s0s1+1)   [deg 19, 1344 monomials]
   106/106 (t368) and 312/312 (t371) roots map to GP-degenerate configurations
   through the dictionary; 0 GP-valid. Algebraic upgrade path: radical
   membership K in sqrt(<M,Q13,Q8,Q14>) (t373 item).

3. K factor = 0 => exact degeneracy (t368/t369/t370/t372) — COMPLETE,
   KERNEL-CHECKED (Lean, namespace OMA.Geo827 in t369_geom.lean, RC=0
   zero-byte log):
   - Master identities (t368, OMA.Dict827 + re-derived in Geo827):
       ID-DIFF: |P(a)-P(b)|^2 D^2 = 4(a-b)^2[(a+b)^2+(1-ab)^2]
       ID-SUM:  |P(a)+P(b)|^2 D^2 = 4(1+ab)^2[(1-ab)^2+(a+b)^2],  D=(1+a^2)(1+b^2)
       bracket (a+b)^2+(1-ab)^2 > 0 over R => P(a)+P(b)=0 iff ab=-1;
       P injective over R.
   - Vector identities (exact): p4-p2 = P(s0)+P(s4), p3-p1 = P(s0)+P(s3),
     p3-p0 = P(s1)+P(s3), p4-p0 = P(s2)+P(s4).
   - Standalone locus lemmas (kill_locus_degenerate, 10 cases):
       s0s3+1=0 => p3=p1 | s1s3+1=0 => p3=p0 | s2s4+1=0 => p4=p0
       s0s4+1=0 => p2=p4 | s0s2+1=0 => concyclic4{0,1,2,4} (c2=0, unit circle)
       s0s1+1=0 => concyclic4{0,1,2,3} (c1=0, unit circle)
       s0=s1 => p0=p1 | s0=s2 => p0=p2 | s1=s2 => p1=p2
       (s1=s4 AND s2=s3) => p3=p4   [T1; abel: both = p0+p1+p2]
   - slice_kill (t370): on {s1=s4}, Q8 = (s3-s2)(s1-s2)(s1^2+1)^2(s0s2+1)
     => Q8=0 gives s3=s2 (T1) OR s1=s2 OR s0s2=-1.
   - slice23_kill (t372): Q8(a,b,c,c,d) = (d-b)^2(ad+1)(c^2+1)^2 on {s2=s3}
     => s4=s1 (T1) OR s0s4=-1.
   - slice34_kill (t372): M(a,b,c,d,d) = (a-b)(b-c)(ac+1)(d^2+1)^2 on {s3=s4}
     => p0=p1 OR p1=p2 OR concyclic{0,1,2,4}.
   - slice03_kill (t372): M(a,b,c,a,d) = -((b-c)(b-d)(cd+1)(a^2+1)^2) on {s0=s3}
     => p1=p2 OR p3=p4 OR p2=p4 OR p4=p0 OR concyclic{0,1,2,4}.
   - LEDGER: all 13 K-factors covered (10 standalone + s1-s4 + s2-s3 + s3-s4
     + s0-s3 via the three slice theorems). 13/13.

4. Remaining for the FULL leaf statement:
   (a) link 2's algebraic upgrade (radical membership) — or documented-margin
       acceptance of the census step;
   (b) leaf wiring: restate the kill in the leaf's Plane vocabulary from the
       Geo827 kit; List->Finset splice -> the last A2 axiom dies;
   (c) reps 1-2 already killed (t366: N2 locus subset-of-kills);
   (d) exact algebraic A1 certification.

## Supporting exact identities (ring-verified)

- Slice identity: Q14 - (s1-s2)*Q13 = (s2s3+1)*Q12 (deg 12).
- T1 membership (constructive): g = (s4-s1)*B_g + (s3-s2)*V_g for each of
  M, Q13, Q8, Q14 (B_g = g div_{s4}(s4-s1), deg 7/12/7/13; V_g = slice
  quotient) => I subset ideal(T1): the whole T1 family lies in V(I).
- {s2=s3} slice: (s4-s1) divides all four restricted generators (quotients
  deg 7/12/7/13).
- unit_circle_id: (P t).1^2 + (P t).2^2 = 1 (ring after field_simp).

## Lean files (both compile RC=0, zero-byte logs)

- t368_dict.lean (OMA.Dict827): master_diff, master_sum, bracket_pos,
  P_add_zero_of, antipodal_of_P_add_zero, eq_of_P_eq.
- t369_geom.lean (OMA.Geo827): P, p0..p4, concyclic4, P_fst/P_snd,
  unit_circle_id, master_sum, P_add_zero_of, P_add_vec_zero, vector
  identities (p3_sub_p1 etc.), coincide_p3_p1/p3_p0/p4_p0/p2_p4,
  concyclic_0124/0123, coincide_01/02/12, coincide_p3_p4_T1,
  kill_locus_degenerate, Q8at, slice_Q8_id, slice_kill, Mat,
  slice_Q823_id, slice_M34_id, slice_M03_id, slice23_kill, slice34_kill,
  slice03_kill.

## Numerical evidence files

- t367_full_probe.py/.log/.json (404 starts: CONV=370, POLISHED=106, census).
- t367_all_roots.json (all 106 polished roots + relation table).
- t368_degen_check.py/.log + t368_degen_result.json (106/106 GP-degenerate).
- t371_census2.py/.log/.json (1200 starts: CONV=988, POLISHED=312,
  OFF-LOCUS=0 vs K).
- t371_struct.py/.json (membership identities + K stats).
- t372_slices.py/.json, t372_extract.py, t372_residuals.json (slice matrix +
  residual identities).

## Provenance

Turns t362 (dictionary + cap), t363-t364 (factor trees, reps 1-2 kills),
t366 (rep1/rep2 kill pipeline), t367 (rep0 system extraction: M + Q13/Q8/Q14,
family identities, first census), t368 (master identities + Lean Dict827 +
106/106 degeneracy), t369 (Geo827 assembly + kernel-caught false-lemma
finding), t370 (slice_kill), t371 (certification sweep + K + membership
identities + coverage ledger), t372 (slice23/34/03_kill: ledger 13/13).
