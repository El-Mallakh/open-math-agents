import Mathlib

/-
GapCheckBase.lean (t22) -- SINGLE-DEFINITION HOME for the gapCheck substrate.

Why this file exists: the 36 t385 chunks and the 88 t384 chunks each INLINE their
kit defs at top level (self-contained standalone artifacts), and this toolchain
HARD-ERRORS on co-importing two modules with a shared declaration name
("import dupB failed, environment already contains 'foo' from dupA" -- measured
t22 with dupA/dupB probe oleans). So the assembly cannot import the chunks
together; it imports THIS base (defs + bridge lemmas, compiled once to an olean)
plus per-node/per-prime certificate files whose theorem TYPES reference the base
defs (no duplication => co-importable).

Contents:
  * bandEnumPowAux / bandEnumPow   bounded-exponent divisor enumeration
    (verbatim from probe_t384_pow.lean, t20; max bandEnumPow length = 8192 = 2^13)
  * bandEnumPowAux_cons / _dvd, exists_pow_extract, t384_flatMap_map,
    bandEnumPowAux_map_mul, bandEnumPow_complete   the t20 bridge (soundness +
    completeness over all-primes pe; NO Mathlib factorization API)
  * t385_cascadeBool / t385_gapCheckBool   the gapCheck Bool payload, VERBATIM
    from the emitted chunks (t21): prod(pe-powers) == N0 && cascade-empty over
    bandEnumPow pe. The chunks' per-node theorems t385_gc_<idx> prove these
    literals = true by decide (audit artifacts); the assembly's gapCheckDiv
    reuses THIS def via the fail-closed (P,Q) table lookup.
-/

-- t384 bridge probe -- bandEnumPow: bounded-exponent divisor enumeration for the
-- non-squarefree gap nodes (3575 of 14243; max prod(e_i+1) = 6144, max exponent 6).
-- Design: pe : List (Nat x Nat) = (prime, exponent) pairs; bandEnumPowAux acc pe
-- enumerates { acc * prod p_i^a_i : 0 <= a_i <= e_i } via a foldr whose cons step maps
-- z.1^a over the recursive enumeration and flatMaps over range(z.2+1). Two theorems:
--   bandEnumPowAux_dvd    soundness: every enumerated value divides acc * prod(p_i^e_i)
--   bandEnumPow_complete  completeness: every divisor of prod(p_i^e_i) is enumerated
-- Completeness route: elementary exponent-extraction helper (exists_pow_extract) --
-- NO Mathlib factorization API. Induction on e: p | d case cancels one p
-- (Nat.mul_left_cancel); not-p | d case uses Prime.coprime_iff_not_dvd +
-- Coprime.pow_right + Coprime.dvd_of_dvd_mul_left.

-- (1) definition -------------------------------------------------------------------
def bandEnumPowAux (acc : ℕ) (pe : List (ℕ × ℕ)) : List ℕ :=
  List.foldr (fun (z : ℕ × ℕ) (out : List ℕ) =>
    List.flatMap (fun a => out.map (z.1 ^ a * ·)) (List.range (z.2 + 1))) [acc] pe

def bandEnumPow (pe : List (ℕ × ℕ)) : List ℕ := bandEnumPowAux 1 pe

theorem bandEnumPowAux_cons (acc p e : ℕ) (rest : List (ℕ × ℕ)) :
    bandEnumPowAux acc ((p, e) :: rest)
      = List.flatMap (fun a => (bandEnumPowAux acc rest).map (p ^ a * ·))
          (List.range (e + 1)) := rfl

-- (2) soundness --------------------------------------------------------------------
theorem bandEnumPowAux_dvd (acc : ℕ) (pe : List (ℕ × ℕ)) :
    ∀ {d : ℕ}, d ∈ bandEnumPowAux acc pe →
      d ∣ acc * (pe.map (fun x => x.1 ^ x.2)).prod := by
  induction pe generalizing acc with
  | nil =>
      intro d hd
      have heq : bandEnumPowAux acc [] = [acc] := by simp [bandEnumPowAux]
      rw [heq] at hd
      simp at hd
      subst hd
      simp
  | cons z rest ih =>
      intro d hd
      obtain ⟨p, e⟩ := z
      rw [bandEnumPowAux_cons] at hd
      rw [List.mem_flatMap] at hd
      obtain ⟨a, ha, hd'⟩ := hd
      have ha' : a ≤ e := by
        rw [List.mem_range] at ha; omega
      rw [List.mem_map] at hd'
      obtain ⟨s, hs, hsd⟩ := hd'
      have hih := ih acc hs
      have h1 : p ^ e = p ^ a * p ^ (e - a) := by
        rw [← pow_add]; congr 1; omega
      obtain ⟨c, hc⟩ := hih
      refine ⟨c * p ^ (e - a), ?_⟩
      have hmap : ((p, e) :: rest).map (fun x => x.1 ^ x.2)
          = p ^ e :: (rest.map (fun x => x.1 ^ x.2)) := by simp
      have hL : acc * (p ^ e * (rest.map (fun x => x.1 ^ x.2)).prod)
          = (acc * (rest.map (fun x => x.1 ^ x.2)).prod) * p ^ a * p ^ (e - a) := by
        rw [h1]; ring
      rw [hmap, List.prod_cons, hL, hc, ← hsd]
      ring

-- (3) exponent-extraction helper ----------------------------------------------------
theorem exists_pow_extract (p : ℕ) (hp : Nat.Prime p) :
    ∀ (e d r : ℕ), d ∣ p ^ e * r →
      ∃ a ≤ e, p ^ a ∣ d ∧ d / p ^ a ∣ r := by
  intro e
  induction e with
  | zero =>
      intro d r h
      refine ⟨0, by omega, by simp, ?_⟩
      simpa [pow_zero, Nat.div_one, one_mul] using h
  | succ n ih =>
      intro d r h
      have hpos : 0 < p := hp.pos
      have hpow (k : ℕ) : p ^ (k + 1) = p * p ^ k := by
        rw [show k + 1 = 1 + k by omega, pow_add, pow_one]
      by_cases hpd : p ∣ d
      · obtain ⟨d', hd'⟩ := hpd
        have hdvd' : d' ∣ p ^ n * r := by
          obtain ⟨t, ht⟩ := h
          rw [hd'] at ht
          have ht' : p * (p ^ n * r) = p * (d' * t) := by
            calc p * (p ^ n * r) = p ^ (n + 1) * r := by
                  rw [hpow]; ring
              _ = p * d' * t := ht
              _ = p * (d' * t) := by ring
          have := Nat.mul_left_cancel hpos ht'
          exact ⟨t, this⟩
        obtain ⟨a, ha, ha2, ha3⟩ := ih d' r hdvd'
        refine ⟨a + 1, by omega, ?_, ?_⟩
        · rw [hd', hpow]
          exact Nat.mul_dvd_mul (a := p) (b := p) (c := p ^ a) (d := d')
            (dvd_refl p) ha2
        · rw [hd', hpow, Nat.mul_div_mul_left _ _ hpos]
          exact ha3
      · have hcp : Nat.Coprime d p := Nat.coprime_comm.mp
            ((hp.coprime_iff_not_dvd).mpr hpd)
        have hcp' : Nat.Coprime d (p ^ (n + 1)) := hcp.pow_right (n + 1)
        refine ⟨0, by omega, by simp, ?_⟩
        have hdr : d ∣ r := hcp'.dvd_of_dvd_mul_left h
        simpa [pow_zero, Nat.div_one] using hdr

-- (4) flatMap-map shift + membership plumbing ---------------------------------------
theorem t384_flatMap_map {α β γ : Type} (g : β → γ) (f : α → List β) :
    ∀ (l : List α), (l.flatMap f).map g = l.flatMap (fun x => (f x).map g)
  | [] => rfl
  | a :: l => by
      show (f a ++ l.flatMap f).map g
          = (f a).map g ++ (l.flatMap (fun x => (f x).map g))
      rw [List.map_append, t384_flatMap_map g f l]

theorem bandEnumPowAux_map_mul (acc : ℕ) (rest : List (ℕ × ℕ)) :
    bandEnumPowAux acc rest = (bandEnumPowAux 1 rest).map (acc * ·) := by
  induction rest generalizing acc with
  | nil => simp [bandEnumPowAux]
  | cons z rest ih =>
      obtain ⟨q, e⟩ := z
      rw [bandEnumPowAux_cons, bandEnumPowAux_cons (1 : ℕ), ih, t384_flatMap_map]
      refine congrArg (fun f => List.flatMap f (List.range (e + 1))) ?_
      funext b
      rw [List.map_map, List.map_map]
      congr 1
      funext s
      simp only [Function.comp_apply]
      ring

-- (5) completeness -------------------------------------------------------------------
theorem bandEnumPow_complete (pe : List (ℕ × ℕ))
    (hpe : ∀ q e, (q, e) ∈ pe → Nat.Prime q) :
    ∀ d, d ∣ (pe.map (fun x => x.1 ^ x.2)).prod → d ∈ bandEnumPow pe := by
  induction pe with
  | nil =>
      intro d hd
      have hd1 : d ∣ 1 := by simpa using hd
      have hde : d = 1 := Nat.dvd_one.mp hd1
      subst hde
      simp [bandEnumPow, bandEnumPowAux]
  | cons z rest ih =>
      obtain ⟨p, e⟩ := z
      have hp : Nat.Prime p := hpe p e List.mem_cons_self
      intro d hd
      simp only [List.map_cons, List.prod_cons] at hd
      obtain ⟨a, ha, ha2, ha3⟩ :=
        exists_pow_extract p hp e d (rest.map (fun x => x.1 ^ x.2)).prod hd
      have ha' : a < e + 1 := by omega
      have hrest : ∀ q e', (q, e') ∈ rest → Nat.Prime q :=
        fun q e' hq => hpe q e' (by rw [List.mem_cons]; exact Or.inr hq)
      have hd' : d / p ^ a ∈ bandEnumPow rest := ih hrest (d / p ^ a) ha3
      have heq : bandEnumPow ((p, e) :: rest)
          = List.flatMap (fun a' => (bandEnumPowAux 1 rest).map (p ^ a' * ·))
              (List.range (e + 1)) := rfl
      rw [heq, List.mem_flatMap]
      refine ⟨a, List.mem_range.mpr ha', ?_⟩
      rw [List.mem_map]
      refine ⟨d / p ^ a, hd', ?_⟩
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel ha2

#check @bandEnumPowAux_dvd
#check @bandEnumPow_complete
#check @bandEnumPowAux_map_mul


-- (3) gapCheck Bool payload -- VERBATIM from the emitted t385 chunks (t21).
-- Short-circuit design fact (t21 precheck, 14243/14243): 0 AP survivors on every
-- node => the decide inside t385_cascadeBool's Nat.Prime branch is NEVER forced;
-- primality facts live OUTSIDE the decide (primeP<*> certs).
def t385_cascadeBool (_C D _P Q lo hi k d : ℕ) : Bool :=
  let D2 := 2 * D
  let ap := (d + D2 * Q) % k == 0
  let x := (d + D2 * Q) / k
  let rng := lo ≤ x && x ≤ hi
  let prm := decide (Nat.Prime x)
  let E := D2 * Q * (x - 1)
  let wgt := x * d < E - 1
  ap && rng && prm && wgt

def t385_gapCheckBool (C D P Q lo hi k N0 : ℕ) (pe : List (ℕ × ℕ)) : Bool :=
  ((pe.map (fun x => x.1 ^ x.2)).prod == N0) &&
  (List.all (bandEnumPow pe) (fun d => !t385_cascadeBool C D P Q lo hi k d))
