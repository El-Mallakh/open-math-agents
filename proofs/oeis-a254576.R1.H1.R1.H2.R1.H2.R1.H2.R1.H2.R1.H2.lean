import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Step H2 of reduction oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 - the EQUATION-LEVEL CORE

Statement (n-world): no n with n != 0, Squarefree n, n = 95 mod 96, coprime to 15,
omega(n) >= 98, |{q in primeFactors : q > 541}| >= 113 satisfies n + 1 = 3*phi(n).

Plan (desk note 2626313):
  1. n-world gates: factors >= 7 (factor_ge_7, kernel-checked this turn); 2-adic
     2^omega | phi(n) => n = 3 mod 4; MOD-4 PARITY: #{q = 3 mod 4} is ODD
     (mod4_parity, kernel-checked this turn - the banked t82 rigidity);
  2. internally |L| >= 845 via the banked omega98_large_cap_cert_B14 certificate
     (14-clause B14 = 1.4127299852, margin 4.85e-5 - copy from the merged omega=97
     proof, ns OMA.A254576E97; makes the |L| >= 113 hypothesis redundant) - TODO;
  3. equation-level kill on the omega >= 845 constrained family - OPEN (t82:
     congruence content exhausted, saturation real at |L|=845, landing width ~1e-2700;
     vectors: exact-invariant search over the pinned tree, pinned-residue counting
     with the mod-4 parity filter).

Banked lemmas below are copies of kernel-checked results from the merged omega=97
proof (proofs/oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean, ns OMA.A254576E97).
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

-- ============ banked copies (merged omega=97 proof, ns OMA.A254576E97) ============

lemma two_pow_dvd_prod (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ s, 2 ∣ f x) :
    2 ^ s.card ∣ ∏ x ∈ s, f x := by
  classical
  revert h
  refine Finset.induction_on s ?base ?step
  · intro _; simp
  · intro a s ha ih h
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ]
    have h2 : 2 ∣ f a := h a (Finset.mem_insert_self a s)
    have hrest : 2 ^ s.card ∣ ∏ x ∈ s, f x :=
      ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    obtain ⟨j, hj⟩ := h2
    obtain ⟨k, hk⟩ := hrest
    use j * k
    rw [hj, hk]
    ring

/-- Bridge: for squarefree q != 0, phi(q) = prod over prime factors of (p - 1). -/
lemma phi_eq_prod_pred (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

-- ============ new this turn (probe-verified, compile_log_probe_mod4_r1.log RC=0) ============

/-- Every prime factor of n is >= 7 (n = 95 mod 96, coprime to 15). -/
lemma factor_ge_7 (n : ℕ) (h95 : n % 96 = 95) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (q : ℕ) (hq : q ∈ n.primeFactors) : 7 ≤ q := by
  have hpp := Nat.prime_of_mem_primeFactors hq
  have hpd := Nat.dvd_of_mem_primeFactors hq
  have hodd : n % 2 = 1 := by omega
  have hq2 : q % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2' | h2'
    · exfalso
      have hdvd : 2 ∣ n := by rw [← h2']; exact hpd
      rw [Nat.dvd_iff_mod_eq_zero] at hdvd
      omega
    · exact h2'
  have hq3 : q ≠ 3 := by
    intro h
    rw [h] at hpd
    exact h3 hpd
  have hq5 : q ≠ 5 := by
    intro h
    rw [h] at hpd
    exact h5 hpd
  have := hpp.two_le
  omega

/-- MOD-4 PARITY (banked t82, formalized): any solution n of n + 1 = 3*phi(n)
with n squarefree, n = 95 mod 96, omega(n) >= 2 has an ODD number of prime
factors q = 3 mod 4. Proof: 2^omega | phi(n) = prod(q-1), omega >= 2 =>
4 | n+1 => n = 3 mod 4; n = prod q (squarefree), each odd q = 1 or 3 mod 4
=> n = 3^k mod 4 with k = #{q = 3 mod 4}; 3^k = 3 mod 4 iff k odd
(9 = 1 mod 4, period 2). -/
lemma mod4_parity (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (h95 : n % 96 = 95)
    (hcard : 2 ≤ n.primeFactors.card) (heq : n + 1 = 3 * n.totient) :
    (n.primeFactors.filter (fun q => q % 4 = 3)).card % 2 = 1 := by
  -- Step 1: 4 | n + 1 (2-adic gate: 2^omega | phi(n), omega >= 2)
  have hodd : n % 2 = 1 := by omega
  have h2 : ∀ p ∈ n.primeFactors, 2 ∣ p - 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hodd' : p % 2 = 1 := by
      rcases hpp.eq_two_or_odd with h2' | h2'
      · exfalso
        have hdvd : 2 ∣ n := by rw [← h2']; exact hpd
        rw [Nat.dvd_iff_mod_eq_zero] at hdvd
        omega
      · exact h2'
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have h3 : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (p - 1) :=
    two_pow_dvd_prod n.primeFactors (fun p => p - 1) h2
  have h4 : 2 ^ 2 ∣ ∏ p ∈ n.primeFactors, (p - 1) :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h3
  rw [← phi_eq_prod_pred n hn0 hsq] at h4
  have h5 : 4 ∣ n + 1 := by
    rw [heq, Nat.mul_comm]
    exact h4.mul_right 3
  have h6 : n % 4 = 3 := by
    have h7 : (n + 1) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h5
    omega
  -- Step 2: n = prod of prime factors (squarefree)
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  -- Step 3: split primeFactors into q = 1 mod 4 and q = 3 mod 4 parts
  have hodd4 : ∀ q ∈ n.primeFactors, q % 4 = 1 ∨ q % 4 = 3 := by
    intro q hq
    have hpp := Nat.prime_of_mem_primeFactors hq
    have hpd := Nat.dvd_of_mem_primeFactors hq
    have : q % 2 = 1 := by
      rcases hpp.eq_two_or_odd with h2' | h2'
      · exfalso
        have hdvd : 2 ∣ n := by rw [← h2']; exact hpd
        rw [Nat.dvd_iff_mod_eq_zero] at hdvd
        omega
      · exact h2'
    omega
  set A := n.primeFactors.filter (fun q => q % 4 = 1)
  set B := n.primeFactors.filter (fun q => q % 4 = 3)
  have hunion : A ∪ B = n.primeFactors := by
    ext q
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hq, -⟩ | ⟨hq, -⟩) <;> exact hq
    · intro hq
      rcases hodd4 q hq with h1 | h3'
      · exact Or.inl ⟨hq, h1⟩
      · exact Or.inr ⟨hq, h3'⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have h1 : q % 4 = 1 := (Finset.mem_filter.mp hq1).2
    have h3 : q % 4 = 3 := (Finset.mem_filter.mp hq2).2
    omega
  have hA : ∏ q ∈ A, q ≡ 1 [MOD 4] := by
    apply Nat.ModEq.prod_one
    intro q hq
    have h1 : q % 4 = 1 := (Finset.mem_filter.mp hq).2
    show q % 4 = 1 % 4
    omega
  have hB : ∏ q ∈ B, q ≡ 3 ^ B.card [MOD 4] := by
    have h1 : ∏ q ∈ B, q ≡ ∏ q ∈ B, (3 : ℕ) [MOD 4] := by
      apply Nat.ModEq.prod
      intro q hq
      have h3 : q % 4 = 3 := (Finset.mem_filter.mp hq).2
      show q % 4 = 3 % 4
      omega
    rwa [Finset.prod_const] at h1
  have hstep : n ≡ 3 ^ B.card [MOD 4] := by
    rw [← hprod, ← hunion, Finset.prod_union hdisj]
    simpa using Nat.ModEq.mul hA hB
  have hfin : 3 ^ B.card % 4 = 3 := by
    have hmod : n % 4 = (3 ^ B.card) % 4 := hstep
    omega
  -- Step 4: 3^k % 4 = 3 forces k odd (else k = 2t, 3^k = 9^t = 1 mod 4)
  by_contra h
  have h2' : B.card % 2 = 0 := by omega
  obtain ⟨t, ht⟩ : ∃ t, B.card = 2 * t := ⟨B.card / 2, by omega⟩
  have h91 : (9 : ℕ) ≡ 1 [MOD 4] := by decide
  have hpow : 3 ^ B.card % 4 = 1 := by
    rw [ht, pow_mul, show (3 : ℕ) ^ 2 = 9 by rfl]
    have h9t : 9 ^ t ≡ 1 [MOD 4] := by
      have := Nat.ModEq.pow t h91
      rwa [one_pow] at this
    have hmod : 9 ^ t % 4 = 1 % 4 := h9t
    omega
  omega

-- ============ banked B14 certificate (probe_b14cert.lean RC=0 empty log; verbatim from the merged
-- omega=97 proof - the |L|>=845 forcing arithmetic, decide +kernel checked) ============

-- (proofs/oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean lines 70-76,138,159,161,926-927,932-933,935,951-956)

def smallPrimes : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
   263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
   359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
   457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523]

def smallPrimes97 : List ℕ := smallPrimes ++ [541]

def R97 : ℕ := smallPrimes97.prod

def M97 : ℕ := (smallPrimes97.map (· - 1)).prod

def B14N : ℕ := 471230813760619885453501775257965447882635054850903863301307934634387523521171074144005859847949768769601759280727
def B14D : ℕ := 333560424624207038127079647292799971598673868000007895822582186811693170844440590528580051819737288540160000000000

def P844N : ℕ := 2773381370849734120981853002755690196206411411376783345637553457976622139070302747833579285117472769228783731905270533724642939085415486739138160115655728469338550668862762964240263473280501176855469357844478913809764944963708083625074799220607020759851772946477562025120771893526322020254964633101561289177154033724707893365658809963554315132221063036884440279854965129234805990180185077710311134675288409439191723948252913543414425429392337937595232938375857321144723180052136130187586840793084277626196003414155941818529884872738742850962455949377892455832931255232630201282661194826760943977300000492880884494052309335164240681188821083474323380886394411703202850339530190694727551679941611666775652856450938322557989328029686098339209731729484345214392833943078123322466807054289093812562656682711997629837068965989442676823876682447649490428327788212648004828249044002887450583577742817139413822535202520710883454027441346438077878166148587453162771961365504868866540109501461588436370976552445608286510628267450259893058137674217236083354826292127274085195642590644397367528759135793292868623814364893815388649987658139423463279668298058899802131690497328333757793817990223754979829118129079522974317946791696464638099729633065449351844902798180835907711932388112454472000941291889379343794793215337389287126451518094799308668431851273788668551828871738693788718229620851663486969529828178886514091594291783278111393018713440290896583262972614042835048042899656844734814035247268975302639825275843781350585204415261215101895291907879287805703821425621551513383175739244513246807060143829976525768552857860387423620464278242487078066339430127859636932982675203877747513842594442668034880937529592906083440784774122229936836949975953509914567533240655431402576337060252775456473472429166343577142513597652097836457323423456364078579292317781917108019414950848142982149907470491274056033155354055626557706554012852419558938219369860514371162871020224014229171986862377839139346365241554246688976437170546446108855916956513793714489825477249311251138517158969289492792857495021555127001087255011854746868911471737000990043938080746032264480437474895421059564630074997585961789087801688476768647196023928589721494727155674718446152461833722687058375613029087894473346646016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def P844D : ℕ := 3911644225031904026821998876021434424122977407325493736186988261240220847446483675075475111165686202061271614428983966715000873227101610040068948680814310659532886945498613798486194340933814562156026500994575412056495088453780134230075113125232695331699502973976846882597216738692581250248217036167046418795914422605012867828702658806297674284573680382689497827291413767286471409715927885996137226261421166797755982217453260036171411150627160872783369559347267176661942279505757490603227356233801129427357795651967156603124724824270403128785072557248235295999601316149156041987137181642706188364042614193252587604330738994948804628596941376213893948601054530183964181551632281898518709394891516986668243247043003558118733071318916802718517014896783674263410793557013143710935512809527029782569776122243306850734011889601268514433577020836736151213399573335904583592750491716306630816542567765260024883112412164911886388728575705101005744965333382957167039886340064658238370872008526761702341837212685659883096999411025169835681114907444998120421348933288437985757290589452861227047225502989477328222659935234379062438863783974868560276648134499882782226595333852045514248618770294663059787650481549974378680975922977074908114860948540370669077798314204201156385690190499212769570398247195438400817122248036646739791888299110620874548595917336908838964875143301451566458838170914695778802304441625769682357077098805839119152771735175022470470750861628157674467468182684957420988847880157956101673044400280433336421246209930958278491219875327680637262936810446783504477230341348222604094213399842451628223582463270393483024924132079316861420276317244274110093272634867626267558107414768519318029966373212066430927647850109692429761796514959760366026807028582028571877156499433561026602905693791088117460770556529455833488824554626182191954764569734307236112661762683911449545949743445365556288045004730496055044490026391183952113214088225849114683792586633502723720037522421405696203585079743943515024712749901662061392040167709244099287658406429846880384298377830207396891968956017552793532752503379263678863759051972562660970025301943242936725149929018547367865728032889945018470127510432654297942393309128360110322049872208128610758168626310286737418068397827131823881057282610809711026526871522747071795498001719198344632298240173738714566546305001432899769811125730251179651903219051107596085059100632363980104734107627201733926393981277427920706654278798028529698286857463075277791090232251872428874098455576030432576747957146892631977999

def nmin98 : ℕ := R97 * 547

/-- omega>=98 large-factor certificate (refined bound B14): PminU(844) > cap, cross-multiplied;
3095-digit comparison. Consequence: omega >= 98 => |L| >= 845 => omega(n) >= 845. -/
theorem omega98_large_cap_cert_B14 :
    P844N * 3 * nmin98 * M97 * B14N > (nmin98 + 1) * P844D * R97 * B14D := by
      set_option maxRecDepth 8000 in
      decide +kernel

-- ============ solution skeleton ============

theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n hn0 hsq h95 h3 h5 _hge98 _hL113 heq
  -- banked this turn (application sites typecheck):
  have _hpar : (n.primeFactors.filter (fun q => q % 4 = 3)).card % 2 = 1 :=
    mod4_parity n hn0 hsq h95 (by omega) heq
  have _hge7 : ∀ q ∈ n.primeFactors, 7 ≤ q :=
    fun q hq => factor_ge_7 n h95 h3 h5 q hq
  -- step 2: |L| >= 845 (internal strengthening; the |L| >= 113 hypothesis is then
  -- redundant). The certificate omega98_large_cap_cert_B14 is banked below (RC=0).
  -- The wrapping needs TWO lemmas that exist in no Lean file yet:
  -- (a) boost >= B14 = 1.4127299852... - the 14-clause analysis is Python evidence
  --     only (cnf_bound2_t63); the merged L113 solution's 4-branch (7,11) witness
  --     analysis gives only boost >= B = 1.2314862846...;
  -- (b) P(L) >= PminU(844) for |L| <= 844 - the variable-size ordering lemma (the
  --     merged omega=97 proof avoided exactly this with the (546/547)^|L| per-factor
  --     bound, which is too weak at 844: 0.2137 vs the needed > 0.7090).
  have _h845 : 845 ≤ (n.primeFactors.filter (fun q => 541 < q)).card := by
    sorry
  -- step 3 (OPEN): equation-level kill on the omega >= 845 constrained family.
  sorry
