/- t76 GENERATED AUDIT BASE: shared defs for the sieve-audit bundles.
   plistAt/infoAt/rankOf (from the t76 table shards) + compB/corrB Bool
   predicates + probe-validated bridges (probe_bridge_t76 r3 RC=0) + the
   range bridge for .all lemmas. The gate and all 32 bundle modules import
   THIS - single source of truth. -/

import Mathlib
import table_info_t75_c0
import table_info_t75_c1
import table_info_t75_c2
import table_info_t75_c3
import table_info_t75_c4
import table_info_t75_c5
import table_info_t75_c6
import table_info_t75_c7
import table_primes_t75
import mtable_t76_a
import mtable_t76_b

namespace OMA.AuditBaseT76

/-- chunked admissible-prime list: imported shard module (198 blocks of <= 512). -/
def plistAt (r : ℕ) : ℕ :=
  ((OMA.TablePrimesT75.blocks.getD (r / 512) []).getD (r % 512) 0)

-- info table chunks (offset 2000000): e < 2000000 = node index; e = 2000000 is q % 5 = 1;
-- e = 2000000+k, k >= 2, is composite spf k. Assembled from the 8 imported shards (t76).
def infoChunks : List (List ℕ) :=
  OMA.TableInfoT75C0.blocks ++ OMA.TableInfoT75C1.blocks ++ OMA.TableInfoT75C2.blocks ++
  OMA.TableInfoT75C3.blocks ++ OMA.TableInfoT75C4.blocks ++ OMA.TableInfoT75C5.blocks ++
  OMA.TableInfoT75C6.blocks ++ OMA.TableInfoT75C7.blocks

def infoAt (q : ℕ) : ℕ :=
  ((infoChunks.getD ((q - 7) / 512) []).getD ((q - 7) % 512) 7)

def rankOf (q : ℕ) : ℕ := 2000000 - infoAt q - 1

/-- completeness on [7,112507): in-list OR 1 mod 5 OR composite w/ spf. -/

-- Bool predicates (pure Nat cmp+mod; the ~24ms/case floor is per-case kernel
-- machinery, NOT the decide instance - bool form measured identical, kept for
-- the cleaner Prop bridge).
def compB (q : ℕ) : Bool :=
  let e := infoAt q
  if e < 2000000 then true
  else if q % 5 == 1 then true
  else
    let k := e - 2000000
    2 <= k && k < q && q % k == 0

def corrB (q : ℕ) : Bool :=
  let e := infoAt q
  if e < 2000000 then
    let r := 2000000 - e - 1
    r < 101325 && plistAt r == q
  else
    true

-- bridge: Bool -> Prop (probe-validated shapes; && left-assoc).
theorem compB_true (q : ℕ) (h : compB q = true) :
    infoAt q < 2000000 ∨ q % 5 = 1
      ∨ (2000002 ≤ infoAt q ∧ infoAt q - 2000000 < q ∧ infoAt q - 2000000 ∣ q) := by
  by_cases hlt : infoAt q < 2000000
  · exact Or.inl hlt
  · by_cases hmod : q % 5 = 1
    · exact Or.inr (Or.inl hmod)
    · have h3 : (2 ≤ infoAt q - 2000000 ∧ infoAt q - 2000000 < q) ∧ q % (infoAt q - 2000000) == 0 := by
        simpa [compB, hlt, hmod] using h
      obtain ⟨⟨h2, hkq⟩, hmod0⟩ := h3
      refine Or.inr (Or.inr ⟨by omega, hkq, ?_⟩)
      exact Nat.dvd_of_mod_eq_zero (by simpa using hmod0)

theorem corrB_true (q : ℕ) (h : corrB q = true) (hlt : infoAt q < 2000000) :
    2000000 - infoAt q - 1 < 101325 ∧ plistAt (2000000 - infoAt q - 1) = q := by
  have h3 : (2000000 - infoAt q - 1) < 101325 ∧ plistAt (2000000 - infoAt q - 1) == q := by
    simpa [corrB, hlt] using h
  exact ⟨h3.1, by simpa using h3.2⟩

-- range bridge for the .all audit lemmas.
theorem all_range_eq_true {n : ℕ} {f : ℕ → Bool} (h : (List.range n).all f = true)
    (j : ℕ) (hj : j < n) : f j = true := by
  have : (List.range n).all f = true ↔ ∀ x ∈ List.range n, f x = true := List.all_eq_true
  exact (this.mp h) j (List.mem_range.mpr hj)

-- t76 M-table side (kill_all_small hdisj audits; tail-free - captureB lives in
-- mcap_base_t76 which imports the tail for nodeIdx).
def SENT : ℕ := 4294967295

def mtableChunks : List (List (ℕ × ℕ)) := [
  OMA.MTableT76A.mb0000, OMA.MTableT76A.mb0001, OMA.MTableT76A.mb0002, OMA.MTableT76A.mb0003,
  OMA.MTableT76A.mb0004, OMA.MTableT76A.mb0005, OMA.MTableT76A.mb0006, OMA.MTableT76A.mb0007,
  OMA.MTableT76A.mb0008, OMA.MTableT76A.mb0009, OMA.MTableT76A.mb0010, OMA.MTableT76A.mb0011,
  OMA.MTableT76A.mb0012, OMA.MTableT76A.mb0013, OMA.MTableT76A.mb0014, OMA.MTableT76A.mb0015,
  OMA.MTableT76A.mb0016, OMA.MTableT76A.mb0017, OMA.MTableT76A.mb0018, OMA.MTableT76A.mb0019,
  OMA.MTableT76A.mb0020, OMA.MTableT76A.mb0021, OMA.MTableT76A.mb0022, OMA.MTableT76A.mb0023,
  OMA.MTableT76A.mb0024, OMA.MTableT76A.mb0025, OMA.MTableT76A.mb0026, OMA.MTableT76A.mb0027,
  OMA.MTableT76A.mb0028, OMA.MTableT76A.mb0029, OMA.MTableT76A.mb0030, OMA.MTableT76A.mb0031,
  OMA.MTableT76A.mb0032, OMA.MTableT76A.mb0033, OMA.MTableT76A.mb0034, OMA.MTableT76A.mb0035,
  OMA.MTableT76A.mb0036, OMA.MTableT76A.mb0037, OMA.MTableT76A.mb0038, OMA.MTableT76A.mb0039,
  OMA.MTableT76A.mb0040, OMA.MTableT76A.mb0041, OMA.MTableT76A.mb0042, OMA.MTableT76A.mb0043,
  OMA.MTableT76A.mb0044, OMA.MTableT76A.mb0045, OMA.MTableT76A.mb0046, OMA.MTableT76A.mb0047,
  OMA.MTableT76A.mb0048, OMA.MTableT76A.mb0049, OMA.MTableT76A.mb0050, OMA.MTableT76A.mb0051,
  OMA.MTableT76A.mb0052, OMA.MTableT76A.mb0053, OMA.MTableT76A.mb0054, OMA.MTableT76A.mb0055,
  OMA.MTableT76A.mb0056, OMA.MTableT76A.mb0057, OMA.MTableT76A.mb0058, OMA.MTableT76A.mb0059,
  OMA.MTableT76A.mb0060, OMA.MTableT76A.mb0061, OMA.MTableT76A.mb0062, OMA.MTableT76A.mb0063,
  OMA.MTableT76A.mb0064, OMA.MTableT76A.mb0065, OMA.MTableT76A.mb0066, OMA.MTableT76A.mb0067,
  OMA.MTableT76A.mb0068, OMA.MTableT76A.mb0069, OMA.MTableT76A.mb0070, OMA.MTableT76A.mb0071,
  OMA.MTableT76A.mb0072, OMA.MTableT76A.mb0073, OMA.MTableT76A.mb0074, OMA.MTableT76A.mb0075,
  OMA.MTableT76A.mb0076, OMA.MTableT76A.mb0077, OMA.MTableT76A.mb0078, OMA.MTableT76A.mb0079,
  OMA.MTableT76A.mb0080, OMA.MTableT76A.mb0081, OMA.MTableT76A.mb0082, OMA.MTableT76A.mb0083,
  OMA.MTableT76A.mb0084, OMA.MTableT76A.mb0085, OMA.MTableT76A.mb0086, OMA.MTableT76A.mb0087,
  OMA.MTableT76A.mb0088, OMA.MTableT76A.mb0089, OMA.MTableT76A.mb0090, OMA.MTableT76A.mb0091,
  OMA.MTableT76A.mb0092, OMA.MTableT76A.mb0093, OMA.MTableT76A.mb0094, OMA.MTableT76A.mb0095,
  OMA.MTableT76A.mb0096, OMA.MTableT76A.mb0097, OMA.MTableT76A.mb0098, OMA.MTableT76A.mb0099,
  OMA.MTableT76A.mb0100, OMA.MTableT76A.mb0101, OMA.MTableT76A.mb0102, OMA.MTableT76A.mb0103,
  OMA.MTableT76A.mb0104, OMA.MTableT76A.mb0105, OMA.MTableT76A.mb0106, OMA.MTableT76A.mb0107,
  OMA.MTableT76A.mb0108, OMA.MTableT76A.mb0109, OMA.MTableT76A.mb0110, OMA.MTableT76A.mb0111,
  OMA.MTableT76A.mb0112, OMA.MTableT76A.mb0113, OMA.MTableT76A.mb0114, OMA.MTableT76A.mb0115,
  OMA.MTableT76A.mb0116, OMA.MTableT76A.mb0117, OMA.MTableT76A.mb0118, OMA.MTableT76A.mb0119,
  OMA.MTableT76A.mb0120, OMA.MTableT76A.mb0121, OMA.MTableT76A.mb0122, OMA.MTableT76A.mb0123,
  OMA.MTableT76A.mb0124, OMA.MTableT76A.mb0125, OMA.MTableT76A.mb0126, OMA.MTableT76A.mb0127,
  OMA.MTableT76A.mb0128, OMA.MTableT76A.mb0129, OMA.MTableT76A.mb0130, OMA.MTableT76A.mb0131,
  OMA.MTableT76A.mb0132, OMA.MTableT76A.mb0133, OMA.MTableT76A.mb0134, OMA.MTableT76A.mb0135,
  OMA.MTableT76A.mb0136, OMA.MTableT76A.mb0137, OMA.MTableT76A.mb0138, OMA.MTableT76A.mb0139,
  OMA.MTableT76B.mb0140, OMA.MTableT76B.mb0141, OMA.MTableT76B.mb0142, OMA.MTableT76B.mb0143,
  OMA.MTableT76B.mb0144, OMA.MTableT76B.mb0145, OMA.MTableT76B.mb0146, OMA.MTableT76B.mb0147,
  OMA.MTableT76B.mb0148, OMA.MTableT76B.mb0149, OMA.MTableT76B.mb0150, OMA.MTableT76B.mb0151,
  OMA.MTableT76B.mb0152, OMA.MTableT76B.mb0153, OMA.MTableT76B.mb0154, OMA.MTableT76B.mb0155,
  OMA.MTableT76B.mb0156, OMA.MTableT76B.mb0157, OMA.MTableT76B.mb0158, OMA.MTableT76B.mb0159,
  OMA.MTableT76B.mb0160, OMA.MTableT76B.mb0161, OMA.MTableT76B.mb0162, OMA.MTableT76B.mb0163,
  OMA.MTableT76B.mb0164, OMA.MTableT76B.mb0165, OMA.MTableT76B.mb0166, OMA.MTableT76B.mb0167,
  OMA.MTableT76B.mb0168, OMA.MTableT76B.mb0169, OMA.MTableT76B.mb0170, OMA.MTableT76B.mb0171,
  OMA.MTableT76B.mb0172, OMA.MTableT76B.mb0173, OMA.MTableT76B.mb0174, OMA.MTableT76B.mb0175,
  OMA.MTableT76B.mb0176, OMA.MTableT76B.mb0177, OMA.MTableT76B.mb0178, OMA.MTableT76B.mb0179,
  OMA.MTableT76B.mb0180, OMA.MTableT76B.mb0181, OMA.MTableT76B.mb0182, OMA.MTableT76B.mb0183,
  OMA.MTableT76B.mb0184, OMA.MTableT76B.mb0185, OMA.MTableT76B.mb0186, OMA.MTableT76B.mb0187,
  OMA.MTableT76B.mb0188, OMA.MTableT76B.mb0189, OMA.MTableT76B.mb0190, OMA.MTableT76B.mb0191,
  OMA.MTableT76B.mb0192, OMA.MTableT76B.mb0193, OMA.MTableT76B.mb0194, OMA.MTableT76B.mb0195,
  OMA.MTableT76B.mb0196, OMA.MTableT76B.mb0197, OMA.MTableT76B.mb0198, OMA.MTableT76B.mb0199,
  OMA.MTableT76B.mb0200, OMA.MTableT76B.mb0201, OMA.MTableT76B.mb0202, OMA.MTableT76B.mb0203,
  OMA.MTableT76B.mb0204, OMA.MTableT76B.mb0205, OMA.MTableT76B.mb0206, OMA.MTableT76B.mb0207,
  OMA.MTableT76B.mb0208, OMA.MTableT76B.mb0209, OMA.MTableT76B.mb0210, OMA.MTableT76B.mb0211,
  OMA.MTableT76B.mb0212, OMA.MTableT76B.mb0213, OMA.MTableT76B.mb0214, OMA.MTableT76B.mb0215,
  OMA.MTableT76B.mb0216, OMA.MTableT76B.mb0217, OMA.MTableT76B.mb0218, OMA.MTableT76B.mb0219,
  OMA.MTableT76B.mb0220, OMA.MTableT76B.mb0221, OMA.MTableT76B.mb0222, OMA.MTableT76B.mb0223,
  OMA.MTableT76B.mb0224, OMA.MTableT76B.mb0225, OMA.MTableT76B.mb0226, OMA.MTableT76B.mb0227,
  OMA.MTableT76B.mb0228, OMA.MTableT76B.mb0229, OMA.MTableT76B.mb0230, OMA.MTableT76B.mb0231,
  OMA.MTableT76B.mb0232, OMA.MTableT76B.mb0233, OMA.MTableT76B.mb0234, OMA.MTableT76B.mb0235,
  OMA.MTableT76B.mb0236, OMA.MTableT76B.mb0237, OMA.MTableT76B.mb0238, OMA.MTableT76B.mb0239,
  OMA.MTableT76B.mb0240, OMA.MTableT76B.mb0241, OMA.MTableT76B.mb0242, OMA.MTableT76B.mb0243,
  OMA.MTableT76B.mb0244, OMA.MTableT76B.mb0245, OMA.MTableT76B.mb0246, OMA.MTableT76B.mb0247,
  OMA.MTableT76B.mb0248, OMA.MTableT76B.mb0249, OMA.MTableT76B.mb0250, OMA.MTableT76B.mb0251,
  OMA.MTableT76B.mb0252, OMA.MTableT76B.mb0253, OMA.MTableT76B.mb0254, OMA.MTableT76B.mb0255,
  OMA.MTableT76B.mb0256, OMA.MTableT76B.mb0257, OMA.MTableT76B.mb0258, OMA.MTableT76B.mb0259,
  OMA.MTableT76B.mb0260, OMA.MTableT76B.mb0261, OMA.MTableT76B.mb0262, OMA.MTableT76B.mb0263,
  OMA.MTableT76B.mb0264, OMA.MTableT76B.mb0265, OMA.MTableT76B.mb0266, OMA.MTableT76B.mb0267,
  OMA.MTableT76B.mb0268, OMA.MTableT76B.mb0269, OMA.MTableT76B.mb0270, OMA.MTableT76B.mb0271,
  OMA.MTableT76B.mb0272, OMA.MTableT76B.mb0273, OMA.MTableT76B.mb0274, OMA.MTableT76B.mb0275,
  OMA.MTableT76B.mb0276, OMA.MTableT76B.mb0277, OMA.MTableT76B.mb0278, OMA.MTableT76B.mb0279
]

def mAt (k : ℕ) : ℕ × ℕ :=
  ((mtableChunks.getD (k / 512) []).getD (k % 512) (SENT, SENT))

def divisible (a b : ℕ) : Bool :=
  let pa := plistAt a
  let pb := plistAt b
  (pb - 1) % pa == 0 || (pa - 1) % pb == 0

def divB (k : ℕ) : Bool :=
  let e := mAt k
  if e == (SENT, SENT) then true else divisible e.1 e.2
end OMA.AuditBaseT76
