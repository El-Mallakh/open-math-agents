import bandCRecDivG_stage_norun

set_option maxRecDepth 400000
set_option maxHeartbeats 1600000

def tab_chunk_t37_s2_0257 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
(2, 3, 1277, 2251351, 2143680),
(2, 3, 1279, 2254877, 2147040),
(2, 3, 1283, 2261929, 2153760),
(2, 3, 1289, 2272507, 2163840),
(2, 3, 1291, 2276033, 2167200),
(2, 3, 1297, 2286611, 2177280),
(2, 3, 1301, 2293663, 2184000),
(2, 3, 1303, 2297189, 2187360),
(2, 3, 1307, 2304241, 2194080),
(2, 3, 1319, 2325397, 2214240),
(2, 3, 1321, 2328923, 2217600),
(2, 3, 1327, 2339501, 2227680),
(2, 3, 1361, 2399443, 2284800),
(2, 3, 1367, 2410021, 2294880),
(2, 3, 1373, 2420599, 2304960),
(2, 3, 1381, 2434703, 2318400),
(2, 3, 1399, 2466437, 2348640),
(2, 3, 1409, 2484067, 2365440),
(2, 3, 1423, 2508749, 2388960),
(2, 3, 1427, 2515801, 2395680)
]

theorem cert_chunk_t37_s2_0257_000 : (bandCRecDivG 6 125067215 65691648 2 3 1277 2251351 2143680).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_001 : (bandCRecDivG 6 125067215 65691648 2 3 1279 2254877 2147040).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_002 : (bandCRecDivG 6 125067215 65691648 2 3 1283 2261929 2153760).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_003 : (bandCRecDivG 6 125067215 65691648 2 3 1289 2272507 2163840).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_004 : (bandCRecDivG 6 125067215 65691648 2 3 1291 2276033 2167200).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_005 : (bandCRecDivG 6 125067215 65691648 2 3 1297 2286611 2177280).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_006 : (bandCRecDivG 6 125067215 65691648 2 3 1301 2293663 2184000).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_007 : (bandCRecDivG 6 125067215 65691648 2 3 1303 2297189 2187360).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_008 : (bandCRecDivG 6 125067215 65691648 2 3 1307 2304241 2194080).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_009 : (bandCRecDivG 6 125067215 65691648 2 3 1319 2325397 2214240).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_010 : (bandCRecDivG 6 125067215 65691648 2 3 1321 2328923 2217600).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_011 : (bandCRecDivG 6 125067215 65691648 2 3 1327 2339501 2227680).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_012 : (bandCRecDivG 6 125067215 65691648 2 3 1361 2399443 2284800).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_013 : (bandCRecDivG 6 125067215 65691648 2 3 1367 2410021 2294880).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_014 : (bandCRecDivG 6 125067215 65691648 2 3 1373 2420599 2304960).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_015 : (bandCRecDivG 6 125067215 65691648 2 3 1381 2434703 2318400).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_016 : (bandCRecDivG 6 125067215 65691648 2 3 1399 2466437 2348640).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_017 : (bandCRecDivG 6 125067215 65691648 2 3 1409 2484067 2365440).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_018 : (bandCRecDivG 6 125067215 65691648 2 3 1423 2508749 2388960).1 = true := by
  native_decide

theorem cert_chunk_t37_s2_0257_019 : (bandCRecDivG 6 125067215 65691648 2 3 1427 2515801 2395680).1 = true := by
  native_decide

theorem chunk_t37_s2_0257_ok (s : ℕ × ℕ × ℕ × ℕ × ℕ) (h : s ∈ tab_chunk_t37_s2_0257) :
    (bandCRecDivG 6 125067215 65691648 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2).1 = true := by
  unfold tab_chunk_t37_s2_0257 at h
  rcases (List.mem_cons.mp h) with h0 | h
  · subst h0; exact cert_chunk_t37_s2_0257_000
  rcases (List.mem_cons.mp h) with h1 | h
  · subst h1; exact cert_chunk_t37_s2_0257_001
  rcases (List.mem_cons.mp h) with h2 | h
  · subst h2; exact cert_chunk_t37_s2_0257_002
  rcases (List.mem_cons.mp h) with h3 | h
  · subst h3; exact cert_chunk_t37_s2_0257_003
  rcases (List.mem_cons.mp h) with h4 | h
  · subst h4; exact cert_chunk_t37_s2_0257_004
  rcases (List.mem_cons.mp h) with h5 | h
  · subst h5; exact cert_chunk_t37_s2_0257_005
  rcases (List.mem_cons.mp h) with h6 | h
  · subst h6; exact cert_chunk_t37_s2_0257_006
  rcases (List.mem_cons.mp h) with h7 | h
  · subst h7; exact cert_chunk_t37_s2_0257_007
  rcases (List.mem_cons.mp h) with h8 | h
  · subst h8; exact cert_chunk_t37_s2_0257_008
  rcases (List.mem_cons.mp h) with h9 | h
  · subst h9; exact cert_chunk_t37_s2_0257_009
  rcases (List.mem_cons.mp h) with h10 | h
  · subst h10; exact cert_chunk_t37_s2_0257_010
  rcases (List.mem_cons.mp h) with h11 | h
  · subst h11; exact cert_chunk_t37_s2_0257_011
  rcases (List.mem_cons.mp h) with h12 | h
  · subst h12; exact cert_chunk_t37_s2_0257_012
  rcases (List.mem_cons.mp h) with h13 | h
  · subst h13; exact cert_chunk_t37_s2_0257_013
  rcases (List.mem_cons.mp h) with h14 | h
  · subst h14; exact cert_chunk_t37_s2_0257_014
  rcases (List.mem_cons.mp h) with h15 | h
  · subst h15; exact cert_chunk_t37_s2_0257_015
  rcases (List.mem_cons.mp h) with h16 | h
  · subst h16; exact cert_chunk_t37_s2_0257_016
  rcases (List.mem_cons.mp h) with h17 | h
  · subst h17; exact cert_chunk_t37_s2_0257_017
  rcases (List.mem_cons.mp h) with h18 | h
  · subst h18; exact cert_chunk_t37_s2_0257_018
  rcases (List.mem_cons.mp h) with h19 | h
  · subst h19; exact cert_chunk_t37_s2_0257_019
  · cases h
