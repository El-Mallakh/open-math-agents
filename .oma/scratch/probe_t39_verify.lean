import bandCRecDivG_stage_norun

-- t39 VERIFY: real table wired into the norun chain + gap children TRUE.
-- (1) table size (expect 14243)
#eval BandCFacTable.length

-- (2) bad state prev=149: enumerate false leaf children (expect [])
#eval ((List.range' 4920 (14756 - 4920 + 1)).filter Nat.Prime).filter (fun x => (bandCRecDivG 7 3380195 1824768 1 5 x (12346289 * x) (11437440 * (x - 1))).1 = false)

-- (3) bad state prev=151: enumerate false leaf children (expect [])
#eval ((List.range' 3417 (10245 - 3417 + 1)).filter Nat.Prime).filter (fun x => (bandCRecDivG 7 3380195 1824768 1 5 x (12512011 * x) (11592000 * (x - 1))).1 = false)

-- (4) gap children (bnd > 1e6) of state prev=149: (x, isGap, gapCheckDivG) -- expect all true
#eval ((List.range' 4920 (14756 - 4920 + 1)).filter Nat.Prime).map (fun x =>
  let Px := 12346289 * x
  let Qx := 11437440 * (x - 1)
  let D2 := 2 * 1824768
  let k2 := D2 * Qx - 3380195 * Px
  let lo2 := max 41 (max (x + 2) (D2 * Qx / k2 + 1))
  let X02 := 0 + 1 + 3 + (0 + 2) * 3380195 * Px / k2
  let okp := bandC_ok 3380195 1824768 (bandC_nG 3380195 1824768) (bandC_dG 3380195 1824768) 1 Px Qx
  let bnd2 := bandBsearch okp lo2 X02 (X02 - lo2)
  (x, decide (1000000 < bnd2), gapCheckDivG 3380195 1824768 Px Qx lo2 bnd2)) |>.filter (fun t => t.2.1)

-- (5) gap children of state prev=151: (x, isGap, gapCheckDivG) -- expect all true
#eval ((List.range' 3417 (10245 - 3417 + 1)).filter Nat.Prime).map (fun x =>
  let Px := 12512011 * x
  let Qx := 11592000 * (x - 1)
  let D2 := 2 * 1824768
  let k2 := D2 * Qx - 3380195 * Px
  let lo2 := max 41 (max (x + 2) (D2 * Qx / k2 + 1))
  let X02 := 0 + 1 + 3 + (0 + 2) * 3380195 * Px / k2
  let okp := bandC_ok 3380195 1824768 (bandC_nG 3380195 1824768) (bandC_dG 3380195 1824768) 1 Px Qx
  let bnd2 := bandBsearch okp lo2 X02 (X02 - lo2)
  (x, decide (1000000 < bnd2), gapCheckDivG 3380195 1824768 Px Qx lo2 bnd2)) |>.filter (fun t => t.2.1)
