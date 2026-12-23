import bandCRecDivG_stage_norun

-- leaf child x=4931 internals
#eval
  let x := 4931
  let Px := 12346289 * x
  let Qx := 11437440 * (x - 1)
  let D2 := 2 * 1824768
  let k2 := D2 * Qx - 3380195 * Px
  let lo2 := max 41 (max (x + 2) (D2 * Qx / k2 + 1))
  let X02 := 0 + 1 + 3 + (0 + 2) * 3380195 * Px / k2
  let okp := bandC_ok 3380195 1824768 (bandC_nG 3380195 1824768) (bandC_dG 3380195 1824768) 1 Px Qx
  let bnd2 := bandBsearch okp lo2 X02 (X02 - lo2)
  let cap5 := bandCapAt 7 3380195 1824768 5
  let hi2 := min bnd2 (min (cap5.getD 0) 1000000)
  (k2, lo2, X02, okp lo2, bnd2, cap5, hi2,
   gapCheckDivG 3380195 1824768 Px Qx lo2 bnd2)

-- leaf child x=4967 internals
#eval
  let x := 4967
  let Px := 12346289 * x
  let Qx := 11437440 * (x - 1)
  let D2 := 2 * 1824768
  let k2 := D2 * Qx - 3380195 * Px
  let lo2 := max 41 (max (x + 2) (D2 * Qx / k2 + 1))
  let X02 := 0 + 1 + 3 + (0 + 2) * 3380195 * Px / k2
  let okp := bandC_ok 3380195 1824768 (bandC_nG 3380195 1824768) (bandC_dG 3380195 1824768) 1 Px Qx
  let bnd2 := bandBsearch okp lo2 X02 (X02 - lo2)
  let cap5 := bandCapAt 7 3380195 1824768 5
  let hi2 := min bnd2 (min (cap5.getD 0) 1000000)
  (k2, lo2, X02, okp lo2, bnd2, cap5, hi2,
   gapCheckDivG 3380195 1824768 Px Qx lo2 bnd2)

