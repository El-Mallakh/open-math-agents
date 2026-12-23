import bandCRecDivG_stage_norun

-- bad state prev=149: enumerate false leaf children
#eval ((List.range' 4920 (14756 - 4920 + 1)).filter Nat.Prime).filter (fun x => (bandCRecDivG 7 3380195 1824768 1 5 x (12346289 * x) (11437440 * (x - 1))).1 = false)

-- bad state prev=151: enumerate false leaf children
#eval ((List.range' 3417 (10245 - 3417 + 1)).filter Nat.Prime).filter (fun x => (bandCRecDivG 7 3380195 1824768 1 5 x (12512011 * x) (11592000 * (x - 1))).1 = false)

