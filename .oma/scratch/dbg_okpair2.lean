namespace Dbg
def flatY : List Nat := [31, 17, 5, 0, 9, 0]
def okPairB (p : Nat × Nat) : Bool := p.1 < 6 && (p.2 == flatY.getD p.1 0)
def okInc : Nat × List (Nat × Nat) → Bool
  | (_, ps) => ps.all okPairB
-- bisect: tiny lists
example : ([((0 : Nat), [(0, 31)])] : List (Nat × List (Nat × Nat))).all okInc = true := by rfl
example : ([((0 : Nat), [(0, 31), (1, 17)])] : List (Nat × List (Nat × Nat))).all okInc = true := by rfl
example : ([((1 : Nat), [(3, 9)])] : List (Nat × List (Nat × Nat))).all okInc = true := by rfl
example : ([((2 : Nat), [])] : List (Nat × List (Nat × Nat))).all okInc = true := by rfl
-- two entries
example : ([((0 : Nat), [(0, 31)]), ((1 : Nat), [(3, 9)])] : List (Nat × List (Nat × Nat))).all okInc = true := by rfl
-- all three
example : ([((0 : Nat), [(0, 31), (1, 17)]), ((1 : Nat), [(3, 9)]), ((2 : Nat), [])] : List (Nat × List (Nat × Nat))).all okInc = true := by rfl
end Dbg
