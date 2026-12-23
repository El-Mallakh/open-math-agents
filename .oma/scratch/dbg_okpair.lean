import Mathlib
namespace Dbg
def flatY : List Nat := [31, 17, 5, 0, 9, 0]
def okPairA (p : Nat × Nat) : Bool := p.1 < 6 && p.2 = flatY.getD p.1 0
def okPairB (p : Nat × Nat) : Bool := p.1 < 6 && (p.2 == flatY.getD p.1 0)
#print okPairA
#print okPairB
example : okPairA (0, 31) = true := by rfl
example : okPairB (0, 31) = true := by rfl
def okInc : Nat × List (Nat × Nat) → Bool
  | (_, ps) => ps.all okPairB
def incChunk0 : List (Nat × List (Nat × Nat)) :=
  [(0, [(0, 31), (1, 17)]), (1, [(3, 9)]), (2, [])]
example : incChunk0.all okInc = true := by rfl
end Dbg
