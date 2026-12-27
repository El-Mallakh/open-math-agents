-- signature probes (t86), core-only.
example (a b c : Nat) (h : a != 0) (h2 : a * b = a * c) : b = c := Nat.mul_left_cancel h h2
example (a b c : Nat) (h : 0 < a) (h2 : a * b = a * c) : b = c := Nat.mul_left_cancel h h2
