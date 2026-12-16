-- t320 test: literal-form control certs (Q4 pattern).

import Mathlib

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_lit_0 : ∀ m ∈ Finset.Ico 1032 1033, ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_lit_44 : ∀ m ∈ Finset.Ico 1328 1361, ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_lit_300 : ∀ m ∈ Finset.Ico 3360 3361, ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_lit_690 : ∀ m ∈ Finset.Ico 6692 6701, ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_prime_1327 : Nat.Prime 1327 := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_prime_6701 : Nat.Prime 6701 := by decide
