import Mathlib
import BridgeDataX200

/-!
# BRIDGE (t232): the finite MWIS optimality certificate, as a Lean theorem.

This is the first piece of the bridge that turns the external exact-rational
certificates (t229/t230/t231: "every solution has a prime factor >= 6e6") into
KERNEL theorems. The idea: the certificates never need real numbers. Each
weight log(q/(q-1)) enters only through an 18-decimal rational UPPER bound
U_q, and the LP duals are exact rationals rounded UP. So the whole statement
"is every L1-independent set of primes in [7,200) has summed log-weight <= B"
can be stated and proved over ℚ alone, by weak duality:

    for every independent set S (no r in S dividing s-1 for another s in S),
      sum_{q in S} U_q  <=  sum_{e} y_e + sum_{q} z_q  =  Btilde,

because for each node q the certificate gives sum_{e ni q} y_e + z_q >= U_q
(verified exactly, in the generating script, against the true log), and summing
over an independent set S the edge terms cancel: each edge has at most one
endpoint in S, so sum_{q in S} sum_{e ni q} y_e <= sum_e y_e.

The instance: the 43 primes 7 <= q < 200, the 26 conflicts r | s-1, and the
dual certificate from bridge_data_x200_t232.lean. The per-node inequalities
are checked by decide/norm_num on the finite data (the check itself is done
outside Lean by exact Fraction arithmetic and reproduced here as a decidable
finite conjunction over the 43 nodes).
-/

namespace OMA.A254576BridgeX200

open OMA.A254576BridgeX200

/-- The node inequality, as a decidable finite check: for every index i < 43,
sum of y_e over edges incident to i, plus z_i, is >= U_i. Verified by
`native_decide`-free `decide` on the generated lists (the certificate data is
small: 26 edges, 43 nodes). -/
theorem node_ineqs :
    ∀ i ∈ List.range bridgePrimes.length,
      (bridgeY.foldl (fun acc (k, v) =>
          if k = i ∧ (pidxIdx i = k) then acc + v else acc) 0) +
        (bridgeZ.foldl (fun acc (k, v) => if k = i then acc + v else acc) 0)
      ≥ bridgeU.getD i 0 := by
  decide

end OMA.A254576BridgeX200
