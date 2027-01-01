t391 (El-Mallakh lane): lease taken on oeis-a002106-c2 (desk had been frozen;
next endpoint offered it fresh - first freed node).

GitHub-side this turn (owner-requested continuation of the t390 delta check):
- lefttosolve2#419974 HEAD FIXED: fast-forward e85cfee -> 3dce5de. The broken
  t386 leaf (7^2<->43 swap; fails since 1806^2|x forces 43^2|x, phi ratio 43/42)
  is gone; the provisional 2-sorry rewrite was dropped from the branch (it did
  not exist before e85cfee). The PR now delivers only the sound artifact:
  reductions/oeis-a014197.R1.H2.R1.H2.R2.lean - phi-exact 910224 swap
  (2^2*3^2*7^2*43^a <-> 127*173*43^(a-1), a>=2), RC=0, zero warnings, no sorry,
  subsumes the t385 504-club (#402828). Title and body rewritten with an
  explicit correction section. Awaiting checker verdict.
- #402828 unchanged (OPEN, 1 commit). #377000 confirmed MERGED Dec 26.
- Finding: PR #419974 head repo is the El-Mallakh fork (= our origin); push
  landed correctly.

Next queue for THIS lease (a002106-c2): STEP 0 literature check per brief -
OEIS A002106 entry + history, GitHub code search, the standard solved-elsewhere
sources - before any proof work. Statement (from desk data): conjecture that
A002106 counts Galois groups of irreducible polynomials of degree n over K;
c2 corrects the parent page. Known-result status: "formalize the existing
proof", difficulty 55.
