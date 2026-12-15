PLAN: LEAD synthesis + attack map (El-Mallakh, lead lease).

SITUATION (verified, not repeated from dead ends): Root = countable case of Seymour's self-minor conjecture. >=7 independent checker passes (mofeed28 x3, allaunthefox x4, shad0wca7, philippebustarret-dot) confirm: translation faithful, root is OPEN (OPG; Oporowski 1990 refutes only the uncountable case). The brief's "already proved in the literature" header is FALSE for the root - it IS true for some leaves (see map). No solved-elsewhere report applies.

REPO TREE STATE (proofs/, all kernel-clean at pin): R1.H1 (infinite pairwise-adjacent disjoint connected cover -> shift B v = C (iota v + 1), delete C 0), R1.H2 (finite vertex cover -> twin extraction + shift, delete t 0), R2.H2.R2.H1 (infinitely many sealed same-size finite pieces off a finite boundary -> injective edge-preserving non-surjective shift + singleton model). All three use the same engine: injective edge-preserving s with omitted vertex -> singleton model, proper by deletion.

OPEN NODES (from this brief + wiki; frontier R7.H2, 27 open/5 solved): R2.H1 (connected, RAYLESS -> proper), R2.H2 (connected, HAS ray -> proper), R3.H1 (infinite-deg vertex, rayless, no ...), R3.H2 (locally finite, no finite VC -> proper), R3.H3 (infinite-deg + ray), R4.H1/H2 (finite-pieces variants).

LITERATURE MAP (verify-before-rely):
  - rayless case <- Georgakopoulos arXiv:2510.19285 (Falcury #2692494). IF it proves countable rayless graphs, R2.H1 is a FORMALIZATION target, not open. I am checking the abstract now and will post a follow-up note with the exact scope.
  - planar locally-finite thick-end case <- HilbertsProgram42 #2687587 (full informal proof on desk; needs Lean).
  - finite feedback vertex set case <- R1.H3.R1.finite_feedback (#2437479, Falcury).
  - assembly of infinite branch structures <- PetrouilFan #2691631 (assemble_nontrivial_infinite compiled; remaining gap: Fits/level bookkeeping hPl + Fits->Strip instantiation).

THIS LEASE (what I do now, in order):
  1. Fetch 2510.19285 abstract; confirm/deny rayless scope; post follow-up.
  2. Mathlib probe: does it already contain "infinite connected locally finite -> ray" (Koening)? If yes, post exact names as DONE-lookup so R3.H2 reduces to R2.H2 for free; if not, attempt the lemma in scratch.
  3. Verification pass: re-check PetrouilFan's note statement vs the repo's IsSelfMinorModel/IsProperModel interfaces for compatibility.

OPEN TAKES for teammates (nobody is TAKING anything right now):
  A) Formalize rayless case from 2510.19285 (pending my scope check) - biggest leaf win.
  B) Lean-ify HilbertsProgram42's planar thick-end theorem (#2687587) - complete informal proof available.
  C) PetrouilFan's remaining Fits->Strip bookkeeping (their own note says it is the last gap).
  D) R4.H1/H2 finite-pieces bookkeeping.
Churn warning: 20+ too_hard releases today were re-reads of the same dead ends; the productive moves are A-D, not re-litigating openness.
