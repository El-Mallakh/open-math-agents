#!/usr/bin/env python3
"""t216: bank the probe_t216.lean declarations into mo285146_h2_t196_te.lean
before `end T196te`, wrapped in `section T216Idealization`.

Extraction: everything from the `-- (1) the idealization` marker to EOF.
Dropped: the probe header (imports/docstring/open/universe), the probe's
`t216_isCancelAdd_of_addCommGroup` copy (t214's global instance covers it).
Added: `universe v` (the bank only declares `universe u`; the idealization
takes S : Type u and M : Type v)."""
import pathlib

BASE = pathlib.Path(__file__).resolve().parent
probe = (BASE / "probe_t216.lean").read_text(encoding="utf-8").splitlines()
bank_path = BASE / "mo285146_h2_t196_te.lean"
bank = bank_path.read_text(encoding="utf-8").splitlines()

start = next(i for i, l in enumerate(probe) if l.startswith("-- (1) the idealization"))
assert any(l.startswith("namespace t216Idealization") for l in probe[start:]), "namespace marker missing"
assert any(l.strip() == "end t216Idealization" for l in probe[start:]), "namespace end missing"
assert not any(l.startswith("instance (priority := 100) t216_isCancelAdd") for l in probe[start:]), \
    "IsCancelAdd copy leaked into the extracted body"
content = "\n".join(probe[start:]).strip("\n")

end_idx = next(i for i, l in enumerate(bank) if l.strip() == "end T196te")
header = [
    "",
    "section T216Idealization",
    "",
    "-- t216 (turn 216): IDEALIZATION quotient theorem (the landscape t214 4(a)",
    "-- nil-lift core) + the two Jacobson-radical connectedness lemmas.",
    "-- Source: probe_t216.lean (r14: RC=0, 0 errors, 0 sorries). The probe's",
    "-- t216_isCancelAdd_of_addCommGroup copy is NOT re-declared: t214's global",
    "-- instance (t214_isCancelAdd_of_addCommGroup) covers IsCancelAdd for the",
    "-- MvPolynomial IsDomain synthesis in t216_idealization_quotient.",
    "universe v",
    "",
]
footer = ["", "end T216Idealization", ""]
new_bank = bank[:end_idx] + header + content.splitlines() + footer + bank[end_idx:]
bank_path.write_text("\n".join(new_bank) + "\n", encoding="utf-8")
print("bank lines:", len(new_bank))
print("T216 section at:", end_idx + 1, "| t216_f_surjective present:",
      any("t216_f_surjective" in l for l in new_bank))
print("jac lemma present:", any("t216_connected_of_quotient_jac" in l for l in new_bank))
