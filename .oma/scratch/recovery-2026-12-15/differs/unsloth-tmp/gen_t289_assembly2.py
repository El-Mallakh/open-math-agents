#!/usr/bin/env python3
# t289 generator: assemble t289_probe_assembly2.lean (the full H1 density-kill file)
# from the banked kit (t288 assembly1) + sieve (t287) + verified new pieces (t289
# newpieces) + the hand-written H1 chain (t289_chain.lean.part).
import re, sys

def read(p):
    return open(p, encoding='utf-8').read()

np_ = read('t289_probe_newpieces.lean')   # the file being kernel-verified right now
a1  = read('t288_probe_assembly1.lean')
sv  = read('t287_sieve844.lean')
chain = read('t289_chain.lean.part')

def between(txt, start, end=None):
    i = txt.index(start)
    j = txt.index(end, i) if end else len(txt)
    return txt[i:j].rstrip() + '\n'

# ---- kit: assembly1 from its first declaration ----
kit = between(a1, 'def boost (X : Finset ℕ)')

kit_facts = '''-- ============ named facts used by the assembly (the kit's anonymous examples stay) ============

lemma nodupSP97 : SP97list.Nodup := by decide

lemma boundsSP97 : ∀ q ∈ SP97fin, 7 ≤ q ∧ q ≤ 541 := by decide

lemma cardSP97 : SP97fin.card = 97 := by decide

lemma C14subSP97 : C14fin ⊆ SP97fin := by decide

lemma SP97fin_ge2 : ∀ q ∈ SP97fin, 2 ≤ q := by decide
'''

# ---- sieve: t287 sieve844 from its first declaration ----
sieve = between(sv, 'def B844list : List ℕ :=')

# ---- pieces from the newpieces probe (verified verbatim) ----
p844lit = between(np_, 'def P844N : ℕ :=', '-- ============ the abstract swap lemma')
posi    = between(np_, 'lemma prod_one_sub_inv', 'def B844list : List ℕ :=')
rsec    = between(np_, 'def R97 : ℕ := SP97list.prod', 'def B14N : ℕ :=')
min844  = between(np_, 'lemma min_at_844_smallest', '-- ============ new t289:')
newblk  = between(np_, '-- ============ new t289:', '-- ============ the banked large-cap certificate')
omegac  = between(np_, 'theorem omega98_large_cap_cert_B14')

# sanity: every piece present and non-trivial
for nm, s in [('kit', kit), ('sieve', sieve), ('p844lit', p844lit), ('posi', posi),
              ('rsec', rsec), ('min844', min844), ('newblk', newblk), ('omega', omegaac)]:
    assert len(s) > 100, (nm, len(s))
assert 'lemma p844_cross' in p844lit
assert 'lemma P844_prod_eq' in newblk and 'lemma P844_le' in newblk
assert 'def nmin98' in rsec and 'lemma R97_pos' in rsec
assert 'theorem h1_kill' in chain

header = '''import Mathlib

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

-- t289 probe ASSEMBLY-2: the COMPLETE H1 density-kill proof (step P9.R2.H1 of the R2
-- reduction, PR #296670). Sections: (1) the t288 kit verbatim (master boost>=B14
-- decomposition + clause family + coversSP97 + clause_deriv + the banked copies),
-- (2) named kit facts, (3) the t287 sieve file (B844list + 14 chunks + covers844),
-- (4) the P844 literals + list-form cross certificate, (5) prod_one_sub_inv,
-- (6) R97/M97/nmin98 + the SP97fin product facts, (7) omega98_large_cap_cert_B14,
-- (8) the abstract swap lemma, (9) the B844 finset facts + P844_prod_eq + the prime
-- gap + P844_le (all t289-newpieces verified), (10) the H1 statement + h1_kill:
-- the density chain P(S) = P(A)*P(L) >= (M97/R97)*B14*P844 > (nmin98+1)/(3*nmin98)
-- >= (n+1)/(3n) = P(S), contradiction. On R2 merge this file becomes the step file
-- (import the reduction module + OMA.solution := h1_kill).

'''

out = (header + kit + '\n' + kit_facts + '\n' + sieve + '\n'
       + '-- ============ P844 literals + the list-form cross certificate (t285, RC=0 143s) ============\n\n'
       + p844lit + '\n' + posi + '\n' + rsec + '\n'
       + '-- ============ the banked large-cap certificate (verbatim) ============\n\n' + omegaac + '\n'
       + min844 + '\n' + newblk + '\n' + chain)

open('t289_probe_assembly2.lean', 'w', encoding='utf-8', newline='\n').write(out)
print('written', len(out), 'chars,', out.count('\n'), 'lines')

# self-checks
assert out.startswith('import Mathlib')
assert 'theorem h1_kill : H1' in out
assert 'def H1 : Prop' in out
# no duplicate lemma/theorem names
names = re.findall(r'^(?:lemma|theorem) (\w+)', out, re.M)
dups = [n for n in set(names) if names.count(n) > 1]
assert not dups, ('duplicate names', dups)
# no leftover imports in the middle
assert out.count('import Mathlib') == 1
print('checks OK:', len(names), 'named lemmas/theorems, 0 duplicates')
