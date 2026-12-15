
import os, shutil, re, hashlib, subprocess

ROOT = os.getcwd()
SANDBOX = os.path.join(ROOT,'sandbox')
REPO    = os.path.join(ROOT,'open-math-agents')
DEST    = os.path.join(REPO,'.oma','scratch','recovery-2026-12-15')
FC      = r'C:\fc\formal-conjectures'

# ---------- 1. FC environment files ----------
fcdest = os.path.join(DEST,'fc-formal-conjectures')
os.makedirs(fcdest, exist_ok=True)
out = subprocess.run(['git','-C',FC,'status','--porcelain'],capture_output=True,text=True).stdout
fc_copied=[]
for line in out.splitlines():
    st, path = line[:2], line[3:].strip('"')
    if not st.startswith('??'): continue
    src = os.path.join(FC, path)
    if os.path.isdir(src): continue
    if path.startswith(('OMAReductions/','OMAStatements/')): continue
    ext = os.path.splitext(path)[1].lower()
    if ext not in {'.lean','.log','.toml','.json','.txt'}: continue
    dst = os.path.join(fcdest, path.replace('/','_') if '/' in path else path)
    os.makedirs(os.path.dirname(dst),exist_ok=True)
    shutil.copy2(src,dst); fc_copied.append(path)
for d in ['OMAReductions','OMAStatements']:
    shutil.copytree(os.path.join(FC,d), os.path.join(fcdest,d), dirs_exist_ok=True)
diff = subprocess.run(['git','-C',FC,'diff','lakefile.toml'],capture_output=True,text=True).stdout
open(os.path.join(fcdest,'lakefile.toml.diff'),'w').write(diff)
print("FC files copied:",len(fc_copied))
for p in fc_copied: print("  FC:",p)

# ---------- 2. notes.md snapshot ----------
snap = os.path.join(REPO,'.oma','scratch','NOTES-master-sandbox-snapshot-2026-12-12.md')
shutil.copy2(os.path.join(SANDBOX,'notes.md'), snap)
print("snapshot written:", snap, os.path.getsize(snap))

# ---------- 3. append turns 257-261 into canonical NOTES ----------
notes_path = os.path.join(REPO,'.oma','scratch','NOTES-El-Mallakh-2026-12-11.md')
txt = open(notes_path,encoding='utf-8').read()
stxt = open(os.path.join(SANDBOX,'notes.md'),encoding='utf-8').read()
i = stxt.index('## Turn 257 ')
block = stxt[i:]
assert '## Turn 257' in block and '## Turn 261' in block and '## Turn 262' not in block, "turn range check failed"
marker = ("<!-- RECOVERY-SYNC 2026-12-15: turns 257-261 below were written only in the\n"
          "     sandbox master notes (sandbox/notes.md; full snapshot: NOTES-master-sandbox-snapshot-2026-12-12.md)\n"
          "     and never ported into this file. The t257-t261 COMMITS + leaf file were pushed\n"
          "     (origin/oma/handoff-2026-12-11), but these prose entries existed nowhere else.\n"
          "     Inserted verbatim, in turn order, before Turn 262. Problem: the SIBLING leaf\n"
          "     oeis-a254576.R1.H1.R1.H2.R1.H2 (n+1 = 3*phi(n), namespace OMA.A254576SiblingH2). -->\n\n")
idx = txt.index('## Turn 262 ')
txt2 = txt[:idx] + marker + block.rstrip() + "\n\n" + txt[idx:]
open(notes_path,'w',encoding='utf-8').write(txt2)
print("NOTES appended: +%d bytes (turns 257-261)" % (len(txt2)-len(txt)))

# ---------- 4. differs list ----------
differs=[]
droot=os.path.join(DEST,'differs')
for root,dirs,files in os.walk(droot):
    for f in files:
        differs.append(os.path.relpath(os.path.join(root,f),DEST).replace(os.sep,'/'))
print("differs count:",len(differs))
for d in sorted(differs): print("  DIF:",d)

# ---------- 5. manifest ----------
man = """# RECOVERY UPLOAD MANIFEST - 2026-12-15

Everything in this folder existed ONLY on local disk (never committed/pushed) at the
time of the recovery upload, or diverged from the repo copy. Mirrored verbatim from:

  * sandbox/                         (Math-problems-863f7f93/sandbox)
  * sandbox/unsloth-tmp/             (excl. oma-main/ data dumps, *.npy, >1MB files)
  * sandbox/lts/                     (compile logs + agent briefs, t227-t261 era)
  * sandbox/.oma/                    (already identical to repo - nothing new)
  * C:/fc/formal-conjectures/        (fc-formal-conjectures/: untracked build-env
                                      .lean/.log files + OMAReductions/ + OMAStatements/
                                      module files + lakefile.toml.diff)
  * .unsloth_attachments/            (the two LeftToSolve handoff documents, Dec 2 + Dec 4)

Purged before commit (environment junk, reproducible): AppData/ (pip cache, NVIDIA,
PowerShell), GitHub CLI/ (config incl. credentials - NOT uploaded), Microsoft/ logs,
bin/ (gh/lake/lean/elan/python shims), .local/.

Skipped as too large / reproducible site dumps: solved_t199..t216.json + solved_final.json
(24-30MB each, solved-problem site feeds), unsloth-tmp/oma-main/ (site catalog data),
*.npy arrays (sibling_dual/spf t229), *.html page dumps.

Key items by problem:
  * oeis-a254576.R1.H1.R1.H2.R1.H2 (SIBLING leaf, n+1=3*phi(n), c=3):
      leaf_t257_snapshot.lean (1488-line leaf snapshot at t257; the LIVE leaf is
      committed in proofs/ at 4158 lines as of t269), turns 257-261 prose (appended
      into NOTES-El-Mallakh-2026-12-11.md), sibling_stage1_t229.json, lts/compile_leaf_t259-261*.log,
      lts/compile_sibling_t256-257*.log, n230-n261.md turn summaries, close2xx.json.
  * a254576 H2 wall lane (oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2 + R2 PR #296670):
      desk_note_t293.md (was untracked in repo unsloth-tmp/), agent_t294.txt +
      agent_4lvl_t294.txt (t294 briefs, untracked), beat_t290.json, m8_api.lean,
      m8_live*.lean, probe_even/names*/sig.lean, gen_t289_assembly2.py,
      t289_chain.lean.part, t290_probe_pinned.lean + t291_recheck.log (sandbox copies),
      descent*_t274.py, desk_note_t273/t277.md, wiki_t273/ (attempt/repair/failure json),
      probe_lemmas_t278.lean + overlap_structure_t273.lean (sandbox copies).
  * x200 MWIS bridge / certificate lane (t227-t237): bridge_proof_x200_t232.lean,
      probe_bridge_t232.lean, lts/compile_bridge_t232-233*.log, lts/lp_t227*.py+json+log,
      lts/compile_vehicle_t227-228*.log, FC BridgeDataX200.lean / BridgeListed.lean /
      BridgeMass*.lean / BridgeWD.lean / RatCertX*.lean / ApplyGate254.lean / gate254.log.
  * mo-285146 H2 lane: mo285146_h2_t150/t175/t176/t178/t189/t191/t192/t196_te.lean,
      mo285146_h2_skeleton_t195.lean, oeis-a254576_H2_draft_t186.lean,
      m285146_t188_landscape.md, E254576_H2_draft.lean (FC), compile_h2skeleton_t21x logs.
  * early lanes (t62-t147): dualsum_*, k4/k5/k6 census, crown_t84, matching/maxis t62,
      bstar/cnf/oneliner t63, window/sizekill, satlaw, y2*, ufilter/v3filter,
      kearnes_residue.pdf+txt (reference), bank_t216, fold_h2_skeleton_*.
  * wiki attempt posts: attempt_t218-t253*.txt + *_body.json, close*/open* jsons,
      wiki_t273/, failure_t261.json.
  * desk notes + turn summaries: desk_note_t217-t223*, done_t258/259.md, n*.md,
      note_t265_post.md, agent briefs (agent*.txt, brief_t23x.txt), join.txt copies.
  * FC build env: OMAReductions/ (8 module files incl. R_mo_285146_R1 + the a254576
      R1-chain stems), OMAStatements/ (S_arxiv_2402_15372 + a254576 statement),
      lakefile.toml.diff (the OMAReductions/OMAStatements lean_lib addition),
      probe2-6.lean, sibling_t230.lean, InstantT243.lean, Probe254*.lean, ProbeFinsum*.lean,
      L1b_parity_t83.lean, compile logs t83/t100/t102/t148/t195.

differs/ = sandbox copies whose content DIVERGES from a same-named repo file (both
versions kept; repo copy is the canonical committed one unless noted otherwise).

Also uploaded outside this folder (same commit):
  * .oma/scratch/NOTES-master-sandbox-snapshot-2026-12-12.md  (full sandbox/notes.md,
    1.22MB - turns 112-261 master; unique content = turns 257-261, now also appended
    into NOTES-El-Mallakh-2026-12-11.md)
  * unsloth-tmp/agent_t294.txt, unsloth-tmp/agent_4lvl_t294.txt,
    unsloth-tmp/desk_note_t293.md  (were untracked)
  * branch main-backup-20261207 pushed (3 unpushed statement-track commits:
    arxiv-2602.04034, arxiv-2402.15372, arxiv-2611.23687).
"""
open(os.path.join(DEST,'MANIFEST-RECOVERY.md'),'w').write(man)
print("manifest written")
