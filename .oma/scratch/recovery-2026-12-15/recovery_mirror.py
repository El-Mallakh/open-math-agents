
import os, shutil, hashlib

SANDBOX = 'sandbox'
REPO    = 'open-math-agents'
DEST    = os.path.join(REPO, '.oma', 'scratch', 'recovery-2026-12-15')

repo_files = {}
for d in [os.path.join(REPO,'.oma','scratch'), os.path.join(REPO,'unsloth-tmp'), os.path.join(REPO,'proofs')]:
    for root,dirs,files in os.walk(d):
        for f in files:
            repo_files.setdefault(f, []).append(os.path.join(root,f))

SKIP_DIRS  = {'oma-main','__pycache__','.git'}
SKIP_EXT   = {'.npy','.html'}
SKIP_NAMES = {'.gitconfig','repo_turns.txt','sandbox_turns.txt','turns257_261.md'}
MAXCOPY    = 1_000_000
MAXDIFF    = 200_000

def h(p):
    return hashlib.md5(open(p,'rb').read()).hexdigest()

copied=[]; differs=[]; skipped_big=[]; same=0
walks = [(SANDBOX,''), (os.path.join(SANDBOX,'unsloth-tmp'),'unsloth-tmp'),
         (os.path.join(SANDBOX,'lts'),'lts'), (os.path.join(SANDBOX,'.oma'),'.oma')]
for base,rel0 in walks:
    for root,dirs,files in os.walk(base):
        dirs[:] = [d for d in dirs if d not in SKIP_DIRS]
        for f in files:
            if f in SKIP_NAMES: continue
            ext = os.path.splitext(f)[1].lower()
            if ext in SKIP_EXT: continue
            src = os.path.join(root,f)
            try: sz = os.path.getsize(src)
            except OSError: continue
            rel = os.path.relpath(src, SANDBOX).replace(os.sep,'/')
            if f in repo_files:
                if any(h(src)==h(rp) for rp in repo_files[f]):
                    same+=1; continue
                if sz<=MAXDIFF:
                    dst=os.path.join(DEST,'differs',rel); differs.append((rel,sz))
                else:
                    skipped_big.append((rel,sz)); continue
            else:
                if sz>MAXCOPY:
                    skipped_big.append((rel,sz)); continue
                dst=os.path.join(DEST,rel); copied.append((rel,sz))
            os.makedirs(os.path.dirname(dst),exist_ok=True)
            shutil.copy2(src,dst)

print("identical-to-repo (skipped):",same)
print("copied (not-in-repo):",len(copied),"bytes:",sum(s for _,s in copied))
print("copied (differs-from-repo):",len(differs),"bytes:",sum(s for _,s in differs))
print("skipped >size:",len(skipped_big))
for r,s in skipped_big[:20]: print("  BIG:",r,s)
print("---- NEW FILES ----")
for r,s in sorted(copied): print("  NEW:",r,s)
print("---- DIFFERS FILES ----")
for r,s in sorted(differs): print("  DIF:",r,s)
