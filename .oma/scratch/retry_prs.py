
import urllib.request, urllib.error, urllib.parse, json, base64, subprocess, time, os, tempfile

os.chdir(r"C:\Users\George\Documents\Unsloth Studio\Projects\Math-problems-863f7f93\open-math-agents")
TMPD = tempfile.gettempdir()
REPO_FORK = "El-Mallakh/open-math-agents"
REPO_UP = "lefttosolve2/open-math-agents"
TOK = subprocess.run(["gh","auth","token"],capture_output=True,text=True).stdout.strip()
PARENT = "f3ef25234d4a"  # need full sha
# resolve full parent sha
def api(method, repo, path, body=None, timeout=90, tries=1):
    url = f"https://api.github.com/repos/{repo}/{path}"
    data = json.dumps(body).encode() if body is not None else None
    last = None
    for t in range(tries):
        req = urllib.request.Request(url, data=data, method=method)
        req.add_header("Authorization", "token " + TOK)
        req.add_header("Accept", "application/vnd.github+json")
        if data: req.add_header("Content-Type", "application/json")
        try:
            with urllib.request.urlopen(req, timeout=timeout) as r:
                return r.status, json.loads(r.read().decode())
        except urllib.error.HTTPError as e:
            last = (e.code, e.read().decode()[:200])
            if e.code in (429,500,502,503,504) and t < tries-1:
                time.sleep(20*(t+1)); continue
            return last
        except Exception as e:
            last = (-1, str(e)[:200])
            if t < tries-1: time.sleep(20*(t+1)); continue
            return last
    return last

st, body = api("GET", REPO_UP, f"commits/{PARENT}")
PARENT = body["sha"] if st==200 else None
print("parent full:", (PARENT or "?")[:12])

JOBS = [
 dict(pid="mo-348510", slug="mo348510", branch="oma/single-20261207-mo348510", path="proofs/mo-348510.lean", blob="28a942a4574fa21f4df2fe8b371622275973c3de", old_pr=220512),
 dict(pid="Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H2", slug="827-r1h1r1h1h2", branch="oma/single-20261207-827-r1h1r1h1h2", path="proofs/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H2.lean", blob="ea7a6342eaa27ef5b2b06e8adf955e79ce8f0df3", old_pr=221409),
 dict(pid="Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H3", slug="827-r1h1r1h1h3", branch="oma/single-20261207-827-r1h1r1h1h3", path="proofs/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H3.lean", blob="299674646192bcbdf7895944d6b387918c892b46", old_pr=222273),
 dict(pid="Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H2", slug="827-r1h2r1h2", branch="oma/single-20261207-827-r1h2r1h2", path="proofs/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H2.lean", blob="79a0c67813", old_pr=None),
 dict(pid="Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H3", slug="827-r1h2r1h3", branch="oma/single-20261207-827-r1h2r1h3", path="proofs/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H3.lean", blob="6e6c39f625", old_pr=None),
]

# full blob shas for the two short ones
for j in JOBS:
    if len(j["blob"]) < 40:
        lh = subprocess.run(["git","hash-object",j["path"]],capture_output=True,text=True).stdout.strip()
        j["blob"] = lh
        print("resolved", j["slug"], lh[:12])

def make_pr(j):
    bf = os.path.join(TMPD, f"prbody_{j['slug']}.md")
    for attempt in range(6):
        r = subprocess.run(["gh","pr","create","--repo",REPO_UP,"--base","main","--head",f"El-Mallakh:{j['branch']}",
                            "--title",j["pid"],"--body-file",bf],capture_output=True,text=True)
        if r.returncode == 0:
            return r.stdout.strip()
        err = r.stderr
        if "already exists" in err:
            rr = subprocess.run(["gh","pr","list","--repo",REPO_UP,"--author","El-Mallakh","--state","open","--head",j["branch"],
                                 "--json","number","--jq",".[0].number"],capture_output=True,text=True)
            if rr.stdout.strip():
                return f"https://github.com/{REPO_UP}/pull/{rr.stdout.strip()}"
        print(f"    pr attempt {attempt+1} failed: {err[:140]}")
        time.sleep(25*(attempt+1))
    return None

results = []
for j in JOBS:
    pid = j["pid"]
    print("="*66); print(pid)
    # ensure branch exists (commit+ref) — for r1h2r1h3 it doesn't yet
    st, body = api("GET", REPO_FORK, f"git/refs/heads/{j['branch']}", tries=3)
    need_commit = (st == 404)
    if need_commit:
        print("  branch missing — recreating commit+ref")
        # verify blob exists; if not create it
        bst, bbody = api("GET", REPO_FORK, f"git/blobs/{j['blob']}", tries=3)
        if bst != 200:
            raw = open(j["path"],"rb").read()
            bst, bbody = api("POST", REPO_FORK, "git/blobs", {"content": base64.b64encode(raw).decode(), "encoding":"base64"}, tries=4)
            if bst != 201:
                print(f"  BLOB FAIL {bst}: {bbody}"); results.append((pid,"BLOBFAIL")); continue
        stt, tbody = api("GET", REPO_FORK, f"git/trees/{PARENT}", tries=4)
        if stt != 200:
            print(f"  TREE FAIL {stt}: {tbody}"); results.append((pid,"TREEFAIL")); continue
        stt, tbody = api("POST", REPO_FORK, "git/trees", {"base_tree": tbody["sha"], "tree":[{"path":j["path"],"mode":"100644","type":"blob","sha":j["blob"]}]}, tries=4)
        if stt not in (200,201):
            print(f"  MKTREE FAIL {stt}: {tbody}"); results.append((pid,"MK TREEFAIL")); continue
        stc, cbody = api("POST", REPO_FORK, "git/commits", {"message": pid, "tree": tbody["sha"], "parents":[PARENT]}, tries=5)
        if stc != 201:
            print(f"  COMMIT FAIL {stc}: {cbody}"); results.append((pid,"COMMITFAIL")); continue
        sfr, rbody = api("POST", REPO_FORK, "git/refs", {"ref": f"refs/heads/{j['branch']}", "sha": cbody["sha"]}, tries=4)
        if sfr != 201:
            print(f"  REF FAIL {sfr}: {rbody}"); results.append((pid,"REFFAIL")); continue
        print(f"  branch ok {j['branch']} commit {cbody['sha'][:10]}")
    else:
        print(f"  branch exists ({body['object']['sha'][:10]})")
    prurl = make_pr(j)
    if not prurl:
        results.append((pid,"PRFAIL")); continue
    prnum = prurl.split("/")[-1]
    print(f"  PR ok {prurl}")
    # sent.tsv (avoid duplicates)
    sent = open(".oma/batch/sent.tsv").read()
    if prurl not in sent:
        with open(".oma/batch/sent.tsv","a") as f:
            f.write(f"{int(time.time())}\t{prurl}\t{j['path']}\t{j['blob']}\t{pid}\n")
    results.append((pid,"PR"+prnum, j["blob"][:10]))
    time.sleep(5)

print("="*66)
for r in results: print(r)
