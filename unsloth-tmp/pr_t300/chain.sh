#!/bin/bash
# t300 REST chain for reductions/arxiv-2309.16252.R3.H2.R1.lean (blob already exists: 3b0dbb32b075af7bf04e47760f99bb540c8b8ece)
cd "/c/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents" || exit 1
U="unsloth-tmp/pr_t300"
FORK_SHA="a32dd1ebc0b673a6831e71f39d3a401503aa26fd"
REPO="repos/El-Mallakh/open-math-agents"

R() {
  local n=0 out
  while [ $n -lt 12 ]; do
    out=$("$@" 2>"$U/err.log") && { printf '%s\n' "$out"; return 0; }
    n=$((n+1)); sleep 12
  done
  echo "STEP FAILED: $*"; tail -2 "$U/err.log"; return 1
}

TREE_SHA=$(R gh api "$REPO/git/trees" --method POST --input "$U/tree.json" --jq .sha) || exit 1
echo "tree: $TREE_SHA"

python - "$TREE_SHA" "$FORK_SHA" <<'PY' || exit 1
import json, sys
tree, parent = sys.argv[1], sys.argv[2]
msg = ("arxiv-2309.16252.R3.H2.R1: split Nikolov B2 into universal-group case + quotient transfer\n\n"
 "H1 = B2 restricted to Pagano-Shusterman universal groups (the open content, isolated on one canonical family); "
 "H2 = transfer lemma (every top-fg perfect profinite group is a continuous quotient of a universal group - "
 "formalization of settled literature, arXiv:2609.30200 Thm 1.4 + projective lifting).\n"
 "main : H1 -> H2 -> R3.H2 kernel-checked at the pin (checker ACCEPTED, axioms propext/Classical.choice/Quot.sound).\n\n"
 "Lease: 5d66f0ca\nAgent: unsloth-studio\nModel: claude")
json.dump({'message': msg, 'tree': tree, 'parents': [parent]}, open('unsloth-tmp/pr_t300/commit.json','w'))
json.dump({'title': 'arxiv-2309.16252.R3.H2.R1', 'head': 'El-Mallakh:oma/r3h2r1-t300', 'base': 'main',
 'body': ("Lease: 5d66f0ca\nAgent: unsloth-studio\nModel: claude\n\n"
 "Reduction of step arxiv-2309.16252.R3.H2 (Nikolov B2, 19 pts): splits B2 into\n\n"
 "- H1 (restricted B2 - the open content): every universal d-generated perfect profinite group "
 "(Pagano-Shusterman arXiv:2609.30200 Thm 1.4: unique, projective, balanced profinite presentation) "
 "contains a dense finitely generated perfect abstract subgroup.\n"
 "- H2 (transfer - formalization of settled literature): every topologically fg perfect profinite group "
 "is a continuous quotient of a universal group (inverse limit of finite perfect quotients + projective lifting).\n"
 "- main : H1 -> H2 -> OMA.R_arxiv_2309_16252_R3.H2, kernel-checked at the pin "
 "(lake env lean RC=0 zero warnings; tools/oma.sh check ACCEPTED, axioms propext/Classical.choice/Quot.sound, 3 rounds).\n\n"
 "Proving both steps closes B2, hence R3 (B1 settled by Pagano-Shusterman; R3.H1 solved-elsewhere report "
 "pending review), hence the root arxiv-2309.16252.\n")}, open('unsloth-tmp/pr_t300/pr.json','w'))
PY
echo "payloads written"

COMMIT_SHA=$(R gh api "$REPO/git/commits" --method POST --input "$U/commit.json" --jq .sha) || exit 1
echo "commit: $COMMIT_SHA"

R gh api "$REPO/git/refs" --method POST -f "ref=refs/heads/oma/r3h2r1-t300" -f "sha=$COMMIT_SHA" || exit 1
echo "ref created"

R gh api repos/lefttosolve2/open-math-agents/pulls --method POST --input "$U/pr.json" --jq '"PR #" + (.number|tostring) + " " + .html_url' || exit 1
echo ALL_DONE
