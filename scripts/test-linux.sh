#!/usr/bin/env bash
# Private smoke test only. No commit, push or registration.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $(uname -s) != Linux ]]; then
  echo "This test uses Linux bubblewrap. Use a Linux environment." >&2
  exit 2
fi
for cmd in git bwrap elan python3; do
  command -v "$cmd" >/dev/null || { echo "Missing $cmd" >&2; exit 2; }
done
expected=leanprover/lean4:v4.35.0
[[ "$(tr -d '[:space:]' <lean-toolchain)" = "$expected" ]] || {
    echo "Run this only in the 4.35.0 port tree." >&2
    exit 2
}
python3 -IB scripts/check-lean-sources.py
export GIT_TERMINAL_PROMPT=0
export ELAN_TOOLCHAIN="$expected"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
elan toolchain install "$expected"
lean --version | grep -F 'version 4.35.0,'
if [[ ! -f lake-manifest.json ]]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
fi
python3 -IB - <<'PY'
import json
from pathlib import Path
j=json.loads(Path("lake-manifest.json").read_text())
dep,=[x for x in j["packages"] if x["name"]=="mathlib"]
if dep["rev"]!="56a005855ea17e0b0958f73ec801ae140b0a1679":
    raise SystemExit("Wrong Mathlib revision")
print("Mathlib pin matches.")
PY
lake exe cache get
lake build +OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds:olean
echo 'Upstream bound built.'
lake build Challenge Solution
echo 'Statement and application built.'
bash scripts/verify-comparator.sh
echo 'Local Comparator finished. No registration was attempted.'
