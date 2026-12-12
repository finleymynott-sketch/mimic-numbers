#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -x .tools/elan/bin/lake ]]; then
  export ELAN_HOME="$PWD/.tools/elan"
  export PATH="$ELAN_HOME/bin:$PATH"
  export MATHLIB_CACHE_DIR="$PWD/.tools/mathlib-cache"
fi
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
export PYTHONDONTWRITEBYTECODE=1
case "$*" in
  ""|--quick|--both) ;;
  *) echo "Usage: ./verify.sh [--quick|--both]" >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
if ! command -v lake >/dev/null; then
  echo "Install elan for Lean 4, then run ./verify.sh again." >&2
  exit 1
fi
echo "Verification started $(date -u '+%Y-%m-%d %H:%M:%S UTC')"
lean --version
lake --version
python3 --version
python3 checks/fetch.py
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/Log/Basic.olean ]]; then
  lake exe cache get Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.MonoidAlgebra.Basic \
    Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Analysis.SpecificLimits.Basic \
    Mathlib.Analysis.SpecificLimits.Normed Mathlib.Data.Nat.Digits.Lemmas \
    Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
fi
lake build Solution
echo "Checking pinned dependencies against the manifest"
python3 - <<'PY'
import json, subprocess
from pathlib import Path
mf = json.loads(Path("lake-manifest.json").read_text())
for pkg in mf["packages"]:
    root = Path(mf["packagesDir"]) / pkg["name"]
    rev = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
    if rev != pkg["rev"]:
        raise SystemExit(f"Revision mismatch in {root}")
    subprocess.run(["git", "-C", str(root), "diff", "--quiet", "HEAD", "--"], check=True)
    print(f"{pkg['name']} {rev}")
PY
echo "Checking the public statements and allowed axioms"
lake env lean -DwarningAsError=true checks/Audit.lean
echo "Replaying all project modules"
lake env leanchecker --verbose Solution
echo "Project replay passed"
if [[ "${1:-}" != "--quick" ]]; then
  echo "Replaying the complete imported environment in a fresh kernel environment"
  lake env leanchecker --verbose --fresh Solution
  echo "Fresh replay passed"
fi
echo "Checking the executable against independent counts"
python3 checks/crosscheck.py
if [[ "$*" == "--both" ]]; then
  python3 checks/second.py
fi
echo "All requested checks passed $(date -u '+%Y-%m-%d %H:%M:%S UTC')"
