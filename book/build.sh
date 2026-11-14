#!/usr/bin/env bash
# Build the book: figures, references, the chapters' parts, [[link]] collection, node export,
# proof maps, checks, reader.
#
# Usage: ./build.sh [--skip-figures] [--skip-lean] [--skip-reader]
#   --skip-figures  keep the PNG and GIF files already in content/assets
#   --skip-lean     reuse the last Lean export in _build/lean
#   --skip-reader   stop after the checks, without building the reader (which needs Node); the
#                   link and export steps still call lake unless --skip-lean is given too
# Environment: BOOK_REPO (the built checkout, read only; default the parent directory), PYTHON,
# OUT_DIR (default _out), FIGURE_JOBS (figure scripts run at once, default 8).
#
# Every step fails the build on error. The last step writes data/reader-report.json; its
# "pending" list holds links to chapters that are planned but not written yet.

set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
cd "$root"
export BOOK_REPO=${BOOK_REPO:-$(cd "$root/.." && pwd)}
export PYTHON=${PYTHON:-python3}
export OUT_DIR=${OUT_DIR:-$root/_out}
if [[ ! -f $BOOK_REPO/lakefile.toml && ! -f $BOOK_REPO/lakefile.lean ]]; then
  echo "build.sh: $BOOK_REPO is not a Lake project; set BOOK_REPO to the built checkout" >&2
  exit 2
fi
skip_figures=0
skip_lean=0
skip_reader=0
for arg in "$@"; do
  case "$arg" in
    --skip-figures) skip_figures=1 ;;
    --skip-lean) skip_lean=1 ;;
    --skip-reader) skip_reader=1 ;;
    *) echo "build.sh: unknown argument $arg" >&2; exit 2 ;;
  esac
done

step() { printf '\n== %s\n' "$1"; }

if [[ $skip_figures == 0 ]]; then
  step "figures"
  # One script per figure; *_common.py files are helpers imported by the others.
  mkdir -p _build/figures
  scripts=$(ls content/assets/figures/ch[0-9][0-9]_*.py | grep -v '_common\.py$')
  failed=0
  printf '%s\n' $scripts | xargs -P "${FIGURE_JOBS:-8}" -I{} sh -c \
    'log=_build/figures/$(basename {} .py).log; if timeout 180 "$PYTHON" {} >"$log" 2>&1; then echo "  ok   {}"; else echo "  FAIL {} (see $log)"; exit 1; fi' \
    || failed=1
  [[ $failed == 0 ]] || { echo "build.sh: a figure script failed" >&2; exit 1; }
fi

step "references"
timeout 120 "$PYTHON" tooling/select_references.py

step "parts"
# The chapters' references and phases in content/_parts, merged into references.json and
# phases.json before the links are collected and checked.
timeout 120 "$PYTHON" tooling/merge_parts.py

if [[ $skip_lean == 0 ]]; then
  step "links"
  timeout 900 "$PYTHON" tooling/collect_links.py --strict
  step "export"
  timeout 1900 "$PYTHON" tooling/export_atlas.py
else
  step "export (reusing the last Lean run)"
  timeout 600 "$PYTHON" tooling/export_atlas.py --skip-lean
fi

step "proof maps"
# One static picture per part of the book, from data/nodes.json, in data/proof-maps.
timeout 600 "$PYTHON" tooling/proof_maps.py

step "checks"
timeout 600 "$PYTHON" tooling/check_chapters.py --json data/check-report.json

if [[ $skip_reader == 1 ]]; then
  step "done (reader skipped)"
  exit 0
fi

step "reader"
OUT_DIR=$OUT_DIR timeout 1800 reader/build.sh

step "done"
"$PYTHON" - <<'PY'
import json
report = json.load(open("data/reader-report.json"))
print(f"reader: {len(report['errors'])} errors, {len(report['warnings'])} warnings, "
      f"{len(report['pending'])} links to chapters not written yet")
for line in report["pending"]:
    print("  pending: " + line)
PY
echo "serve with: $PYTHON $root/serve.py   (http://127.0.0.1:4717/)"
