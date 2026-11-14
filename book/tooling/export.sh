#!/usr/bin/env bash
# Merge the chapters' parts from content/_parts, collect the chapters' [[links]] into
# content/phases.json, then export data/nodes.json from the built Lean tree in $BOOK_REPO (read
# only; nothing is built or written there).
#
# Usage: tooling/export.sh [--skip-lean]
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root"
py=${PYTHON:-python3}
timeout 120 "$py" tooling/merge_parts.py
if [[ "${1:-}" != "--skip-lean" ]]; then
  timeout 900 "$py" tooling/collect_links.py
fi
timeout 1900 "$py" tooling/export_atlas.py "$@"
