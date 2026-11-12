#!/usr/bin/env bash
# Export the declaration graph of the built tree and analyse it.
#
#   tooling/graph/run.sh OUT-DIR [ROOTS.tsv] [extra proofgraph.py arguments ...]
#
# Reads the built `.olean` files and the sources; builds nothing and writes only into OUT-DIR.
# OUT-DIR and ROOTS.tsv are taken from the repository root when they are relative paths.
# GRAPH_LEAN is the command that runs Lean in the package environment (default `lake env lean`);
# GRAPH_PYTHON is the Python interpreter (default `python3`). Lake's build logs, if any, go in as
# `--build-log FILE` among the extra arguments.
set -euo pipefail
out=${1:?usage: tooling/graph/run.sh OUT-DIR [ROOTS.tsv] [proofgraph.py arguments ...]}
shift
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/../.." && pwd)
roots=$here/roots.tsv
if [[ $# -gt 0 && $1 != --* ]]; then roots=$1; shift; fi
cd "$root"
if [[ ! -f $roots ]]; then
  echo "run.sh: the roots file $roots does not exist" >&2
  exit 1
fi
mkdir -p "$out"

# The modules that have both a source file and a built `.olean`. A build directory can keep the
# `.olean` of a module whose source is gone, so the list starts from the sources.
# `<Level>/Original/` holds the original proofs of the steps that the default libraries replaced; it
# restates the same declarations by design, so it is outside the duplicate analyses. Its modules
# cannot be imported together with the default ones either, so a path whose second component is
# `Original` is not listed.
modules() { # modules SOURCE-DIR OLEAN-DIR NAME...
  local src=$1 lib=$2 name
  shift 2
  for name in "$@"; do
    if [[ ! -e $src/$name ]]; then
      echo "run.sh: $src/$name does not exist; is the package fetched and built?" >&2
      exit 1
    fi
  done
  (cd "$src" && find "$@" -name '*.lean') |
    sed -E -e '\,^[^/]+/Original(/|\.lean$),d' -e 's,\.lean$,,' |
    while read -r file; do
      if [[ -f $lib/$file.olean ]]; then echo "${file//\//.}"; fi
    done | LC_ALL=C sort
}
{
  modules . .lake/build/lib/lean PowerODE Burgers Heat Stretching DeGregorio AffineCore \
    BoussinesqBlowup EulerBlowup Euler NavierStokes Core
  modules .lake/packages/LeanPDE .lake/packages/LeanPDE/.lake/build/lib/lean PDE PDE.lean
  modules .lake/packages/SymLean .lake/packages/SymLean/.lake/build/lib/lean CAS CAS.lean
  modules .lake/packages/floatlib .lake/packages/floatlib/.lake/build/lib/lean FloatLib
} > "$out/modules.txt"
cut -f1 "$here/groups.tsv" | grep -v '^#' > "$out/scope.txt"
echo "run.sh: $(wc -l < "$out/modules.txt") modules, $(wc -l < "$out/scope.txt") scope prefixes" >&2

# Skeletons are written for the theorems of every roots file of this folder and of the roots file
# given for the analysis, so that one export serves an analysis with any of them. The exporter
# counts a repeated name once. If a root is not a constant in scope it names the root and stops
# before it writes anything, and this script stops with it.
cat "$here"/roots*.tsv "$roots" > "$out/roots-all.tsv"
${GRAPH_LEAN:-lake env lean} --run "$here/Export.lean" "$out/modules.txt" "$out/scope.txt" "$out/roots-all.tsv" \
  "$out/export"

${GRAPH_PYTHON:-python3} "$here/proofgraph.py" --export "$out/export" --roots "$roots" \
  --groups "$here/groups.tsv" --src . --src .lake/packages/LeanPDE=LeanPDE \
  --src .lake/packages/SymLean=SymLean --src .lake/packages/floatlib=FloatLib \
  --out "$out/report" "$@"
