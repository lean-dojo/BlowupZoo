#!/usr/bin/env bash
# Build the book reader in a separate build directory.
#
# Mirror reader/ to the build directory, install dependencies there (node_modules never lives in
# the source tree), build, then copy the finished static site and the published assets to the
# output directory. The data step reads data/nodes.json and content/ through BOOK_ROOT.
#
# Usage: reader/build.sh
#   BUILD_DIR   build directory (default: <book>/_build/reader)
#   OUT_DIR     output directory (default: <book>/_out)
#   BOOK_REPO   Lean checkout for the module graph (default: the repository root, one level up)

set -euo pipefail

reader_src=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
book_root=$(cd "$reader_src/.." && pwd)
build_dir="${BUILD_DIR:-$book_root/_build/reader}"
out_dir="${OUT_DIR:-$book_root/_out}"

export COREPACK_ENABLE_DOWNLOAD_PROMPT=0
export COREPACK_HOME="${COREPACK_HOME:-$book_root/_build/corepack}"
export BOOK_ROOT=$book_root

echo "reader: mirroring $reader_src to $build_dir"
mkdir -p "$build_dir"
rsync -a --delete --exclude node_modules --exclude dist --exclude public "$reader_src/" "$build_dir/"

cd "$build_dir"
echo "reader: installing dependencies"
corepack pnpm install --frozen-lockfile --store-dir "$book_root/_build/pnpm-store" >/dev/null

echo "reader: route tests"
node --test scripts/*.test.mjs >/dev/null

echo "reader: building"
corepack pnpm build

echo "reader: copying to $out_dir"
mkdir -p "$out_dir"
rsync -a --delete "$build_dir/dist/" "$out_dir/"
mkdir -p "$out_dir/assets"
# Publish rendered figures and animations only, not the scripts that make them.
rsync -a --exclude '*.py' --exclude '__pycache__/' --exclude 'data/' --exclude 'figures/' \
  "$book_root/content/assets/" "$out_dir/assets/"
echo "reader: done; serve with: python3 $book_root/serve.py --dir $out_dir"
