#!/usr/bin/env python3
"""Generate the row shards of the residual certificate for one candidate.

The certificate checks every β row j = 0, ..., N of the residual rule with a Boolean row check
`<route>ResidualRowCheck j` (defined in the program module of the candidate, see
Profile/ResidualRowCheck.lean for the generic check). This script writes
* Profile/Certificates/<Route>ResidualRows<m>.lean, m = 0, 1, ...: the range theorems
  `<route>ResidualRows_range<k>` for k = M m, ..., M m + M - 1 (M = `--shards-per-module`),
  each proving the row check for `--rows-per-shard` consecutive rows with
  `cega [fast, batch := 1]` (one kernel declaration per row, so the kernel profile keeps one row's
  numbers alive at a time), checked one after the other (`Elab.async false`);
* Profile/Certificates/<Route>ResidualRows.lean: joins the ranges into
  `<route>ResidualRows_check : ∀ j : Fin (N + 1), <route>ResidualRowCheck j = true`.
The refined candidate (M = 1200) has N = 2406; θ has 613 nodes (L = 150). Choose the rows per
shard so that every shard stays under 60 s and 8 GB in the kernel profile: with the θ node rows
of Profile/ThetaNodeRowTablesCos and ThetaNodeRowTablesSin a refined row costs about 8 s of
kernel time, the imports about 4 s and 4 GB, and the memory does not grow with the rows of a
shard. Three rows per shard take about 30 s and 5 GB in the kernel profile; a module of five
shards shares the imports among fifteen rows. Usage:
  generate-residual-shards.py --route refined --beta-nodes 2406 --rows-per-shard 3 \\
    --shards-per-module 5 --program NavierStokes.Nonuniqueness.Profile.RefinedResidualProgram \\
    [--out-dir DIR] [--write]
Without --write the script lists the files it would write and checks existing ones.
"""
import argparse
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, "..", "..", "Profile", "Certificates")
NAMESPACE = "NavierStokes.SpectralProfile"
HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module
"""


def range_text(route, program, N, k, j0, count):
    """The range theorem `<route>ResidualRows_range<k>` for the rows `j0, …, j0 + count - 1`."""
    return f"""{f'''/-- For refined radial-node indices `{j0} ≤ j < {j0 + count}`, `β_j = j π / 4812`, the
integer sum `∑ n < 613, thetaWeight n * (R₀² + R₁² + R₂²)` is at most `refinedRowBound j`.
The three `R_c` are signed residual-pair values at `θ_n = n π / 1224`, `n ≤ 612`.
The `26` factor rows have `352`-bit signed slots at scale `2^244`; the trigonometric words
are at scale `2^62`. Inputs use `1200` coefficient rows (`1201` polar rows) and `150` angular
coefficients on the grid `2^-120`. The range\'s local index is added to `{j0}`. -/
''' if route == 'refined' and N == 2406 and program == 'NavierStokes.Nonuniqueness.Profile.RefinedResidualProgram' else ''}theorem {route}ResidualRows_range{k} :
    RangeAll (fun j : Fin ({N} + 1) ↦ {route}ResidualRowCheck j = true) {j0} {count} := by
  unfold RangeAll
  cega [fast, batch := 1]
"""


def module_text(route, program, N, ranges):
    """The module of the range theorems `ranges` (index, first row, rows)."""
    j0 = ranges[0][1]
    last = ranges[-1][1] + ranges[-1][2] - 1
    title = f"Row {j0}" if last == j0 else f"Rows {j0} to {last}"
    body = ("The row check holds (`cega [fast]`)." if last == j0 else
            "Each row check in this range holds, one kernel declaration per row (`cega [fast]`),\n"
            "checked one after the other.")
    theorems = "\n".join(range_text(route, program, N, k, j, c) for k, j, c in ranges)
    return f"""{HEADER}
public import {program}
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import {program} -- shake: keep

/-!
# {title} of the residual rule of the {route} candidate

{body}
-/

@[expose] public section

set_option Elab.async false

namespace {NAMESPACE}

open CAS.Numerics

{theorems}
end {NAMESPACE}
"""


def join_text(route, Route, N, ranges, nmodules):
    imports = "\n".join(f"public import NavierStokes.Nonuniqueness.Profile.Certificates."
                        f"{Route}ResidualRows{m}" for m in range(nmodules))
    # balanced joins, each with its range as literals, so that no count is a long sum
    lines = []
    counter = [0]

    def join(lo, hi):
        if hi - lo == 1:
            return f"{route}ResidualRows_range{ranges[lo][0]}"
        mid = (lo + hi) // 2
        left, right = join(lo, mid), join(mid, hi)
        start = ranges[lo][1]
        count = sum(c for _, _, c in ranges[lo:hi])
        name = f"h{counter[0]}"
        counter[0] += 1
        lines.append(f"  have {name} : RangeAll (fun j : Fin ({N} + 1) ↦ {route}ResidualRowCheck j = true)")
        lines.append(f"      {start} {count} := rangeAll_append {left} {right}")
        return name

    top = join(0, len(ranges))
    body = "\n".join(lines)
    return f"""{HEADER}
{imports}

/-!
# Every row of the residual rule of the {route} candidate

The {len(ranges)} checked ranges cover the rows `0, …, {N}`.
-/

@[expose] public section

namespace {NAMESPACE}

open CAS.Numerics

{'''/-- All `2407` refined radial nodes `β_j = j π / 4812`, `j ≤ 2406`, satisfy the weighted
integer residual-row bound `refinedRowBound j` over the `613` angular nodes `θ_n = n π / 1224`.
The `26` factor rows use `352`-bit slots at scale `2^244`, and trigonometric words use `2^62`.
The row-check soundness theorem bounds the sine-weighted sum of the real node-formula squares
by `refinedRowBound j / (612 * 2^100 * (968 * 2^674)^2)`.
This collector supplies the row checks for that normalization. -/
''' if route == 'refined' and N == 2406 else ''}theorem {route}ResidualRows_check : ∀ j : Fin ({N} + 1), {route}ResidualRowCheck j = true := by
{body}
  exact forall_of_rangeAll {top}

end {NAMESPACE}
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--route", required=True, help="Lean prefix, e.g. published or refined")
    ap.add_argument("--beta-nodes", type=int, required=True, help="N (rows 0..N)")
    ap.add_argument("--rows-per-shard", type=int, required=True)
    ap.add_argument("--shards-per-module", type=int, default=1)
    ap.add_argument("--program", required=True, help="module defining <route>ResidualRowCheck")
    ap.add_argument("--out-dir", default=CERT)
    ap.add_argument("--write", action="store_true")
    a = ap.parse_args()
    route, N, R, M = a.route, a.beta_nodes, a.rows_per_shard, a.shards_per_module
    Route = route[0].upper() + route[1:]
    ranges = []
    j0, k = 0, 0
    while j0 <= N:
        count = min(R, N + 1 - j0)
        ranges.append((k, j0, count))
        j0 += count
        k += 1
    groups = [ranges[i:i + M] for i in range(0, len(ranges), M)]
    files = {os.path.join(a.out_dir, f"{Route}ResidualRows{m}.lean"):
             module_text(route, a.program, N, grp) for m, grp in enumerate(groups)}
    files[os.path.join(a.out_dir, f"{Route}ResidualRows.lean")] = \
        join_text(route, Route, N, ranges, len(groups))
    bad = 0
    for path, text in files.items():
        if a.write:
            os.makedirs(os.path.dirname(path), exist_ok=True)
            open(path, "w").write(text)
        elif not os.path.exists(path) or open(path).read() != text:
            print(f"differs: {path}")
            bad += 1
    print(f"{len(ranges)} shards of at most {R} rows for rows 0..{N} in {len(groups)} modules"
          + (" written" if a.write else f", {bad} files differ"))
    sys.exit(1 if bad and not a.write else 0)


if __name__ == "__main__":
    main()
