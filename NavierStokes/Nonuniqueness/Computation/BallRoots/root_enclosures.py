#!/usr/bin/env python3
"""Root enclosures for the Neumann-type Stokes modes of the unit ball below alpha = 100.

The script writes the Lean module Ball/RootEnclosureData.lean with three tables of open
intervals (a / 2^40, b / 2^40):

* the zeros of the spherical Bessel functions j_l below 100, l = 0, ..., 99 (mpmath,
  besseljzero of order l + 1/2), each as (c - 16, c + 16) around c = round(2^40 z), and for
  l = 0 the zeros k pi as (floor(2^40 k pi) - 16, ceil(2^40 k pi) + 16);
* the stored roots of the meridional (Y_zeros) and azimuthal (Z_zeros) boundary equations of
  bessel_zeros.mat, read from Ball/Data/BesselZeros/grid.json (numerators at 2^-96), as
  (c - 16, c + 17) around c = floor(2^40 r); the zero root of degree one is left out.

The intervals are proposals. Lean checks every sign condition that makes them certificates
(chainCheck, azimuthalCheck, meridionalCheck in Stokes/Ball/RootCertificate.lean) and that the
stored roots lie in their intervals (Ball/RootCertificates/Stored.lean).
"""

import argparse
import json
from pathlib import Path

import mpmath as mp

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "lakefile.lean").is_file())
BALL = ROOT / "NavierStokes/Nonuniqueness/Ball"
FB = 40
CUT = 100 << FB
mp.mp.dps = 40


def stored_rows():
    grid = json.loads((BALL / "Data/BesselZeros/grid.json").read_text())
    assert grid["precision"] == 96
    tables = {}
    for key, rows, cols in (("Y_zeros", 96, 32), ("Z_zeros", 95, 31)):
        values = [int(v) for v in grid[key]]
        tables[key] = []
        for i in range(rows):
            row = values[i * cols:(i + 1) * cols]
            count = cols
            while count > 0 and row[count - 1] == 0:
                count -= 1
            tables[key].append(row[:count])
    return tables


def bessel_zero_enclosures():
    table = {0: []}
    for k in range(1, 32):
        z = k * mp.pi
        table[0].append((int(mp.floor(z * 2 ** FB)) - 16, int(mp.ceil(z * 2 ** FB)) + 16))
    for l in range(1, 100):
        table[l] = []
        k = 1
        while True:
            z = mp.besseljzero(l + mp.mpf(1) / 2, k)
            if z >= 100:
                break
            c = int(mp.nint(z * 2 ** FB))
            table[l].append((c - 16, c + 16))
            k += 1
    return table


def root_enclosures(rows, skip_first_zero):
    table = {}
    for i, row in enumerate(rows):
        entries = []
        for j, v in enumerate(row):
            if skip_first_zero and i == 0 and j == 0:
                assert v == 0
                continue
            c = v >> (96 - FB)
            entries.append((c - 16, c + 17))
        table[i + 1] = entries
    return table


def lean_list(entries, indent):
    if not entries:
        return indent + "[]"
    items = [f"({a}, {b})" for a, b in entries]
    lines, line = [], indent + "["
    for idx, item in enumerate(items):
        piece = item + ("," if idx + 1 < len(items) else "]")
        if len(line) + len(piece) + 1 > 100:
            lines.append(line.rstrip())
            line = indent + " " + piece
        else:
            line = line + ("" if line.endswith("[") else " ") + piece
    lines.append(line)
    return "\n".join(lines)


def lean_table(name, doc, table, top):
    out = [f"/-- {doc} -/", f"def {name} : ℕ → List (ℕ × ℕ)"]
    for l in range(0, top + 1):
        if l not in table:
            continue
        out.append(f"  | {l} =>")
        out.append(lean_list(table[l], "    "))
    out.append("  | _ => []")
    return "\n".join(out)


HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import Mathlib.Data.List.Basic

/-!
# Enclosures of the Bessel zeros and of the ball roots below `100`

Entries `(a, b)` stand for the open intervals `(a / 2 ^ 40, b / 2 ^ 40)`. The tables are written
by `Computation/BallRoots/root_enclosures.py`:

* `besselZeroEnclosures l`: the zeros of `j_l` below `100` for `l ≤ 99` (none for `l ≥ 91`),
  in intervals of width `32 / 2 ^ 40 = 2 ^ (-35)`; for `l = 0` the zeros `k π`, `k = 1, …, 31`,
  in intervals of width `33 / 2 ^ 40`;
* `meridionalRootEnclosures l`, `azimuthalRootEnclosures l`: intervals of width `33 / 2 ^ 40`
  around the stored roots of `bessel_zeros.mat` of degree `l`, the positive roots of
  the meridional and azimuthal boundary equations below `100` (the zero root of `e_z` is not
  listed).

The intervals are proposals; the certificate modules check the conditions that make them
enclosures.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", default=str(BALL / "RootEnclosureData.lean"))
    args = parser.parse_args()
    rows = stored_rows()
    jz = bessel_zero_enclosures()
    ytab = root_enclosures(rows["Y_zeros"], True)
    ztab = root_enclosures(rows["Z_zeros"], False)
    parts = [HEADER]
    parts.append(lean_table("besselZeroEnclosures",
                            "Enclosures of the zeros of `j_l` below `100`.", jz, 99))
    parts.append("")
    parts.append(lean_table("meridionalRootEnclosures",
                            "Enclosures of the positive meridional roots of degree `l` below "
                            "`100`.", ytab, 96))
    parts.append("")
    parts.append(lean_table("azimuthalRootEnclosures",
                            "Enclosures of the azimuthal roots of degree `l` below `100`.",
                            ztab, 95))
    parts.append("")
    parts.append("end NavierStokes.Nonuniqueness.Ball")
    Path(args.output).write_text("\n".join(parts) + "\n")
    print("zeros", sum(len(v) for v in jz.values()), "Y", sum(len(v) for v in ytab.values()),
          "Z", sum(len(v) for v in ztab.values()))


if __name__ == "__main__":
    main()
