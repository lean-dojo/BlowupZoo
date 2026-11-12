#!/usr/bin/env python3
"""Propose rational tail enclosures. Lean checks every proposed endpoint.

Floating arithmetic (NumPy) chooses integer endpoints on a 10^-6 grid for the last cells of the
right collar, and the script writes ../ReserveCells/Right/Data.lean, whose tail checks establish
the actual enclosures. It needs reserve_cells.py, explore_reserve.py and generate_products.py,
which it imports. Run `python3 generate_right_collar.py`.
"""

import argparse
import json
from pathlib import Path

from generated_source import generated_source

import numpy as np

import reserve_cells as diagnostic
from generate_products import OWNED, SLOPE_CANDIDATES


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--convolution-dir", type=Path, default=OWNED / "Convolution",
                        help="checked product directory (default: ../Convolution)")
    parser.add_argument("--slope-candidates", type=Path, default=SLOPE_CANDIDATES,
                        help="exact value/slope JSON proposals (default: SlopeResidual/candidates.json)")
    parser.add_argument("--output", type=Path, default=OWNED / "ReserveCells/Right/Data.lean",
                        help="Lean output file (default: ../ReserveCells/Right/Data.lean)")
    parser.add_argument("--diagnostic-output", type=Path,
                        help="optional JSON destination for floating diagnostics")
    args = parser.parse_args()
    cells = diagnostic.load_cell_inputs(args.convolution_dir, args.slope_candidates)
    x, p, q, v = [cells[name][:, 7936:].copy() for name in ("x", "p", "q", "first")]
    v[:, -1] = [-154 / 125, -121 / 100]
    scale = 10**6

    def tails(a):
        lower = np.floor(np.minimum.accumulate(a[0, ::-1])[::-1] * scale).astype(int) - 1
        upper = np.ceil(np.maximum.accumulate(a[1, ::-1])[::-1] * scale).astype(int) + 1
        return lower, upper

    pl, ph = tails(p)
    vl, vh = tails(v)
    pt, vt = np.array([pl, ph]) / scale, np.array([vl, vh]) / scale
    add, sub, mul, power = diagnostic.add, diagnostic.sub, diagnostic.mul, diagnostic.power

    def c(n):
        return np.full((2, 64), n)

    def div(a, b):
        assert np.all(b[0] > 0), b[0].min()
        return mul(a, np.array([1 / b[1], 1 / b[0]]))

    t = sub(x, c(10))
    n = add(sub(c(100), mul(c(1 / 2), power(x, 2))), mul(c(3 / 1000), power(x, 4)))
    nx = add(-x[::-1], mul(c(3 / 250), power(x, 3)))
    factor = sub(pt, mul(c(1 / 3), p))
    factor_prime = sub(mul(c(2 / 3), p), mul(mul(c(1 / 3), t), q))
    w = div(n, mul(mul(power(x, 3), add(x, c(10))), factor))
    logarithm = sub(sub(sub(div(mul(t, nx), n), div(mul(c(3), t), x)),
        div(mul(c(2), x), add(x, c(10)))), div(factor_prime, factor))
    norm = c(-0.6991371104683728)
    damping = add(mul(c(3 / 2), add(norm, v)),
        mul(mul(c(1 / 2), add(norm, vt)), logarithm))
    kernel = add(add(div(mul(c(1 / 6), power(t, 2)), power(x, 4)), c(7 / 1250)),
        div(mul(c(7 / 1250), power(t, 2)), power(add(x, c(10)), 2)))
    interaction = add(div(kernel, w),
        mul(mul(mul(c(625 / 126), power(t, 2)), power(p, 2)), w))
    reserve = sub(sub(-damping[::-1], interaction), c(3 / 10))
    output = {
        "status": "FLOATING DIAGNOSTIC ONLY; EXACT TAIL AND RESERVE CHECKS ARE IN LEAN",
        "minimum_lower_reserve": float(reserve[0].min()),
        "last_cell_reserve": reserve[:, -1].tolist(),
        "lower_reserve": reserve[0].tolist(),
    }
    if args.diagnostic_output is not None:
        args.diagnostic_output.write_text(json.dumps(output, indent=2) + "\n")
    assert np.all(reserve[0] > 0), output
    arrays = {}
    for name, values in [("profileLower", pl), ("profileUpper", ph),
                         ("velocityLower", vl), ("velocityUpper", vh)]:
        arrays[name] = "#[\n  " + ",\n  ".join(
            ", ".join(map(str, values[i:i + 8])) for i in range(0, 64, 8)) + "]"
    text = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Inputs
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.EndpointCell

/-!
# Proposed tail enclosures on the last sixty-four cells

The integer endpoints use a common denominator of one million. The tail
checker compares them with every exact closed-cell derivative enclosure
between the selected cell and ten. These arrays alone assert no bound.
-/

@[expose] public section

open CAS.Continuum RationalInterval

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right

/-- The index of a paper cell in the final collar. -/
def cellIndex (j : Fin 64) : Fin 8000 := ⟨7936 + j.val, by omega⟩

"""
    for name, value in arrays.items():
        text += f"/-- Proposed integer {name} tail endpoints. -/\ndef {name} : Array ℤ := {value}\n\n"
    text += """/-- First profile derivative on the full interval from cell `j` to ten. -/
def profileTail (j : ℕ) : RationalInterval :=
  (const (profileLower[j]?.getD 0 / (1000000 : ℚ))).hull
    (const (profileUpper[j]?.getD 0 / (1000000 : ℚ)))

/-- First velocity derivative on the same full tail interval. -/
def velocityTail (j : ℕ) : RationalInterval :=
  (const (velocityLower[j]?.getD 0 / (1000000 : ℚ))).hull
    (const (velocityUpper[j]?.getD 0 / (1000000 : ℚ)))

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right
"""
    text = generated_source(text, __file__)
    target = args.output
    target.parent.mkdir(parents=True, exist_ok=True)
    if not target.exists() or target.read_text() != text:
        target.write_text(text)
    print(json.dumps({k: v for k, v in output.items() if k != "lower_reserve"}, indent=2))


if __name__ == "__main__":
    main()
