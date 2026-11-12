#!/usr/bin/env python3
"""Load convolution coefficients and optionally report floating midpoint diagnostics.

reserve_cells.py imports `product_values` from here, so generate_right_collar.py needs this
file. Run on its own, `python3 explore_reserve.py` prints the midpoint diagnostics.
"""

import argparse
import json
from pathlib import Path

import numpy as np

from generate_products import OWNED, SLOPE_CANDIDATES, source_arrays, slope_parameters


def product_values(s, r, convolution_dir=OWNED / "Convolution"):
    values = json.loads((convolution_dir / "Products/candidates.json").read_text())[f"pair{s}{r}"]
    values = [int(value) for value in values]
    if len(values) != 32768 or any(values[31999:]):
        raise ValueError("expected 31999 active product coefficients and zero padding")
    return np.array(values[:31999], dtype=np.float64)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--convolution-dir", type=Path, default=OWNED / "Convolution",
                        help="checked product directory (default: ../Convolution)")
    parser.add_argument("--slope-candidates", type=Path, default=SLOPE_CANDIDATES,
                        help="exact value/slope JSON proposals (default: SlopeResidual/candidates.json)")
    parser.add_argument("--output", type=Path,
                        help="optional JSON destination; otherwise print the summary only")
    args = parser.parse_args()
    source_denominator = 6400 * slope_parameters(args.slope_candidates)["denominator"]
    denominator = source_denominator * 2**96
    source = np.array(source_arrays(args.slope_candidates), dtype=np.float64) / source_denominator
    sums = [
        sum(product_values(r, r, args.convolution_dir) for r in range(4)) / denominator,
        (product_values(1, 0, args.convolution_dir)
         + 2 * product_values(2, 1, args.convolution_dir)
         + 3 * product_values(3, 2, args.convolution_dir))
        / denominator,
        (2 * product_values(2, 0, args.convolution_dir)
         + 6 * product_values(3, 1, args.convolution_dir)) / denominator,
    ]
    sums = [np.asarray(v, dtype=np.float64) for v in sums]
    j = np.arange(8000)
    x = (j + 0.5) / 800
    u = (sums[0][15999 + j] - sums[0][15998 - j]) / np.pi
    ux = (sums[1][15999 + j] + sums[1][15998 - j]) / np.pi
    f, fx, fxx = source[0], source[1], 2 * source[2]
    c = -0.6991371104683728
    chi = np.ones_like(x)
    chi[x >= 6] = 0
    chip = np.zeros_like(x)
    interior = (4 < x) & (x < 6)
    xi = x[interior]
    exponent = 1 / (xi - 4) + 1 / (xi - 6)
    chi[interior] = np.exp(-np.logaddexp(0, -exponent))
    chip[interior] = -np.exp(-np.logaddexp(np.log(2),
        np.logaddexp(exponent, -exponent))) * (1 / (xi - 4) ** 2 + 1 / (xi - 6) ** 2)
    h = chi * (f - x * fx / 5) + (1 - chi) * (f - (x - 10) * fx / 3)
    hp = (
        chip * ((x - 10) / 3 - x / 5) * fx
        + chi * (4 * fx / 5 - x * fxx / 5)
        + (1 - chi) * (2 * fx / 3 - (x - 10) * fxx / 3)
    )
    numerator = 100 - x**2 / 2 + 0.003 * x**4
    phi = -numerator / (x**3 * (100 - x**2) * h)
    log_phi = (-x + 0.012 * x**3) / numerator - 3 / x + 2 * x / (100 - x**2) - hp / h
    damping = 1.5 * (c + ux) + 0.5 * (c * x + u) * log_phi
    interaction = (
        (1 / (6 * x**4) + 0.0056 / (x - 10)**2 + 0.0056 / (x + 10)**2) / phi
        + (x**3 * fx * chi)**2 * phi / (100 / 6)
        + ((x - 10)**2 * fx * (1 - chi))**2 * phi / (36 * 0.0056)
    )
    reserve = -damping - interaction - 0.3
    g0 = -2 / (np.pi * x)
    gc = np.log((10 + x) / (10 - x)) / (10 * np.pi)
    gl = 2 * x / (np.pi * (100 - x**2))
    common = -1 / x**3 - 0.005 / x - 0.8 * x * fx * chi * phi
    right = -(2 / 3) * (x - 10) * fx * (1 - chi) * phi
    g1 = common - (0.005 * np.pi / 4) * g0
    g2 = common + right - 0.004 * np.pi * gl - (6 / 3125) * gc
    g3 = right - (0.004 * np.pi / 2 + 6 / 3125) * gl - (12 / 3125) * gc
    vectors = np.array([g0, g1, gc, g2, gl, g3])
    gram = np.einsum("ix,jx,x->ij", vectors, vectors, 1 / (reserve * phi)) / 800
    paired = gram[[1, 0, 3, 2, 5, 4], :]
    result = {
        "status": "EXPLORATORY FLOATING POINT; NOT A LEAN CERTIFICATE",
        "minimum_midpoint_reserve": float(reserve.min()),
        "minimum_midpoint_reserve_x": float(x[reserve.argmin()]),
        "maximum_midpoint_damping": float(damping.max()),
        "maximum_midpoint_interaction": float(interaction.max()),
        "maximum_midpoint_interaction_x": float(x[interaction.argmax()]),
        "paired_fourth_trace_midpoint_rule": float(np.trace(np.linalg.matrix_power(paired, 4))),
        "gram_midpoint_rule": gram.tolist(),
        "scope": "Frozen candidate at 8000 midpoints; no between-point or integration error bound.",
    }
    if args.output is not None:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "gram_midpoint_rule"}, indent=2))


if __name__ == "__main__":
    main()
