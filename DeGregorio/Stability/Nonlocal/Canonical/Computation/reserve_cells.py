#!/usr/bin/env python3
"""Load cell enclosures for tail proposals and optionally diagnose interval dependency loss.

generate_right_collar.py imports the cell enclosures from here. Run on its own,
`python3 reserve_cells.py --cutoff-polynomial` prints the floating diagnostics.
"""

from pathlib import Path
import json
import argparse

import numpy as np

from explore_reserve import product_values
from generate_products import OWNED, SLOPE_CANDIDATES, slope_arrays, slope_parameters


def add(a, b):
    return a + b


def neg(a):
    return -a[::-1]


def sub(a, b):
    return add(a, neg(b))


def mul(a, b):
    v = np.array([a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]])
    return np.array([v.min(axis=0), v.max(axis=0)])


def const(x):
    x = np.broadcast_to(x, (8000,))
    return np.array([x, x])


def div(a, b):
    assert np.all(b[0, 1:7999] > 0), b[:, 1:7999].min()
    with np.errstate(divide="ignore", invalid="ignore"):
        return mul(a, np.array([1 / b[1], 1 / b[0]]))


def power(a, n):
    lo, hi = a**n
    if n % 2 == 0:
        lo, hi = np.minimum(lo, hi), np.maximum(lo, hi)
        lo = np.where((a[0] <= 0) & (a[1] >= 0), 0, lo)
    return np.array([lo, hi])


def hull(a, b):
    return np.array([np.minimum(a[0], b[0]), np.maximum(a[1], b[1])])


def select_region(origin, transition, right):
    j = np.arange(8000)
    return np.where(j < 3200, origin, np.where(j >= 4800, right, transition))


def load_cell_inputs(convolution_dir=OWNED / "Convolution", slope_candidates=SLOPE_CANDIDATES):
    """Read the checked tables and form the common floating cell enclosures."""
    parameters = slope_parameters(slope_candidates)
    denominator = parameters["denominator"]
    error_budget = parameters["residualBudget"]
    sums = [
        sum(product_values(r, r, convolution_dir) for r in range(4)),
        product_values(1, 0, convolution_dir) + 2 * product_values(2, 1, convolution_dir)
        + 3 * product_values(3, 2, convolution_dir),
    ]
    sums = [v / (6400 * denominator * 2**96) for v in sums]
    j = np.arange(8000)
    u = (sums[0][15999 + j] - sums[0][15998 - j]) / np.pi
    ux = (sums[1][15999 + j] + sums[1][15998 - j]) / np.pi
    x = np.array([j / 800, (j + 1) / 800])
    first = const(ux) + np.array([-np.ones(8000), np.ones(8000)]) / 640
    velocity = const(u) + mul(first, np.array([-np.ones(8000), np.ones(8000)]) / 1600)
    # Reproduce the integer Bernstein ranges, not just midpoint jet values.
    values, slopes = slope_arrays(slope_candidates)
    f_controls, p_controls, q_controls = [], [], []
    for i in range(8000):
        a, b, da, db = values[i], values[i + 1], slopes[i], slopes[i + 1]
        e = error_budget
        f_controls.append([2400 * a, 2400 * b, 2400 * a + da - e,
            2400 * a + da + e, 2400 * b - db - e, 2400 * b - db + e])
        p_controls.append([3 * da - 3 * e, 3 * da + 3 * e,
            3 * db - 3 * e, 3 * db + 3 * e,
            7200 * (b - a) - 3 * da - 3 * db - 6 * e,
            7200 * (b - a) - 3 * da - 3 * db + 6 * e])
        q_controls.append([14400 * (b - a) - 12 * da - 6 * db - 18 * e,
            14400 * (b - a) - 12 * da - 6 * db + 18 * e,
            -14400 * (b - a) + 6 * da + 12 * db - 18 * e,
            -14400 * (b - a) + 6 * da + 12 * db + 18 * e])
    def controls(v, scale):
        v = np.array(v, dtype=np.float64) / scale
        return np.array([v.min(axis=1), v.max(axis=1)])
    f = controls(f_controls, 2400 * denominator)
    p = controls(p_controls, 3 * denominator)
    q = controls(q_controls, 3 * denominator / 800)
    return {"x": x, "f": f, "p": p, "q": q, "first": first, "velocity": velocity}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoff-polynomial", action="store_true",
                        help="use the polynomial cutoff bounds in the floating diagnostic")
    parser.add_argument("--convolution-dir", type=Path, default=OWNED / "Convolution",
                        help="checked product directory (default: ../Convolution)")
    parser.add_argument("--slope-candidates", type=Path, default=SLOPE_CANDIDATES,
                        help="exact value/slope JSON proposals (default: SlopeResidual/candidates.json)")
    parser.add_argument("--output", type=Path,
                        help="optional JSON destination; otherwise print to stdout only")
    args = parser.parse_args()
    cells = load_cell_inputs(args.convolution_dir, args.slope_candidates)
    x, f, p, q, first, velocity = [
        cells[name] for name in ("x", "f", "p", "q", "first", "velocity")
    ]
    c = const(-0.6991371104683728)
    h0 = sub(f, mul(mul(const(1 / 5), x), p))
    h1 = sub(f, mul(mul(const(1 / 3), sub(x, const(10))), p))
    h = select_region(h0, hull(h0, h1), h1)
    d0 = sub(mul(const(4 / 5), p), mul(mul(const(1 / 5), x), q))
    d1 = sub(mul(const(2 / 3), p), mul(mul(const(1 / 3), sub(x, const(10))), q))
    chi_deriv = np.array([-np.ones(8000) * 4 / 5, np.zeros(8000)])
    cutoff0 = np.array([np.zeros(8000), np.ones(8000)])
    if args.cutoff_polynomial:
        cutoff0 = np.array([
            np.maximum.reduce([np.zeros(8000), 1 - .8 * (x[1] - 4),
                .5 - .8 * np.maximum(x[1] - 5, 0)]),
            np.minimum.reduce([np.ones(8000), .8 * (6 - x[0]),
                .5 + .8 * np.maximum(5 - x[0], 0)]),
        ])
        # Clip coordinates to the transition solely for this floating diagnostic.
        xc = np.clip(x, 4, 6)
        v = mul(sub(xc, const(4)), sub(const(6), xc))
        v2, v4 = power(v, 2), power(v, 4)
        vcomp = sub(const(1), v)
        poly = add(add(mul(const(48), v4), mul(mul(const(48), vcomp), v2)),
            mul(const(16), power(vcomp, 2)))
        numerator = mul(mul(const(12), sub(const(4), mul(const(2), v))), v2)
        derivative_cap = np.minimum(.8, div(numerator, poly)[1])
        chi_deriv[0] = -derivative_cap
        a0, a1 = mul(const(1/5), x), mul(const(1/3), sub(x, const(10)))
        h = select_region(h0, sub(f, mul(add(a1, mul(cutoff0, sub(a0,a1))), p)), h1)
    hprime = select_region(d0,
        add(mul(chi_deriv, mul(sub(mul(const(1 / 3), sub(x, const(10))),
            mul(const(1 / 5), x)), p)), hull(d0, d1)), d1)
    if args.cutoff_polynomial:
        hprime = select_region(d0,
            add(mul(chi_deriv, mul(sub(a1,a0),p)),
                add(d1, mul(cutoff0, sub(d0,d1)))), d1)
    n = add(sub(const(100), mul(const(1 / 2), power(x, 2))),
        mul(const(3 / 1000), power(x, 4)))
    np_ = add(neg(x), mul(const(3 / 250), power(x, 3)))
    gap = sub(const(100), power(x, 2))
    w = div(n, mul(mul(power(x, 3), gap), neg(h)))
    lp = add(add(sub(div(np_, n), div(const(3), x)),
        div(mul(const(2), x), gap)), div(hprime, neg(h)))
    d = add(mul(const(3 / 2), add(c, first)),
        mul(mul(const(1 / 2), add(mul(c, x), velocity)), lp))
    k = add(add(div(const(1 / 6), power(x, 4)),
        div(const(7 / 1250), power(sub(x, const(10)), 2))),
        div(const(7 / 1250), power(add(x, const(10)), 2)))
    cutoff0 = select_region(const(1), cutoff0, const(0))
    cutoff1 = sub(const(1),cutoff0)
    a = add(add(div(k, w),
        div(mul(power(mul(mul(power(x, 3), p), cutoff0), 2), w), const(100 / 6))),
        div(mul(power(mul(mul(power(sub(x, const(10)), 2), p), cutoff1), 2), w),
            const(36 * 7 / 1250)))
    reserve = sub(sub(neg(d), a), const(.3))
    failed = np.where(reserve[0, 1:7999] <= 0)[0] + 1
    groups = []
    for i in failed:
        if groups and i == groups[-1][-1] + 1:
            groups[-1].append(int(i))
        else:
            groups.append([int(i)])
    result = {
        "status": "FLOATING DIAGNOSTIC ONLY; NOT CERTIFIED",
        "negative_interval_ranges": [[g[0], g[-1]] for g in groups],
        "failed_count": len(failed),
        "minimum_lower_reserve_away_from_ends": float(reserve[0, 80:7920].min()),
        "samples": {str(i): reserve[:, i].tolist() for i in [1, 20, 80, 3200, 4000,
            4799, 6000, 7920, 7960, 7980, 7990, 7998]},
    }
    if args.output is not None:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
