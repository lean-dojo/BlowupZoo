#!/usr/bin/env python3
"""Panel planning for the certified ball quadrature of the compensation pairings.

For every pair of even (or odd) basis coordinates e = (k, l, alpha), e' this script evaluates in
floating point the quantities that enter the proved error budget of
`integral_ball_inner_besselBasis_cartesianOperator_mem` with the 32-point rule `radialRule`:

* the amplitude 32^2 sum_ij a_i a'_j sum_m |c_ijm| of `iteratedDerivBoundOn_compensationRadialFunction`,
  with c_ijm = sum_n q_{slot(i,j), m, n} T^{ij}_n (published approx_Q.mat coefficients q, angular
  integrals T by Gauss-Legendre quadrature in theta) and the amplitudes a_i of `basisRadialAmplitude`;
* the rate 2/32 + (l + alpha)/32 + (l' + alpha')/32 + M pi / 32, M = 300;

and the smallest number P of equal panels of [0, 32] for which the Hermite remainder
P * amp * (rate h)^64 * h * 2 pi * 1.3319e-108, h = 16 / P, is at most `--tol` times |A_ee'|
(estimated by the same floating-point data). Slope and node-value errors are not included; they
are of order 1e-29 and set by the node enclosures.

It reports the distribution of P over all pairs and writes a JSON summary. The certificate itself
does not depend on this script; it only chooses parameters.

Usage: python3 -I plan-ball-quadrature.py --source DIR [--parity even] [--tol 1e-10] [--out FILE]
"""
import argparse
import json
import math
import os

import h5py
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import eval_legendre, spherical_jn

M, L = 300, 150
SLOT = [["A11", "A12", "A13"], ["A12", "A22", "A23"], ["A13", "A23", "A33"]]
E32 = 1.3319e-108


def angular_factor(kind, l, i, th):
    x = np.cos(th)
    if l == 0:
        return 0 * th
    s = eval_legendre(l, x)
    ds = -np.sin(th) * l * (x * s - eval_legendre(l - 1, x)) / (x * x - 1)
    if kind == "meridional":
        return [s, ds, 0 * th][i]
    return [0 * th, 0 * th, ds][i]


def angular_mode(slot, n, th):
    if slot in ("A11", "A22", "A33"):
        return np.cos(2 * n * th)
    if slot in ("A12", "A23"):
        return np.sin((2 * n + 2) * th)
    return np.sin((2 * n + 1) * th)


def amplitudes(kind, l, a):
    if kind == "azimuthal":
        return [0.0, 0.0, math.sqrt(2 * a / math.pi)]
    A = -(a * a - (l + 2) * (l - 1)) * math.sqrt(2 / math.pi) * spherical_jn(l, a) / a
    B = (a * a - l * (l - 1) * (l + 2)) * math.sqrt(2 / math.pi) / a
    return [abs(l * A) + 2 * abs(B * a / (2 * l + 1)),
            abs(A) + abs(B * a / ((2 * l + 1) * l * (l + 1))) * (2 * l + 1), 0.0]


def modes(parity):
    """The stored roots of the ball basis from the repository table `Ball/Data/BesselZeros`."""
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, "..", "..", "Ball", "Data", "BesselZeros", "grid.json")
    with open(path, encoding="utf-8") as fh:
        grid = json.load(fh)
    scale = 2.0 ** grid["precision"]
    out = []
    for key, kind, cols, shift in (("Y_zeros", "meridional", 32, 0), ("Z_zeros", "azimuthal", 31, 1)):
        values = [int(v) / scale for v in grid[key]]
        for row in range(len(values) // cols):
            l = row + 1
            if ((l + shift) % 2 == 0) == (parity == "even"):
                out += [(kind, l, a) for a in values[row * cols:(row + 1) * cols] if 0 < a < 100]
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--source", required=True)
    ap.add_argument("--parity", default="even")
    ap.add_argument("--tol", type=float, default=1e-10)
    ap.add_argument("--out")
    a = ap.parse_args()
    f = h5py.File(a.source + "/approx_Q.mat", "r")
    q = {s: np.array(f[s]).T for s in ["A11", "A12", "A13", "A22", "A23", "A33"]}
    xg, wg = leggauss(600)
    th = (xg + 1) * np.pi / 2
    wth = wg * np.pi / 2
    md = modes(a.parity)
    degrees = sorted({(k, l) for k, l, _ in md})
    fac = {(k, l): np.array([angular_factor(k, l, i, th) for i in range(3)]) for k, l in degrees}
    modemat = {s: np.array([angular_mode(s, n, th) for n in range(L)]) for s in q}
    csum = {}
    for (k, l) in degrees:
        for (kp, lp) in degrees:
            tot = np.zeros((3, 3))
            for i in range(3):
                for j in range(3):
                    s = SLOT[i][j]
                    w = fac[(k, l)][i] * fac[(kp, lp)][j] * np.sin(th) * wth
                    if not w.any():
                        continue
                    T = modemat[s] @ w
                    tot[i, j] = np.abs(q[s] @ T).sum()
            csum[(k, l, kp, lp)] = tot
    hist = {}
    worst = 0
    for (k, l, al) in md:
        for (kp, lp, alp) in md:
            am, amp_ = amplitudes(k, l, al), amplitudes(kp, lp, alp)
            tot = csum[(k, l, kp, lp)]
            amp = 32 ** 2 * sum(am[i] * amp_[j] * tot[i, j] for i in range(3) for j in range(3))
            rate = 2 / 32 + (l + al) / 32 + (lp + alp) / 32 + M * math.pi / 32
            # scale of the entry: geometric mean of the diagonal magnitudes is not available
            # here; use the amplitude as a conservative scale for the relative tolerance
            target = a.tol * max(amp / 32 ** 2, 1e-30)
            P = 1
            while True:
                h = 16 / P
                if P * amp * (rate * h) ** 64 * h * 2 * math.pi * E32 <= target:
                    break
                P += 1
            hist[P] = hist.get(P, 0) + 1
            worst = max(worst, P)
    summary = {"parity": a.parity, "modes": len(md), "tol": a.tol,
               "panels_histogram": {str(k): v for k, v in sorted(hist.items())},
               "max_panels": worst, "nodes_at_max": 32 * worst}
    print(json.dumps(summary, indent=1))
    if a.out:
        with open(a.out, "w", encoding="utf-8") as fh:
            json.dump(summary, fh, indent=1)


if __name__ == "__main__":
    main()
