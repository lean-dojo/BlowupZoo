#!/usr/bin/env python3
"""Two-sided bounds for K7 of the Leray-projected residuals of the even fields (float64, untrusted).

Lemma 3 pairs the residuals r_j only with solenoidal fields, so only their Leray
projections P r_j enter K7, and for every pressure p and every subspace W of
solenoidal fields

    |Pi_W r| <= |P r| <= |r - grad p|,

with equality in the limits of complete bases.  The swirl component of P r equals that
of r, because gradients of axisymmetric pressures have no swirl component.  For the 19
residuals with the stored pressures the script computes the operator form
K7 = lambda_max(G_q^(1/2) G G_q^(1/2))^(1/2) of

* upper bounds: G = swirl Gram + Gram of the meridional residual after the L2-optimal
  pressure correction in the basis cos((2k-1) beta) cos((2l-2) theta), k <= kp, l <= lp;
* lower bounds: G = swirl Gram + Gram of the L2 projection of the meridional residual
  onto the solenoidal fields of boundary set 3 with m0 x m1 radial coefficients (the
  polar coefficients given by the source's divergence-free map).

It also checks that these solenoidal fields and the published phi_j are orthogonal to
the pressure gradients in the quadrature, which is what makes the lower bounds valid.

Each --grid gives one record; every basis is evaluated on every grid.

Usage: projected-residual.py DATA_DIR G_Q_NPY OUT_JSON --grid n_in n_out n_theta [--grid ...]
       [--pressure kp lp ...] [--solenoidal m0 m1 ...]
"""

import argparse
import json
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import closure_fields as cf  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("data")
    ap.add_argument("gq")
    ap.add_argument("out")
    ap.add_argument("--grid", type=int, nargs=3, action="append", required=True)
    ap.add_argument("--pressure", type=int, nargs=2, action="append", default=[])
    ap.add_argument("--solenoidal", type=int, nargs=2, action="append", default=[])
    args = ap.parse_args()
    data = Path(args.data)
    t0 = time.time()
    Gq = np.load(args.gq)
    w, Vv = np.linalg.eigh(Gq)
    half = Vv @ np.diag(np.sqrt(np.clip(w, 0, None))) @ Vv.T

    def k7(G):
        return float(np.sqrt(np.linalg.eigvalsh(half @ G @ half)[-1]))

    U = cf.load_profile(str(data / "UP.mat"))
    phis = [cf.load_phi_even(str(data / f"phi_even/UP_phi_{j}.mat")) for j in range(19)]
    _, V = cf.load_eig(str(data / "eig.mat"))["even"]
    basis = cf.BallBasis(str(data / "bessel_zeros.mat"), "even")
    Q = cf.load_Q(str(data / "approx_Q.mat"))
    out = {"source_commit": cf.SOURCE_COMMIT, "grids": []}
    for n_in, n_out, n_th in args.grid:
        out["grids"].append(grid_record(n_in, n_out, n_th, U, phis, V, basis, Q, k7, args, t0))
        Path(args.out).write_text(json.dumps(out, indent=1))
    out["time_s"] = round(time.time() - t0, 1)
    Path(args.out).write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))


def grid_record(n_in, n_out, n_th, U, phis, V, basis, Q, k7, args, t0):
    beta, wb, inner = cf.beta_split_rule(n_in, n_out)
    th, wt = cf.theta_rule(n_th)
    W2 = wb[:, None] * wt[None, :]
    q = cf.QUADRANT_FROM_CODE * cf.SCALE
    errs = cf.even_residuals(U, phis, V, basis, Q, beta, th, inner)
    print("grid", n_in, n_out, n_th, "residuals", "t", round(time.time() - t0, 1), flush=True)

    def gram(fields):
        G = np.zeros((len(fields), len(fields)))
        for c in range(len(fields[0])):
            A = np.stack([f[c] for f in fields], 0)
            G += np.einsum("iab,jab,ab->ij", A, A, W2, optimize=True)
        return q * G

    def norm(f):
        return float(np.sqrt(q * sum(np.sum(W2 * x * x) for x in f)))

    G_swirl = gram([[e[2]] for e in errs])
    G_all = G_swirl + gram([[e[0], e[1]] for e in errs])
    out = {"grid": [n_in, n_out, n_th], "K7_stored_pressure": k7(G_all),
           "K7_swirl": k7(G_swirl), "trace_stored_pressure": float(np.trace(G_all)),
           "trace_swirl": float(np.trace(G_swirl)), "pressure_fits": [], "solenoidal_projections": []}
    largest = None
    for kp, lp in args.pressure:
        Fr, Fi, Ta, Td = cf.pressure_gradient_tables(beta, th, kp, lp)
        gradient_part = cf.two_term_projector(Fr, Ta, Fi, Td, wb, wt)
        corrected = []
        for e in errs:
            g0, g1 = gradient_part(e[0], e[1])
            corrected.append([e[0] - g0, e[1] - g1])
        G_up = G_swirl + gram(corrected)
        out["pressure_fits"].append({"basis": [kp, lp], "K7_upper": k7(G_up),
                                     "trace_upper": float(np.trace(G_up))})
        if largest is None or kp * lp > largest[0]:
            largest = (kp * lp, [kp, lp], gradient_part)
        print("pressure", kp, lp, out["pressure_fits"][-1], "t", round(time.time() - t0, 1), flush=True)
        del corrected
    if largest is not None:
        # gradient content of the published (solenoidal) phi_j, relative to their norms
        rel = []
        for fld in phis:
            f = fld.weighted(beta, th)
            g0, g1 = largest[2](f[0], f[1])
            rel.append(norm([g0, g1]) / norm(f[:2]))
        out["phi_gradient_content_max"] = max(rel)
        out["orthogonality_check_pressure_basis"] = largest[1]
    for m0, m1 in args.solenoidal:
        Rb1, Ta1, Rb2, Ta2 = cf.solenoidal_tables(beta, th, m0, m1)
        solenoidal_part = cf.two_term_projector(Rb1, Ta1, Rb2, Ta2, wb, wt)
        proj = [list(solenoidal_part(e[0], e[1])) for e in errs]
        G_low = G_swirl + gram(proj)
        rec = {"basis": [m0, m1], "K7_lower": k7(G_low), "trace_lower": float(np.trace(G_low))}
        if largest is not None:
            # the projections must carry no gradient part for the lower bound to hold
            rec["gradient_content_max"] = max(
                norm(list(largest[2](p[0], p[1]))) / norm(p) for p in proj)
        out["solenoidal_projections"].append(rec)
        print("solenoidal", m0, m1, rec, "t", round(time.time() - t0, 1), flush=True)
        del proj
    return out


if __name__ == "__main__":
    main()
