#!/usr/bin/env python3
"""Positivity defect of the stored compensation matrix Q (float64, untrusted).

Q(rho, theta), rho = r/32, is the symmetric 3x3 field of approx_Q.mat.  The script
finds the minimum of lambda_min(Q) over the ball by a global mesh followed by local
refinement of the lowest local minima, records the distribution of lambda_min, the
sizes of the second derivatives that control a vertex certificate, and, for each
candidate shift delta_Q, the uniform and banded mesh sizes for which the bilinear
cell error stays below delta_Q - max(0, -lambda_min) (a Weyl transfer: lambda_min
is concave, so its value on a cell is at least the vertex minimum minus the cell
error of the matrix in operator norm).

Usage: compensation-qmin.py approx_Q.mat OUT_JSON
"""

import json
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
import closure_fields as cf  # noqa: E402


def radial_tables(rho, deriv):
    """Radial basis values (and derivatives in rho) per Q entry."""
    out = {}
    for k, (br, _) in cf.Q_BDRY.items():
        n = cf.nrow_for(300, br) * (np.pi / 2)
        X = np.outer(rho, n)
        if br[0] == "1":
            vals = [np.cos(X), -n * np.sin(X), -(n ** 2) * np.cos(X)]
        else:
            vals = [np.sin(X), n * np.cos(X), -(n ** 2) * np.sin(X)]
        out[k] = vals[deriv]
    return out


def angular_tables(th, deriv):
    out = {}
    for k, (_, bt) in cf.Q_BDRY.items():
        n = cf.nrow_for(150, bt)
        X = np.outer(th, n)
        if bt[0] == "1":
            vals = [np.cos(X), -n * np.sin(X), -(n ** 2) * np.cos(X)]
        else:
            vals = [np.sin(X), n * np.cos(X), -(n ** 2) * np.sin(X)]
        out[k] = vals[deriv]
    return out


def q_entries(Q, rho, th, dr=0, dt=0):
    R = radial_tables(rho, dr)
    T = angular_tables(th, dt)
    return {k: R[k] @ Q[k] @ T[k].T for k in Q}


def as_matrix(E):
    return np.stack([np.stack([E["A11"], E["A12"], E["A13"]], -1),
                     np.stack([E["A12"], E["A22"], E["A23"]], -1),
                     np.stack([E["A13"], E["A23"], E["A33"]], -1)], -2)


def lmin_point(Q, x):
    rho, th = float(np.clip(x[0], 0, 1)), float(np.clip(x[1], 0, np.pi / 2))
    M = as_matrix(q_entries(Q, np.array([rho]), np.array([th])))[0, 0]
    return float(np.linalg.eigvalsh(M)[0])


def main():
    Q = cf.load_Q(sys.argv[1])
    out = {}
    nr, nt = 2049, 1025
    rho = np.linspace(0, 1, nr)
    th = np.linspace(0, np.pi / 2, nt)
    M = as_matrix(q_entries(Q, rho, th))
    w = np.linalg.eigvalsh(M)
    lmin, lmax = w[..., 0], w[..., -1]
    i = np.unravel_index(np.argmin(lmin), lmin.shape)
    out["mesh"] = [nr, nt]
    out["mesh_min_lambda_min"] = float(lmin[i])
    out["mesh_argmin"] = [float(rho[i[0]]), float(th[i[1]])]
    out["mesh_max_lambda_max"] = float(lmax.max())
    vol = (rho[:, None] ** 2) * np.sin(th)[None, :]
    dist = {}
    for t in (-3e-5, -1e-5, 0.0, 1e-5, 1e-4, 1e-3, 1e-2):
        sel = lmin < t
        dist[f"{t:g}"] = {"mesh_fraction": float(sel.mean()),
                          "volume_fraction": float(vol[sel].sum() / vol.sum())}
    out["lambda_min_distribution"] = dist
    # local refinement from the 40 lowest mesh local minima
    from scipy.ndimage import minimum_filter
    loc = (lmin == minimum_filter(lmin, size=5)) & (lmin < 0)
    cand = np.argwhere(loc)
    order = np.argsort(lmin[loc])
    refined = []
    for idx in cand[order[:40]]:
        x0 = [rho[idx[0]], th[idx[1]]]
        r = minimize(lambda x: lmin_point(Q, x), x0, method="Nelder-Mead",
                     options={"xatol": 1e-7, "fatol": 1e-12, "maxiter": 400})
        refined.append((float(r.fun), float(np.clip(r.x[0], 0, 1)), float(np.clip(r.x[1], 0, np.pi / 2)),
                        float(lmin[tuple(idx)])))
    refined.sort()
    out["local_minima_refined"] = refined[:12]
    out["refined_min_lambda_min"] = refined[0][0] if refined else float(lmin[i])
    neg = lmin < 0
    ri, ti = np.nonzero(neg)
    out["negative_set_rho_range"] = [float(rho[ri].min()), float(rho[ri].max())]
    out["negative_set_theta_range"] = [float(th[ti].min()), float(th[ti].max())]
    # boundary layer: Q vanishes linearly at rho = 1
    rb = 1 - np.logspace(-6, -1, 11)
    wb = np.linalg.eigvalsh(as_matrix(q_entries(Q, rb, th)))
    out["boundary_layer"] = [{"one_minus_rho": float(1 - r),
                              "min_lambda_min_over": float(wb[k, :, 0].min() / (1 - r)),
                              "max_lambda_max_over": float(wb[k, :, -1].max() / (1 - r))}
                             for k, r in enumerate(rb)]
    # second derivatives (operator norm bounded by Frobenius) on a coarser mesh, by rho bands
    rho2 = np.linspace(0, 1, 1025)
    th2 = np.linspace(0, np.pi / 2, 513)
    Drr = as_matrix(q_entries(Q, rho2, th2, dr=2))
    Dtt = as_matrix(q_entries(Q, rho2, th2, dt=2))
    frr = np.sqrt((Drr ** 2).sum((-1, -2)))
    ftt = np.sqrt((Dtt ** 2).sum((-1, -2)))
    bands = [(0.0, 0.25), (0.25, 0.5), (0.5, 0.67), (0.67, 0.8), (0.8, 0.9), (0.9, 1.0)]
    lmin2 = np.linalg.eigvalsh(as_matrix(q_entries(Q, rho2, th2)))[..., 0]
    band_rec = []
    for a, b in bands:
        sel = (rho2 >= a) & (rho2 <= b)
        band_rec.append({"rho_band": [a, b],
                         "max_frob_d2_rho": float(frr[sel].max()),
                         "max_frob_d2_theta": float(ftt[sel].max()),
                         "min_lambda_min": float(lmin2[sel].min())})
    out["second_derivative_bands"] = band_rec
    out["second_derivative_global"] = {"rho": float(frr.max()), "theta": float(ftt.max())}
    # mesh cost per shift: cell error (h_r^2 Drr + h_t^2 Dtt)/8 below delta - defect,
    # with the defect max(0, -lambda_min) of the band (inflated by 10 percent)
    plans = []
    for dq in (5e-5, 1e-4, 2e-4, 5e-4, 1e-3, 1.3e-3, 2e-3):
        total = 0.0
        ok = True
        rows = []
        for rec in band_rec:
            defect = max(0.0, -rec["min_lambda_min"]) * 1.1
            budget = dq - defect
            if budget <= 0:
                ok = False
                break
            # split the budget equally between the two directions
            hr = np.sqrt(8 * budget / 2 / max(rec["max_frob_d2_rho"], 1e-30))
            ht = np.sqrt(8 * budget / 2 / max(rec["max_frob_d2_theta"], 1e-30))
            width = rec["rho_band"][1] - rec["rho_band"][0]
            nrows = int(np.ceil(width / hr))
            ncols = int(np.ceil((np.pi / 2) / ht))
            rows.append([nrows, ncols])
            total += nrows * ncols
        plans.append({"delta_Q": dq, "feasible": ok, "band_meshes": rows, "vertices": total})
    out["mesh_plans"] = plans
    Path(sys.argv[2]).write_text(json.dumps(out, indent=1))
    print(json.dumps({k: out[k] for k in ("mesh_min_lambda_min", "mesh_argmin", "refined_min_lambda_min",
                                          "mesh_max_lambda_max", "second_derivative_global")}))
    for p in plans:
        print(p)


if __name__ == "__main__":
    main()
