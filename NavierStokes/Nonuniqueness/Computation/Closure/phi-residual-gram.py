#!/usr/bin/env python3
"""Residual Gram of the published even finite-rank fields (float64, untrusted).

For the 19 fields phi_j of phi_even/ and the eigenvectors psi_j of eig.mat the
script evaluates, in the source weighting, the residual

    err_j = U.grad phi_j + phi_j.grad U + rhs_j - lin(phi_j),   rhs_j = Q psi_j,

on the split rule (Gauss in beta on [0, beta*] and [beta*, pi/2], with
beta* = arctan(32/22) the edge of the support of Q, and the exact rule in theta).
It reports the Gram matrices G_r = <err_i, err_j>, G_q = <rhs_i, rhs_j>/(l_i l_j),
G_phi = <phi_i, phi_j> and the interaction sum sum_ij |phi_i.grad phi_j|^2, converted
to the quadrant convention (Euclidean / 4 pi, the normalization of eig.mat), and
the invariant residual constant K7 in its trace and operator forms.  It also writes,
next to OUT_JSON, the ball Gram G_q_even.npy of q_j = Q psi_j / lambda_j (quadrant
convention) on the last grid, which the later scripts read.

Usage: phi-residual-gram.py DATA_DIR OUT_JSON [--grid n_in n_out n_theta ...] [--plus-only]
"""

import argparse
import json
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import closure_fields as cf  # noqa: E402


def code_gram(fields_a, fields_b, wb, wt):
    """Source pairing matrix: 22 * sum over components of the quadrature."""
    na, nb = len(fields_a), len(fields_b)
    G = np.zeros((na, nb))
    for c in range(3):
        A = np.stack([f[c] for f in fields_a], 0)  # (na, nbeta, ntheta)
        B = np.stack([f[c] for f in fields_b], 0)
        Aw = A * wb[None, :, None] * wt[None, None, :]
        G += np.einsum("iab,jab->ij", Aw, B, optimize=True)
    return cf.SCALE * G


def phi_norms_exact(data, phis):
    """Full-quadrant L2 norms of phi_j by the exact rule, for two readings of the files."""
    n0, n1 = 1300, 700
    b = np.arange(n0 + 1) * (np.pi / 2 / n0)
    wb = np.full(n0 + 1, np.pi / 2 / n0)
    wb[[0, -1]] /= 2
    t, wt = cf.theta_rule(n1)
    notebook, stored = [], []
    for fld in phis:
        w = fld.weighted(b, t)
        notebook.append(cf.SCALE * sum(float(wb @ (x * x) @ wt) for x in w))
        # stored polar coefficients and the conversion matrices saved in the file
        e1 = (cf.trig(fld.m0, b, "Tan", "00") @ fld.coef["u1"] @ fld.file_conv["u1"]) @ \
            cf.trig(fld.file_conv["u1"].shape[1], t, "I", "11").T
        e2 = (cf.trig(fld.m0 + 1, b, "Tan", "00") @ fld.u2_stored @ fld.file_conv["u2"]) @ \
            cf.trig(fld.file_conv["u2"].shape[1], t, "I", "00").T
        e3 = (cf.trig(fld.m0, b, "Tan", "00") @ fld.coef["u3"]) @ cf.trig(fld.m1, t, "I", "01").T
        stored.append(cf.SCALE * sum(float(wb @ (x * x) @ wt) for x in (e1, e2, e3)))
    return np.array(notebook), np.array(stored)


def run_grid(n_in, n_out, n_theta, U, phis, lam, V, basis, Q, sign):
    beta, wb, inner = cf.beta_split_rule(n_in, n_out)
    th, wt = cf.theta_rule(n_theta)
    SU = U.series(beta, th)
    GU = U.gradient(beta, th, weighted=True)
    # rhs_j = Q psi_j times tan(beta)/cos(beta) on beta < beta*
    bi = beta[inner]
    rho = cf.SCALE * np.tan(bi) / cf.R_BALL
    Psi = basis.combine(rho, th, V)
    Qv = cf.eval_Q(Q, rho, th)
    QPsi = cf.apply_Q(Qv, Psi)
    wgt = (np.tan(bi) / np.cos(bi))[:, None, None]
    m = V.shape[1]
    rhs = []
    for j in range(m):
        full = [np.zeros((len(beta), len(th))) for _ in range(3)]
        for c in range(3):
            full[c][inner, :] = (QPsi[c][:, :, j] * wgt[:, :, 0])
        rhs.append(full)
    errs, series = [], []
    for j, fld in enumerate(phis):
        Sphi = fld.series(beta, th)
        Gphi = fld.gradient(beta, th, weighted=True)
        lin = fld.linear(beta, th)
        conv = [a + b for a, b in zip(cf.transport(SU, Gphi), cf.transport(Sphi, GU))]
        errs.append([conv[c] + sign * rhs[j][c] - lin[c] for c in range(3)])
        series.append(Sphi)
    G_r = code_gram(errs, errs, wb, wt)
    G_rhs = code_gram(rhs, rhs, wb, wt) / np.outer(lam, lam)
    weighted = [fld.weighted(beta, th) for fld in phis]
    G_phi = code_gram(weighted, weighted, wb, wt)
    # interaction sum_ij |phi_i . grad phi_j|^2 (source weighting)
    inter = np.zeros((m, m))
    for j, fld in enumerate(phis):
        Gphi = fld.gradient(beta, th, weighted=True)
        for i in range(m):
            t3 = cf.transport(series[i], Gphi)
            inter[i, j] = cf.SCALE * sum(float(wb @ (x * x) @ wt) for x in t3)
    # residual split: inner and outer contributions to the trace
    G_r_in = code_gram([[e[c][inner] for c in range(3)] for e in errs],
                       [[e[c][inner] for c in range(3)] for e in errs], wb[inner], wt)
    return {"G_r": G_r, "G_r_inner": G_r_in, "G_rhs": G_rhs, "G_phi": G_phi, "inter": inter}


def invariants(res, G_ball):
    q = cf.QUADRANT_FROM_CODE
    Gr = q * res["G_r"]
    Gq_grid = q * res["G_rhs"]
    w, Vv = np.linalg.eigh(G_ball)
    half = Vv @ np.diag(np.sqrt(np.clip(w, 0, None))) @ Vv.T
    K7_op = float(np.sqrt(np.linalg.eigvalsh(half @ Gr @ half)[-1]))
    K7_tr = float(np.sqrt(np.sum(G_ball * Gr)))
    Gphi = q * res["G_phi"]
    GU_map = float(np.sqrt(np.linalg.eigvalsh(half @ Gphi @ half)[-1]))
    return {
        "K7_trace_quadrant": K7_tr,
        "K7_operator_quadrant": K7_op,
        "notebook_K7_from_trace": float(np.sqrt(np.sum(res["G_rhs"] * res["G_r"]))),
        "trace_G_r_code": float(np.trace(res["G_r"])),
        "trace_G_r_inner_code": float(np.trace(res["G_r_inner"])),
        "residual_norms_quadrant": [float(np.sqrt(x)) for x in np.diag(Gr)],
        "G_q_grid_lmax_quadrant": float(np.linalg.eigvalsh(Gq_grid)[-1]),
        "G_q_grid_vs_ball_maxrel": float(np.max(np.abs(Gq_grid - G_ball)) / np.max(np.abs(G_ball))),
        "G_phi_trace_quadrant": float(np.trace(Gphi)),
        "G_phi_lmax_quadrant": float(np.linalg.eigvalsh(Gphi)[-1]),
        "finite_rank_map_norm": GU_map,
        "interaction_sqrt_sum_code": float(np.sqrt(np.sum(res["inter"]))),
        "interaction_sqrt_sum_quadrant": float(np.sqrt(np.sum(res["inter"]) * q)),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("data")
    ap.add_argument("out")
    ap.add_argument("--grid", type=int, nargs=3, action="append")
    ap.add_argument("--gball", default=None, help="npy file of the ball Gram G_q (quadrant)")
    ap.add_argument("--plus-only", action="store_true", help="skip the opposite-sign control")
    args = ap.parse_args()
    grids = args.grid or [[900, 500, 640], [1400, 800, 800]]
    data = Path(args.data)
    t0 = time.time()
    U = cf.load_profile(str(data / "UP.mat"))
    m_even = len(cf.load_eig(str(data / "eig.mat"))["even"][0])
    phis = [cf.load_phi_even(str(data / f"phi_even/UP_phi_{j}.mat")) for j in range(m_even)]
    eig = cf.load_eig(str(data / "eig.mat"))
    lam, V = eig["even"]
    basis = cf.BallBasis(str(data / "bessel_zeros.mat"), "even")
    Q = cf.load_Q(str(data / "approx_Q.mat"))
    out = {"source_commit": cf.SOURCE_COMMIT,
           "profile_u2_overwrite_change": U.u2_overwrite_change,
           "phi_u2_overwrite_change": [f.u2_overwrite_change for f in phis],
           "phi_file_conv_u1_maxdiff": [float(np.max(np.abs(f.file_conv["u1"] - f.conv["u1"])))
                                         for f in phis],
           "phi_file_conv_u2_maxdiff": [float(np.max(np.abs(f.file_conv["u2"] - f.conv["u2"])))
                                         for f in phis]}
    nb, st = phi_norms_exact(data, phis)
    out["phi_norm_code_notebook_reading"] = float(np.sqrt(nb.sum()))
    out["phi_norm_code_stored_reading"] = float(np.sqrt(st.sum()))
    out["phi_norms_code_notebook_reading"] = [float(np.sqrt(x)) for x in nb]
    out["phi_norms_code_stored_reading"] = [float(np.sqrt(x)) for x in st]
    print("phi norms", out["phi_norm_code_notebook_reading"], out["phi_norm_code_stored_reading"],
          "t", round(time.time() - t0, 1), flush=True)
    G_ball = np.load(args.gball) if args.gball else None
    out["grids"] = []
    for n_in, n_out, n_th in grids:
        rec = {"grid": [n_in, n_out, n_th]}
        signs = ((1.0, "plus_rhs"),) if args.plus_only else ((1.0, "plus_rhs"), (-1.0, "minus_rhs"))
        for sign, name in signs:
            res = run_grid(n_in, n_out, n_th, U, phis, lam, V, basis, Q, sign)
            if G_ball is None:
                G_ball = cf.QUADRANT_FROM_CODE * res["G_rhs"]
            G_q_last = cf.QUADRANT_FROM_CODE * res["G_rhs"]
            rec[name] = invariants(res, G_ball)
            rec[name + "_matrices"] = {k: res[k].tolist() for k in ("G_r", "G_rhs", "G_phi", "inter")}
            print(n_in, n_out, n_th, name, json.dumps({k: v for k, v in rec[name].items()
                                                         if not isinstance(v, list)}),
                  "t", round(time.time() - t0, 1), flush=True)
        out["grids"].append(rec)
    np.save(str(Path(args.out).parent / "G_q_even.npy"), G_q_last)
    Path(args.out).write_text(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
