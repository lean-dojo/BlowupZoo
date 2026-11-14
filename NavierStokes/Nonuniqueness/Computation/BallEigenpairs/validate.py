#!/usr/bin/env python3
"""Validation of the ball eigenpairs of eig-besselbasis.mat (float64, untrusted).

Checks, for the stored eigenvectors of eig-besselbasis.mat (coordinates on besselBasis 32):

1. basis identity: the spherical form of besselbasis.py agrees with the Cartesian definition of
   `mode` (every stored mode, random points), and the evaluation of closure_fields, in the frame
   of the source code, is (b_r, -b_theta, -b_phi);
2. frame controls: the stored profile is divergence-free in the standard frame and
   sym(grad U) + eta1 + Q >= 0 holds with Q read in that frame (the other readings fail);
3. divergence: a fourth-order Cartesian finite-difference divergence of psi-bar_j = sum V b at
   random interior points (Cartesian form, no spherical frame), against |grad psi-bar_j|;
4. energy Gram: V^T E V with E(u, v) = (1/4 pi) int_B32 grad u : grad v + eta2 u . v by
   quadrature of the gradients (the gradient formula checked against the finite differences);
5. compensation Gram: <psi-bar_i, Q psi-bar_j> from Cartesian vectors on a meridian grid
   (Cartesian form of psi-bar, Q mapped from the frame (e_r, e_theta, e_phi)), against Lambda;
6. residuals of the eigen-relation in the energy norm, |r_j|_E / lambda_j with
   R = A' V - B V Lambda for an independently assembled A' (the mode matrices of
   Closure/ball-capture.py at its rule 1600 x 640, read on besselBasis), as the closure study
   measured them.

Usage: validate.py DATA_DIR RESULTS_DIR [STEP ...]   (default: all steps; results are merged into
RESULTS_DIR/validate.json)
"""

import importlib.util
import json
import math
import sys
import time
from pathlib import Path

import numpy as np
import scipy.io

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "Closure"))
import besselbasis as bb  # noqa: E402
import closure_fields as cf  # noqa: E402
import leanframe  # noqa: E402

H = 2e-3
OFFS = [(-2, 1 / 12), (-1, -8 / 12), (1, 8 / 12), (2, -1 / 12)]


def stencil(X):
    S = np.repeat(X[None, None], 4, 1).repeat(3, 0).copy()
    for j in range(3):
        for a, (k, _) in enumerate(OFFS):
            S[j, a, :, j] += k * H
    return S


def jacobian(vals):
    """vals (3, 4, P, m, 3) at the stencil -> J[p, m, i, j] = d u_i / d x_j."""
    J = np.zeros(vals.shape[2:] + (3,))
    for j in range(3):
        J[..., j] = sum(w * vals[j, a] for a, (_, w) in enumerate(OFFS)) / H
    return J


def sph(X):
    r = np.linalg.norm(X, axis=-1)
    return r, np.arctan2(np.hypot(X[..., 0], X[..., 1]), X[..., 2]), np.arctan2(X[..., 1], X[..., 0])


def frame(th, ph):
    st, ct, sp, cp = np.sin(th), np.cos(th), np.sin(ph), np.cos(ph)
    return np.stack([np.stack([st * cp, st * sp, ct], -1), np.stack([ct * cp, ct * sp, -st], -1),
                     np.stack([-sp, cp, np.zeros_like(th)], -1)], -1)      # columns e_r, e_t, e_p


def random_points(rng, n, rmax=31.0, rmin=0.5, margin=0.05):
    pts = []
    while len(pts) < n:
        X = rng.uniform(-rmax, rmax, 3)
        r = np.linalg.norm(X)
        if rmin < r < rmax and np.hypot(X[0], X[1]) > margin and abs(X[2]) > margin:
            pts.append(X)
    return np.array(pts)


def div_report(J):
    div = np.trace(J, axis1=-2, axis2=-1)
    g = np.sqrt(np.sum(J ** 2, axis=(-2, -1)))
    rel = np.sqrt(np.mean(div ** 2, 0)) / np.sqrt(np.mean(g ** 2, 0))
    return {"max_abs_div": float(np.abs(div).max()), "rms_div_over_rms_grad_min": float(rel.min()),
            "rms_div_over_rms_grad_max": float(rel.max()), "rms_div_over_rms_grad_median": float(np.median(rel))}


# ------------------------------------------------------------------ profile and Q at points

PROFILE_PARITY = (("u1", 1.0), ("u2", -1.0), ("u3", 1.0))
Q_PARITY = {"A11": 1, "A12": -1, "A13": 1, "A22": 1, "A23": -1, "A33": 1}


def profile_at(U, r, th):
    """Profile components (e_r, e_theta, e_phi) at paired points, theta in [0, pi]."""
    lower = th > np.pi / 2
    tq = np.where(lower, np.pi - th, th)
    beta = np.arctan(r / U.scale)
    out = []
    for comp, par in PROFILE_PARITY:
        br, bt = U.bdry[comp]
        nr, nt = U.nmodes(comp)
        L = cf.trig(nr, beta, "Cos", br) @ U.coef[comp]
        Rm = cf.trig(nt, tq, "I", bt).T
        if comp in U.conv:
            Rm = U.conv[comp] @ Rm
        v = np.einsum("pa,ap->p", L, Rm)
        out.append(np.where(lower, par * v, v))
    return out


def Q_at(Q, r, th):
    """Q in the frame (e_r, e_theta, e_phi) at paired points (zero for r >= 32)."""
    lower = th > np.pi / 2
    tq = np.where(lower, np.pi - th, th)
    M = np.zeros((len(r), 3, 3))
    x = (r / bb.R_BALL) * (np.pi / 2)
    for i in range(3):
        for j in range(3):
            k = cf.Q_INDEX[i][j]
            br, bt = cf.Q_BDRY[k]
            v = np.einsum("pa,pa->p", cf.trig_i(300, x, br) @ Q[k], cf.trig_i(150, tq, bt))
            M[:, i, j] = np.where(lower, Q_PARITY[k] * v, v)
    M[r >= bb.R_BALL] = 0.0
    return M


def step1(ctx):
    """Basis identity: spherical form against the Cartesian definition and the code frame."""
    data, sectors = ctx["data"], ctx["sectors"]
    rng = np.random.default_rng(1)
    X = random_points(rng, 300, rmax=31.5, rmin=0.3, margin=0.0)
    r, th, ph = sph(X)
    ident = {}
    for p, S in sectors.items():
        sphv = bb.spherical_to_cartesian(S.values_at(r / bb.R_BALL, th), th, ph)
        worst = 0.0
        for k, (kind, l, a) in enumerate(S.mode_list()):
            car = bb.cartesian_basis(kind, l, a, X)
            worst = max(worst, float(np.abs(sphv[:, k, :] - car).max() / np.abs(car).max()))
        s_ = np.linspace(0.02, 0.99, 37)
        t_ = np.linspace(0.05, 1.55, 23)
        mine = S.values(s_, t_)
        code = cf.BallBasis(str(data / "bessel_zeros.mat"), p).modes(s_, t_)
        diff = {}
        for comp, sign in ((0, 1.0), (1, -1.0), (2, -1.0)):
            sc = np.abs(mine[comp]).max(axis=(0, 1))
            sc[sc == 0] = 1.0
            diff[f"component {comp} (code = {sign:+.0f} x Lean)"] = float(
                (np.abs(mine[comp] - sign * code[comp]).max(axis=(0, 1)) / sc).max())
        ident[p] = {"modes": S.N, "points": len(X), "max_rel_spherical_vs_cartesian_definition": worst,
                    "code_evaluation_vs_lean": diff}
    return ident


def divergence_points():
    rng = np.random.default_rng(20261017)
    Xd = random_points(rng, 400)
    flat = stencil(Xd).reshape(-1, 3)
    return Xd, flat


def step2(ctx):
    """Frame of the stored profile and compensation."""
    U, Q = ctx["U"], ctx["Q"]
    Xd, flat = divergence_points()
    rs, ts, ps = sph(flat)
    F = frame(ts, ps)
    cU = profile_at(U, rs, ts)
    ctrl = {}
    for s2 in (1.0, -1.0):
        u = cU[0][:, None] * F[:, :, 0] + s2 * cU[1][:, None] * F[:, :, 1] + cU[2][:, None] * F[:, :, 2]
        ctrl[f"profile, e_theta sign {s2:+.0f}"] = div_report(jacobian(u.reshape(3, 4, len(Xd), 1, 3)))
    rng = np.random.default_rng(7)
    P = rng.uniform(-31.5, 31.5, (200000, 3))
    rr = np.linalg.norm(P, axis=1)
    P = P[(rr < 31.5) & (rr > 0.05) & (np.hypot(P[:, 0], P[:, 1]) > 0.02) & (np.abs(P[:, 2]) > 0.02)]
    rq, tq, pq = sph(P)
    Mq = Q_at(Q, rq, tq)
    nq = np.linalg.norm(Mq, axis=(1, 2))
    sel = np.concatenate([np.argsort(-nq)[:3000], rng.choice(len(P), 3000, replace=False)])
    Xq, Mq, tq, pq = P[sel], Mq[sel], tq[sel], pq[sel]
    r2, t2, p2 = sph(stencil(Xq).reshape(-1, 3))
    F2 = frame(t2, p2)
    c2 = profile_at(U, r2, t2)
    u = c2[0][:, None] * F2[:, :, 0] + c2[1][:, None] * F2[:, :, 1] + c2[2][:, None] * F2[:, :, 2]
    J = jacobian(u.reshape(3, 4, len(Xq), 1, 3))[:, 0]
    Ssym = 0.5 * (J + np.transpose(J, (0, 2, 1)))
    Fq = frame(tq, pq)
    for q2, q3 in ((1, 1), (-1, -1), (-1, 1), (1, -1)):
        D = np.diag([1.0, q2, q3])
        Qx = np.einsum("pia,ab,pbc,cd,pjd->pij", Fq, D, Mq, D, Fq)
        lmin = np.linalg.eigvalsh(Ssym + 0.199 * np.eye(3) + Qx)[:, 0]
        ctrl[f"Q read with (e_theta, e_phi) signs ({q2:+d}, {q3:+d}): min lambda_min(sym grad U + "
             "0.199 + Q)"] = float(lmin.min())
    ctrl["Q_test_points"] = len(Xq)
    return ctrl


def step3(ctx):
    """Divergence of the fields psi-bar_j (Cartesian form)."""
    Xd, flat = divergence_points()
    divs = {"points": len(Xd), "step": H, "stencil": "fourth-order central"}
    for p, S in ctx["sectors"].items():
        V = ctx["E"]["eig_vec_" + p]
        vals = bb.cartesian_field(S, flat, V)
        divs[f"{p}: psi-bar = sum V besselBasis (Cartesian form)"] = div_report(
            jacobian(vals.reshape(3, 4, len(Xd), V.shape[1], 3)))
    return divs


def step4(ctx):
    """Energy Gram V^T E V by quadrature of the gradients."""
    eg = {}
    rng = np.random.default_rng(3)
    Xg = random_points(rng, 40, rmin=1.0)
    for p, S in ctx["sectors"].items():
        V = ctx["E"]["eig_vec_" + p]
        m = V.shape[1]
        Sg = stencil(Xg).reshape(-1, 3)
        Jfd = jacobian(bb.cartesian_field(S, Sg, V[:, :3]).reshape(3, 4, len(Xg), 3, 3))
        fro_fd = np.sqrt(np.sum(Jfd ** 2, axis=(-2, -1)))
        rg, tg, _ = sph(Xg)
        errs = []
        for i in range(len(Xg)):
            _, G = S.gradients(np.array([rg[i] / bb.R_BALL]), np.array([tg[i]]), V[:, :3])
            fro = np.sqrt(sum(g[0, 0] ** 2 for g in G))
            errs.append(float(np.max(np.abs(fro - fro_fd[i]) / fro_fd[i])))
        s_, ws = bb.gauss(700, 0.0, 1.0)
        t_, wt = bb.gauss(320, 0.0, np.pi / 2)
        u, G = S.gradients(s_, t_, V)
        W = bb.R_BALL ** 3 * (ws * s_ ** 2)[:, None] * (wt * np.sin(t_))[None, :]
        GE = sum(np.einsum("rt,rti,rtj->ij", W, g, g) for g in G)
        GE = GE + bb.ETA2 * sum(np.einsum("rt,rti,rtj->ij", W, c, c) for c in u)
        eg[p] = {"gradient_formula_vs_finite_differences_max_rel": max(errs),
                 "rule": [700, 320],
                 "max_abs_VtEV_minus_I": float(np.abs(GE - np.eye(m)).max()),
                 "norm_I_minus_VtEV": float(np.linalg.norm(np.eye(m) - GE, 2))}
    return eg


def step5(ctx):
    """<psi-bar_i, Q psi-bar_j> from Cartesian vectors on a meridian grid."""
    Q = ctx["Q"]
    cg = {}
    nr, nt, phi0 = 400, 220, 0.37
    rq_, wr = bb.gauss(nr, 0.0, bb.R_BALL)
    tf, wtf = bb.gauss(2 * nt, 0.0, np.pi)
    RR, TT = np.meshgrid(rq_, tf, indexing="ij")
    RR, TT = RR.ravel(), TT.ravel()
    Xm = np.stack([RR * np.sin(TT) * np.cos(phi0), RR * np.sin(TT) * np.sin(phi0), RR * np.cos(TT)], -1)
    Fm = frame(TT, np.full(RR.shape, phi0))
    Qx = np.einsum("pia,pab,pjb->pij", Fm, Q_at(Q, RR, TT), Fm)
    Wm = (wr[:, None] * rq_[:, None] ** 2 * wtf[None, :] * np.sin(tf)[None, :]).ravel() / 2
    for p, S in ctx["sectors"].items():
        V = ctx["E"]["eig_vec_" + p]
        lam = ctx["E"]["eig_val_" + p][:, 0]
        Px = bb.cartesian_field(S, Xm, V)
        res = {"rule": [nr, 2 * nt, "meridian phi = 0.37"]}
        QF = np.einsum("pij,pnj->pni", Qx, Px, optimize=True)
        G = np.einsum("p,pmi,pni->mn", Wm, Px, QF, optimize=True)
        G = (G + G.T) / 2
        ev = np.linalg.eigvalsh(G / np.sqrt(np.outer(lam, lam)))
        res["norm_I_minus_Lambda^-1/2_G_Lambda^-1/2 (psi-bar)"] = float(np.max(np.abs(1 - ev)))
        cg[p] = res
    return cg


def step6(ctx):
    """Energy-norm residuals with the mode matrices of Closure/ball-capture.py (lean reading)."""
    spec = importlib.util.spec_from_file_location("ball_capture", HERE.parent / "Closure" / "ball-capture.py")
    bc = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(bc)
    leanframe.use()
    rs6 = {}
    for p in ctx["sectors"]:
        V = ctx["E"]["eig_vec_" + p]
        lam = ctx["E"]["eig_val_" + p][:, 0]
        basis = cf.BallBasis(str(ctx["data"] / "bessel_zeros.mat"), p)
        A2, M2 = bc.mode_matrix(basis, ctx["Q"])
        A2 = (A2 + A2.T) / 2
        B2 = M2 * ((basis.alpha / cf.R_BALL) ** 2 + cf.ETA2)
        R = A2 @ V - (B2[:, None] * V) * lam[None, :]
        rE = np.sqrt(np.sum(R ** 2 / B2[:, None], 0))
        GQ = V.T @ A2 @ V
        ev = np.linalg.eigvalsh(np.eye(len(lam)) - GQ / np.sqrt(np.outer(lam, lam)))
        rs6[p] = {"independent_rule": [1600, 640],
                  "max_residual_energy_norm_over_lambda": float(np.max(rE / lam)),
                  "residual_energy_norm_over_lambda": (rE / lam).tolist(),
                  "eps3_one_sided_independent": float(ev[-1]),
                  "eps3_two_sided_independent": float(np.max(np.abs(ev))),
                  "max_abs_VtBV_minus_I_independent": float(np.abs(V.T @ (B2[:, None] * V) - np.eye(len(lam))).max())}
    return rs6


def main():
    data, res = Path(sys.argv[1]), Path(sys.argv[2])
    steps = [int(x) for x in sys.argv[3:]] or list(range(1, 7))
    target = res / "validate.json"
    out = json.loads(target.read_text()) if target.exists() else {}
    ctx = {"data": data, "E": scipy.io.loadmat(str(res / "eig-besselbasis.mat")),
           "Q": cf.load_Q(str(data / "approx_Q.mat")), "U": cf.load_profile(str(data / "UP.mat")),
           "sectors": {p: bb.Sector(str(data / "bessel_zeros.mat"), p) for p in ("even", "odd")}}
    names = {1: "1_basis_identity", 2: "2_frame_controls", 3: "3_divergence", 4: "4_energy_gram",
             5: "5_compensation_gram_cartesian", 6: "6_residuals_independent_assembly"}
    for k in steps:
        t0 = time.time()
        out[names[k]] = globals()[f"step{k}"](ctx)
        out[names[k]]["seconds"] = round(time.time() - t0, 1)
        print(k, json.dumps(out[names[k]])[:1500], flush=True)
        target.write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main()
