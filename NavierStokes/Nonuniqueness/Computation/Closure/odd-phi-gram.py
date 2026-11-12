#!/usr/bin/env python3
"""L2 Gram of the published odd finite-rank fields and the odd map norm (float64, untrusted).

The 24 fields phi_odd/up_phi_j.mat are in boundary set 1: the radial basis of the
first angular column is cos((2k-1) beta) and sin(2k beta) otherwise, the polar
coefficients are recomputed by the source's divergence-free map, and the angular
conversion matrices are conversion_mat(150, "10" / "01", 1).  The script reports
the L2 Gram G_phi (exact tensor rule, quadrant convention), the Gram G_q of
q_j = Q psi_j / lambda_j for the odd eigenvectors (Gauss rule on the unit ball),
and the map norm |G^v| = lambda_max(G_q^(1/2) G_phi G_q^(1/2))^(1/2) of
f -> sum_j <f, q_j> phi_j, which is invariant under a consistent change of measure.

Usage: odd-phi-gram.py DATA_DIR OUT_JSON
"""

import json
import sys
from pathlib import Path

import h5py
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import closure_fields as cf  # noqa: E402


def load_odd(path):
    with h5py.File(path, "r") as f:
        u1 = np.asarray(f["u1"][()], dtype=float).T
        u2s = np.asarray(f["u2"][()], dtype=float).T
        u3 = np.asarray(f["u3"][()], dtype=float).T
    m0, m1 = u1.shape
    lbd = 2.0 * np.arange(1, m1 + 1) - 1
    lbd = lbd * (lbd + 1)
    u2 = cf.div_mat(m0, "00") @ u1
    u2[:, 0] = cf.div_mat(m0, "10") @ u1[:, 0]
    u2 = u2 @ np.diag(-1.0 / lbd)
    return u1, u2, u3, float(np.max(np.abs(u2 - u2s)))


def weighted_fields(u1, u2, u3, b, t):
    m0, m1 = u1.shape
    c1 = cf.conv_mat_dir1(m1, "10")
    c2 = cf.conv_mat_dir1(m1, "01")

    def rad(u, nr):
        L = cf.trig(nr, b, "Tan", "00")
        L1 = cf.trig(nr, b, "Tan", "10")
        r = L @ u
        r[:, 0] = L1 @ u[:, 0]
        return r

    e1 = (rad(u1, m0) @ c1) @ cf.trig(m1, t, "I", "10").T
    e2 = (rad(u2, m0 + 1) @ c2) @ cf.trig(m1, t, "I", "01").T
    e3 = (cf.trig(m0, b, "Tan", "00") @ u3) @ cf.trig(m1, t, "I", "00").T
    return e1, e2, e3


def main():
    data = Path(sys.argv[1])
    m = 24
    fields = [load_odd(str(data / f"phi_odd/up_phi_{j}.mat")) for j in range(m)]
    n0, n1 = 1300, 700
    b = np.arange(n0 + 1) * (np.pi / 2 / n0)
    wb = np.full(n0 + 1, np.pi / 2 / n0)
    wb[[0, -1]] /= 2
    t, wt = cf.theta_rule(n1)
    F = [weighted_fields(u1, u2, u3, b, t) for (u1, u2, u3, _) in fields]
    G = np.zeros((m, m))
    for i in range(m):
        for j in range(i, m):
            G[i, j] = G[j, i] = cf.SCALE * sum(float(wb @ (F[i][c] * F[j][c]) @ wt) for c in range(3))
    Gphi = cf.QUADRANT_FROM_CODE * G
    lam, V = cf.load_eig(str(data / "eig.mat"))["odd"]
    basis = cf.BallBasis(str(data / "bessel_zeros.mat"), "odd")
    Q = cf.load_Q(str(data / "approx_Q.mat"))
    rho, wr = cf.gauss(1400, 0.0, 1.0)
    th, wtt = cf.gauss(600, 0.0, np.pi / 2)
    P = basis.combine(rho, th, V)
    QP = cf.apply_Q(cf.eval_Q(Q, rho, th), P)
    W = (wr * rho ** 2)[:, None] * (wtt * np.sin(th))[None, :]
    Gq = cf.R_BALL ** 3 * sum(np.einsum("ab,abi,abj->ij", W, QP[c], QP[c]) for c in range(3)) / np.outer(lam, lam)
    w, Vv = np.linalg.eigh(Gq)
    h = Vv @ np.diag(np.sqrt(np.clip(w, 0, None))) @ Vv.T
    out = {
        "u2_overwrite_change_max": max(f[3] for f in fields),
        "sqrt_sum_phi_sq_code": float(np.sqrt(np.trace(G))),
        "sum_phi_sq_quadrant": float(np.trace(Gphi)),
        "G_phi_lmax_quadrant": float(np.linalg.eigvalsh(Gphi)[-1]),
        "G_q_lmax": float(w[-1]),
        "G_q_frobenius": float(np.linalg.norm(Gq)),
        "map_norm_Gv": float(np.sqrt(np.linalg.eigvalsh(h @ Gphi @ h)[-1])),
        "loose_sqrt_gq_gphi": float(np.sqrt(w[-1] * np.linalg.eigvalsh(Gphi)[-1])),
    }
    np.save(str(Path(sys.argv[2]).parent / "G_q_odd.npy"), Gq)
    Path(sys.argv[2]).write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
