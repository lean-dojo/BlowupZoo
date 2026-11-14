#!/usr/bin/env python3
"""Captured part of the published eigenfunction (float64, untrusted heuristic for t_G).

With A = L + l*l (the coercive capture of the determinant route) and Phi ~ L^{-1} l*,
I + Phi l ~ L^{-1} A.  On the eigenfunction v of L (L v = lambda v, lambda ~ -0.113 in
the coercive sign) this map multiplies the v-direction by about 1 + |l v|^2 / lambda,
where |l v|^2 = sum_j <v, Q psi_j>^2 / lambda_j is the published quadratic of the odd
capture.  The script evaluates |l v|^2, <Q v, v> on B(0, 32) and |v|^2 for the stored
eigenfunction of up_eig.mat, all in the quadrant convention with |v| = 1.  The ratio
|1 + |l v|^2 / lambda| is a heuristic lower estimate of t_G; it ignores the
non-normality of L and the components of Phi l v off v.

Usage: eigenfunction-capture.py DATA_DIR OUT_JSON
"""

import json
import sys
from pathlib import Path

import numpy as np
import scipy.io

sys.path.insert(0, str(Path(__file__).resolve().parent))
import closure_fields as cf  # noqa: E402


def physical_odd(u1, u2, u3, b, t, key="Cos"):
    m0, m1 = u1.shape
    c1 = cf.conv_mat_dir1(m1, "10")
    c2 = cf.conv_mat_dir1(m1, "01")

    def rad(u, nr):
        L = cf.trig(nr, b, key, "00")
        L1 = cf.trig(nr, b, key, "10")
        r = L @ u
        r[:, 0] = L1 @ u[:, 0]
        return r

    e1 = (rad(u1, m0) @ c1) @ cf.trig(m1, t, "I", "10").T
    e2 = (rad(u2, m0 + 1) @ c2) @ cf.trig(m1, t, "I", "01").T
    e3 = (cf.trig(m0, b, key, "00") @ u3) @ cf.trig(m1, t, "I", "00").T
    return [e1, e2, e3]


def main():
    data = Path(sys.argv[1])
    d = scipy.io.loadmat(str(data / "up_eig.mat"))
    u1, u3 = d["u1"].astype(float), d["u3"].astype(float)
    lam_v = float(d["lambda"][0, 0])
    m0, m1 = u1.shape
    lbd = 2.0 * np.arange(1, m1 + 1) - 1
    lbd = lbd * (lbd + 1)
    u2 = cf.div_mat(m0, "00") @ u1
    u2[:, 0] = cf.div_mat(m0, "10") @ u1[:, 0]
    u2 = u2 @ np.diag(-1.0 / lbd)
    lam, V = cf.load_eig(str(data / "eig.mat"))["odd"]
    basis = cf.BallBasis(str(data / "bessel_zeros.mat"), "odd")
    Q = cf.load_Q(str(data / "approx_Q.mat"))
    rho, wr = cf.gauss(1400, 0.0, 1.0)
    th, wt = cf.gauss(600, 0.0, np.pi / 2)
    beta = np.arctan(cf.R_BALL * rho / cf.SCALE)
    v = physical_odd(u1, u2, u3, beta, th)
    W = (wr * rho ** 2)[:, None] * (wt * np.sin(th))[None, :] * cf.R_BALL ** 3
    Qv = cf.eval_Q(Q, rho, th)
    Psi = basis.combine(rho, th, V)
    QPsi = cf.apply_Q(Qv, Psi)
    Qvv = cf.apply_Q(Qv, v)
    # |v|^2 over all of R^3 in the quadrant convention: exact rule over the full quadrant
    n0, n1 = 1300, 700
    bb = np.arange(n0 + 1) * (np.pi / 2 / n0)
    wb = np.full(n0 + 1, np.pi / 2 / n0)
    wb[[0, -1]] /= 2
    tt, wtt = cf.theta_rule(n1)
    vw = physical_odd(u1, u2, u3, bb, tt, key="Tan")
    # quadrant L2 = 22^2 * (source pairing) = 22^3 * int int (weighted)^2 sin dtheta dbeta
    v2 = cf.SCALE ** 3 * sum(float(wb @ (x * x) @ wtt) for x in vw)
    pair = np.array([sum(float(np.sum(W * v[c] * QPsi[c][:, :, j])) for c in range(3)) for j in range(len(lam))])
    qvv = sum(float(np.sum(W * v[c] * Qvv[c])) for c in range(3))
    P0 = float(np.sum(pair ** 2 / lam)) / v2
    out = {"lambda_published": lam_v, "v_l2_sq_quadrant": v2, "Qvv_over_v2": qvv / v2,
           "captured_P0_over_v2": P0, "captured_fraction": P0 / (qvv / v2),
           "tG_heuristic_abs_1_plus_P0_over_lambda": abs(1 + P0 / lam_v)}
    Path(sys.argv[2]).write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
