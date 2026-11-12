#!/usr/bin/env python3
"""Consistency checks of closure_fields against the notebook values and eig.mat (float64).

1. The stationary residual U.grad U - lin(U) by the exact tensor rule on 607 x 613
   nodes: source-unit L2 norm 6.407990190e-7 (inside the notebook interval
   [6.40737e-7, 6.40861e-7]), Euclidean norm 4.99746e-5.
2. psi_j^T A psi_j = lambda_j for the even and odd eigenvectors of eig.mat
   (quadrant convention), and the E-normalization psi_j^T B psi_j = 1 with
   B = diag(|psi_k|^2 ((alpha_k/32)^2 + 0.005)).

Usage: validate-fields.py DATA_DIR [OUT_JSON]
"""

import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import closure_fields as cf  # noqa: E402


def main():
    data = Path(sys.argv[1])
    U = cf.load_profile(str(data / "UP.mat"))
    print("profile u2 overwrite change", U.u2_overwrite_change)
    n0, n1 = 606, 612
    b = np.arange(n0 + 1) * (np.pi / 2 / n0)
    wb = np.full(n0 + 1, np.pi / 2 / n0)
    wb[[0, -1]] /= 2
    t, wt = cf.theta_rule(n1)
    conv = cf.transport(U.series(b, t), U.gradient(b, t))
    lin = U.linear(b, t)
    q = sum(float(wb @ ((c - l) ** 2) @ wt) for c, l in zip(conv, lin))
    print(f"profile residual: source units {np.sqrt(cf.SCALE * q):.9e} (expected 6.407990190e-07),"
          f" Euclidean {np.sqrt(4 * np.pi * cf.SCALE ** 3 * q):.6e} (expected 4.99746e-05)")
    record = {"profile_residual_source_units": float(np.sqrt(cf.SCALE * q)),
              "profile_residual_euclidean": float(np.sqrt(4 * np.pi * cf.SCALE ** 3 * q)),
              "profile_rule": [n0 + 1, n1 + 1]}

    eig = cf.load_eig(str(data / "eig.mat"))
    Q = cf.load_Q(str(data / "approx_Q.mat"))
    for parity in ("even", "odd"):
        lam, V = eig[parity]
        basis = cf.BallBasis(str(data / "bessel_zeros.mat"), parity)
        rho, wr = cf.gauss(1400, 0.0, 1.0)
        th, wtt = cf.gauss(500, 0.0, np.pi / 2)
        P = basis.combine(rho, th, V)
        QP = cf.apply_Q(cf.eval_Q(Q, rho, th), P)
        W = (wr * rho ** 2)[:, None] * (wtt * np.sin(th))[None, :]
        R3 = cf.R_BALL ** 3
        psiQpsi = R3 * sum(np.einsum("ab,abi,abi->i", W, P[c], QP[c]) for c in range(3))
        L2 = R3 * sum(np.einsum("ab,abi,abj->ij", W, P[c], P[c]) for c in range(3))
        print(parity, "max |psi^T A psi / lambda - 1| =", float(np.max(np.abs(psiQpsi / lam - 1))))
        # E-norm from the mode L2 norms (diagonal B)
        Pm = basis.modes(rho, th)
        m2 = R3 * sum(np.einsum("ab,abk,abk->k", W, Pm[c], Pm[c]) for c in range(3))
        mu = (basis.alpha / cf.R_BALL) ** 2
        Bdiag = m2 * (mu + cf.ETA2)
        En = np.einsum("kj,k,kj->j", V, Bdiag, V)
        print(parity, "E-norms of psi_j: min", float(En.min()), "max", float(En.max()),
              " L2 norms^2 of psi_j:", np.round(np.diag(L2), 3).tolist())
        offd = Pm[0].shape[2]
        print(parity, "modes", offd, "alpha range", float(basis.alpha.min()), float(basis.alpha.max()))
        record[parity] = {"max_rel_eigen_error": float(np.max(np.abs(psiQpsi / lam - 1))),
                          "E_norm_range": [float(En.min()), float(En.max())],
                          "psi_l2_sq": [float(x) for x in np.diag(L2)], "modes": int(offd)}
    if len(sys.argv) > 2:
        Path(sys.argv[2]).write_text(json.dumps(record, indent=1))


if __name__ == "__main__":
    main()
