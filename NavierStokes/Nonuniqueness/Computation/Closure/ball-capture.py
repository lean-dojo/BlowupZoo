#!/usr/bin/env python3
"""Ball capture constants for the shifted compensation Q + delta 1_{B32} I (float64, untrusted).

On B(0, 32) the modes psi_k (eig.mat ordering) are L2-, H1- and E-orthogonal, with
|grad psi_k|^2 = (alpha_k/32)^2 |psi_k|^2, so B = diag(m_k (mu_k + eta2)) and the mass
matrix is M = diag(m_k), m_k = |psi_k|^2 (quadrant convention).  The script builds
A_kl = <psi_k, Q psi_l> by separated quadrature (angular integrals first, Gauss rules
in rho and theta), checks it against eig.mat (V^T A V = diag(lambda), A V = B V Lambda),
and for each shift delta, with A_delta = A + delta M, reports

* K6: the top eigenvalue of the A_delta form on the A_delta-complement of span(psi_bar)
  relative to B, both exactly (constrained pencil) and in the certificate form
  K6 B - A_delta + (A_delta C) Lambda^{-1} (A_delta C)^T >= 0;
* eps4: the angle bound of HWY Lemma 2 for the pencil (A_delta, B) with the published
  eigenvalues, in operator form and in the paper's vector form;
* eps3 (unshifted Gram mismatch), K5 = (lambda_Q + delta) / (eta2 + (100/32)^2);
* M1 = K5 + K6 / (1 - eps4)^2.

Usage: ball-capture.py DATA_DIR PARITY OUT_JSON
"""

import json
import sys
import time
from pathlib import Path

import numpy as np
from scipy.linalg import eigh

sys.path.insert(0, str(Path(__file__).resolve().parent))
import closure_fields as cf  # noqa: E402

LAMBDA_Q = 4.5


def mode_matrix(basis, Q, n_rho=1600, n_theta=640):
    rho, wr = cf.gauss(n_rho, 0.0, 1.0)
    th, wt = cf.gauss(n_theta, 0.0, np.pi / 2)
    Uth = basis.angular_tables(th)
    Qv = cf.eval_Q(Q, rho, th)  # (n_rho, n_theta)
    # per block: radial arrays per component (n_rho, n_block) and angular row (n_theta)
    blocks = []
    for kind, l, alphas in basis.blocks:
        idx = (l + 1) // 2 - 1
        if kind == "Y":
            rad = {0: np.stack([cf.radial_mode(l, a, rho, "Y") for a in alphas], 1),
                   1: np.stack([cf.radial_mode(l, a, rho, "X") for a in alphas], 1)}
            ang = {0: Uth[basis.ang["Y"]][idx], 1: Uth[basis.ang["X"]][idx]}
        else:
            rad = {2: np.stack([cf.radial_mode(l, a, rho, "Z") for a in alphas], 1)}
            ang = {2: Uth[basis.ang["Z"]][idx]}
        blocks.append((rad, ang, len(alphas)))
    offs = np.cumsum([0] + [b[2] for b in blocks])
    N = offs[-1]
    A = np.zeros((N, N))
    M = np.zeros(N)
    wsin = wt * np.sin(th)
    rw = wr * rho ** 2
    # angular integrals T[c][d][a][b](rho) = int sin Theta^c_a Q_cd Theta^d_b dtheta, for all block pairs
    comps_of = [sorted(b[1].keys()) for b in blocks]
    for bi, (radi, angi, ni) in enumerate(blocks):
        for c in comps_of[bi]:
            M[offs[bi]:offs[bi + 1]] += cf.R_BALL ** 3 * (rw @ radi[c] ** 2) * (wsin @ angi[c] ** 2)
    for c in range(3):
        for d in range(3):
            q = Qv[cf.Q_INDEX[c][d]]
            # rows: blocks having component c; cols: blocks having component d
            ri = [i for i in range(len(blocks)) if c in blocks[i][1]]
            cj = [j for j in range(len(blocks)) if d in blocks[j][1]]
            if not ri or not cj:
                continue
            Ac = np.stack([blocks[i][1][c] for i in ri], 0) * wsin[None, :]   # (nri, nth)
            Ad = np.stack([blocks[j][1][d] for j in cj], 0)                    # (ncj, nth)
            T = np.einsum("an,rn,bn->rab", Ac, q, Ad, optimize=True)            # (n_rho, nri, ncj)
            for ii, i in enumerate(ri):
                Ri = blocks[i][0][c] * rw[:, None]
                for jj, j in enumerate(cj):
                    Rj = blocks[j][0][d]
                    A[offs[i]:offs[i + 1], offs[j]:offs[j + 1]] += cf.R_BALL ** 3 * (
                        Ri.T @ (T[:, ii, jj][:, None] * Rj))
    return A, M


def constants(A, M, B, C, lam, delta, kq):
    Ad = A + delta * np.diag(M)
    n = A.shape[0]
    # exact K6 on the A_delta-complement: constrained generalized eigenproblem
    W = Ad @ C                                   # (n, m)
    Qf, _ = np.linalg.qr(W, mode="complete")
    Z = Qf[:, C.shape[1]:]                       # basis of {u : W^T u = 0}
    K6_exact = float(eigh(Z.T @ Ad @ Z, Z.T @ B @ Z, eigvals_only=True, subset_by_index=[n - C.shape[1] - 1, n - C.shape[1] - 1])[0])
    # certificate form with weights Lambda^{-1}
    Mf = Ad - W @ np.diag(1.0 / lam) @ W.T
    K6_cert = float(eigh(Mf, B, eigvals_only=True, subset_by_index=[n - 1, n - 1])[0])
    # eps4 (operator form): residual functionals r_j = A_delta psi_j - lam_j B psi_j in E*
    Rr = (Ad @ C - B @ C @ np.diag(lam)) / lam[None, :]
    Binv = 1.0 / np.diag(B)
    GE = C.T @ B @ C
    wE, VE = np.linalg.eigh(GE)
    GEm = VE @ np.diag(wE ** -0.5) @ VE.T
    RtR = Rr.T @ (Binv[:, None] * Rr)
    eps4_op = float(np.sqrt(np.linalg.eigvalsh(GEm @ RtR @ GEm)[-1]))
    rn = np.sqrt(np.einsum("kj,k,kj->j", Rr, Binv, Rr))
    eps4_vec = float(np.linalg.norm(GEm @ rn))
    # Rayleigh-optimal eigenvalue estimates
    nu = np.einsum("kj,kl,lj->j", C, Ad, C) / np.einsum("kj,kl,lj->j", C, B, C)
    Rr2 = (Ad @ C - B @ C @ np.diag(nu)) / nu[None, :]
    eps4_op_rayleigh = float(np.sqrt(np.linalg.eigvalsh(GEm @ (Rr2.T @ (Binv[:, None] * Rr2)) @ GEm)[-1]))
    K5 = (kq + delta) / (cf.ETA2 + (100.0 / 32.0) ** 2)
    M1_exact = K5 + K6_exact / (1 - eps4_op) ** 2
    M1_cert = K5 + K6_cert / (1 - eps4_op) ** 2
    return {"delta": delta, "K5": K5, "K6_exact": K6_exact, "K6_cert": K6_cert,
            "eps4_op": eps4_op, "eps4_vec": eps4_vec, "eps4_op_rayleigh": eps4_op_rayleigh,
            "M1_exact": M1_exact, "M1_cert": M1_cert,
            "K6_shift_over_delta": None}


def main():
    data = Path(sys.argv[1])
    parity = sys.argv[2]
    t0 = time.time()
    basis = cf.BallBasis(str(data / "bessel_zeros.mat"), parity)
    Q = cf.load_Q(str(data / "approx_Q.mat"))
    lam, C = cf.load_eig(str(data / "eig.mat"))[parity]
    A, M = mode_matrix(basis, Q)
    print("assembled", A.shape, "t", round(time.time() - t0, 1), flush=True)
    mu = (basis.alpha / cf.R_BALL) ** 2
    B = np.diag(M * (mu + cf.ETA2))
    out = {"parity": parity, "N": int(A.shape[0]), "m": int(C.shape[1]),
           "asym": float(np.max(np.abs(A - A.T)))}
    A = (A + A.T) / 2
    GQ = C.T @ A @ C
    GE = C.T @ B @ C
    Lh = np.diag(lam ** -0.5)
    eQ = np.eye(len(lam)) - Lh @ GQ @ Lh
    eE = np.eye(len(lam)) - GE
    out["eQ_frobenius"] = float(np.linalg.norm(eQ))
    out["eQ_operator"] = float(np.max(np.abs(np.linalg.eigvalsh(eQ))))
    out["eE_frobenius"] = float(np.linalg.norm(eE))
    eD = A @ C @ np.diag(1.0 / lam) - B @ C
    out["eD_frobenius"] = float(np.linalg.norm(eD))
    # full spectrum of the unshifted pencil near the cutoff
    w = eigh(A, B, eigvals_only=True)
    out["pencil_top"] = [float(x) for x in w[::-1][:26]]
    out["pencil_min"] = float(w[0])
    out["mode_mass_max"] = float(np.max(1.0 / (mu + cf.ETA2)))
    # L2 Gram of the E-normalized psi_bar and its ratio to Lambda
    S = C.T @ np.diag(M) @ C
    out["psi_bar_l2_gram_diag"] = [float(x) for x in np.diag(S)]
    out["lmax_Lambda_inv_half_S"] = float(np.linalg.eigvalsh(Lh @ S @ Lh)[-1])
    out["eps3_unshifted"] = float(np.max(np.abs(np.linalg.eigvalsh(eQ))))
    recs = []
    for delta in (0.0, 5e-5, 1e-4, 2e-4, 5e-4, 1e-3, 1.3e-3, 2e-3):
        r = constants(A, M, B, C, lam, delta, LAMBDA_Q)
        recs.append(r)
        print(json.dumps(r), "t", round(time.time() - t0, 1), flush=True)
    base = recs[0]
    for r in recs[1:]:
        r["K6_shift_over_delta"] = (r["K6_exact"] - base["K6_exact"]) / r["delta"]
    out["shifts"] = recs
    Path(sys.argv[3]).write_text(json.dumps(out, indent=1))
    print(json.dumps({k: v for k, v in out.items() if k != "shifts"}))


if __name__ == "__main__":
    main()
