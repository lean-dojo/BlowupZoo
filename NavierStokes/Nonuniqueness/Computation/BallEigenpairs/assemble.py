#!/usr/bin/env python3
"""Compensation and energy matrices of the ball basis besselBasis 32 (float64, untrusted).

For one sector the script assembles, in the normalization of the eigenvector tables
(Euclidean volume on B(0, 32) divided by 4 pi),

    A_kl = <b_k, Q b_l>,   M_kl = <b_k, b_l>,   B = diag((alpha_k / 32)^2 + eta2) M_kk,

with b_k = besselBasis 32 of the k-th stored mode (besselbasis.Sector) and Q the stored
compensation matrix (approx_Q.mat, frame (e_r, e_theta, e_phi)). Every b_k is a radial profile
times P_l(cos theta) or d/dtheta P_l(cos theta) per component, so A is assembled from the angular
integrals T_ab(s; l, l') = int_0^(pi/2) sin(theta) Theta_a^l Q_ab Theta_b^l' d theta followed by
radial Gauss sums R^3 int_0^1 s^2 F_a T_ab F_b ds. B is the energy Gram of b: the modes are
L2-orthogonal Stokes eigenfunctions with |grad b_k|^2 = (alpha_k / 32)^2 |b_k|^2 (e_z has zero
gradient); validate.py checks this on the captured span by quadrature of the gradients.

Usage: assemble.py DATA_DIR PARITY N_S N_THETA OUT_NPZ
"""

import hashlib
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "Closure"))
import besselbasis as bb  # noqa: E402
import closure_fields as cf  # noqa: E402

# Q entries in the frame (e_r, e_theta, e_phi): component index pairs
Q_KEY = cf.Q_INDEX


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def assemble(sector, Q, n_s, n_t, reading="lean"):
    """A and the mass diagonal M on the rule n_s x n_t. reading = "code" assembles the matrix in
    the frame of the source code, in which the polar and azimuthal components of b are negated."""
    s, ws = bb.gauss(n_s, 0.0, 1.0)
    t, wt = bb.gauss(n_t, 0.0, np.pi / 2)
    P, dP = bb.angular_tables(sector.lmax, t)
    Qv = cf.eval_Q(Q, s, t)                                    # (n_s, n_t) per entry
    wsin = wt * np.sin(t)
    degrees = sorted({b.l for b in sector.blocks})
    dpos = {l: i for i, l in enumerate(degrees)}
    sign = {"lean": 1.0, "code": -1.0}[reading]
    ang = {0: P[degrees], 1: sign * dP[degrees], 2: sign * dP[degrees]}   # (n_deg, n_t) per component
    # T[a][b][r, i, j] = int sin Theta_a^(deg i) Q_ab(s_r, .) Theta_b^(deg j)
    T = {}
    for a in range(3):
        for c in range(3):
            T[a, c] = np.einsum("it,rt,jt->rij", ang[a] * wsin[None, :], Qv[Q_KEY[a][c]], ang[c],
                                optimize=True)
    rad = [b.radial(s) for b in sector.blocks]
    rw = bb.R_BALL ** 3 * ws * s ** 2
    N = sector.N
    A = np.zeros((N, N))
    M = np.zeros(N)
    offs = sector.offsets
    for i, (bi, Ri) in enumerate(zip(sector.blocks, rad)):
        for a, F in Ri.items():
            M[offs[i]:offs[i + 1]] += (rw @ F ** 2) * (wsin @ ang[a][dpos[bi.l]] ** 2)
        for j in range(i, len(sector.blocks)):
            bj, Rj = sector.blocks[j], rad[j]
            blk = np.zeros((bi.n, bj.n))
            for a, Fa in Ri.items():
                for c, Fc in Rj.items():
                    w = rw * T[a, c][:, dpos[bi.l], dpos[bj.l]]
                    blk += (Fa * w[:, None]).T @ Fc
            A[offs[i]:offs[i + 1], offs[j]:offs[j + 1]] = blk
            A[offs[j]:offs[j + 1], offs[i]:offs[i + 1]] = blk.T
    return A, M


def main():
    data, parity = Path(sys.argv[1]), sys.argv[2]
    n_s, n_t, out = int(sys.argv[3]), int(sys.argv[4]), Path(sys.argv[5])
    t0 = time.time()
    sector = bb.Sector(str(data / "bessel_zeros.mat"), parity)
    Q = cf.load_Q(str(data / "approx_Q.mat"))
    A, M = assemble(sector, Q, n_s, n_t)
    B = ((sector.alpha / bb.R_BALL) ** 2 + bb.ETA2) * M
    np.savez(out, A=A, M=M, B=B, alpha=sector.alpha, degree=sector.degree,
             kind=sector.kind.astype("U10"), n_s=n_s, n_t=n_t)
    rec = {"parity": parity, "N": sector.N, "rule": {"s": ["Gauss-Legendre", n_s, [0, 1]],
                                                     "theta": ["Gauss-Legendre", n_t, [0, "pi/2"]]},
           "inputs": {"bessel_zeros.mat": sha(data / "bessel_zeros.mat"),
                      "approx_Q.mat": sha(data / "approx_Q.mat")},
           "max_abs_A": float(np.abs(A).max()), "seconds": round(time.time() - t0, 1)}
    print(json.dumps(rec), flush=True)


if __name__ == "__main__":
    main()
