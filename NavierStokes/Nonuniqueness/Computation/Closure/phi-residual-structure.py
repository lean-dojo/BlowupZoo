#!/usr/bin/env python3
"""Structure of the finite-rank residuals err_j (float64, untrusted).

Reports, for the 19 even fields: the swirl and meridional parts of the residual
Gram (gradients of axisymmetric pressures have no swirl component, so the swirl
part is a lower bound for the Leray-projected residual), the radial distribution
of the residual, and the residual after the L2-optimal pressure correction in a
truncated pressure basis cos((2k-1) beta) cos((2l-2) theta) (the source's pressure
basis), which bounds the projected residual from above.  The ball Gram G_q_even.npy
written by phi-residual-gram.py must be in the folder of OUT_JSON.

Usage: phi-residual-structure.py DATA_DIR OUT_JSON [n_in n_out n_theta kp lp]
"""

import json
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import closure_fields as cf  # noqa: E402


def main():
    data = Path(sys.argv[1])
    n_in, n_out, n_th, kp, lp = (int(x) for x in (sys.argv[3:8] if len(sys.argv) > 3
                                                   else (900, 500, 640, 300, 150)))
    gq_path = Path(sys.argv[2]).parent / "G_q_even.npy"
    if not gq_path.exists():
        sys.exit(f"{gq_path} is missing; run phi-residual-gram.py first")
    Gq = np.load(str(gq_path))
    t0 = time.time()
    U = cf.load_profile(str(data / "UP.mat"))
    phis = [cf.load_phi_even(str(data / f"phi_even/UP_phi_{j}.mat")) for j in range(19)]
    lam, V = cf.load_eig(str(data / "eig.mat"))["even"]
    basis = cf.BallBasis(str(data / "bessel_zeros.mat"), "even")
    Q = cf.load_Q(str(data / "approx_Q.mat"))
    beta, wb, inner = cf.beta_split_rule(n_in, n_out)
    th, wt = cf.theta_rule(n_th)
    W2 = wb[:, None] * wt[None, :]
    errs = cf.even_residuals(U, phis, V, basis, Q, beta, th, inner)
    q = cf.QUADRANT_FROM_CODE * cf.SCALE

    def gram(comps):
        G = np.zeros((19, 19))
        for c in comps:
            A = np.stack([e[c] for e in errs], 0)
            G += np.einsum("iab,jab,ab->ij", A, A, W2, optimize=True)
        return q * G

    G_all, G_swirl, G_mer = gram((0, 1, 2)), gram((2,)), gram((0, 1))
    out = {"grid": [n_in, n_out, n_th], "pressure_basis": [kp, lp]}

    def k7(G):
        w, Vv = np.linalg.eigh(Gq)
        h = Vv @ np.diag(np.sqrt(np.clip(w, 0, None))) @ Vv.T
        return float(np.sqrt(np.linalg.eigvalsh(h @ G @ h)[-1]))

    # radial distribution of the residual trace
    dens = sum(np.einsum("iab,iab,ab->a", np.stack([e[c] for e in errs]), np.stack([e[c] for e in errs]),
                         W2) for c in range(3)) * q
    r_phys = cf.SCALE * np.tan(beta)
    edges = [0, 8, 16, 24, 28, 30, 31, 31.5, 32, 32.5, 33, 34, 40, 64, 1e9]
    out["residual_trace_by_radius"] = [
        {"r_range": [edges[k], edges[k + 1]],
         "trace": float(dens[(r_phys >= edges[k]) & (r_phys < edges[k + 1])].sum())}
        for k in range(len(edges) - 1)]
    out["trace_total"] = float(np.trace(G_all))
    out["trace_swirl"] = float(np.trace(G_swirl))
    out["trace_meridional"] = float(np.trace(G_mer))
    # L2-optimal pressure correction in the truncated basis: minimize |e_mer - grad_w p|^2
    # with the source pressure operators D_p_r (radial) and I x D (polar), scale 1/22
    Fr, Fi, Ta, Td = cf.pressure_gradient_tables(beta, th, kp, lp)
    gradient_part = cf.two_term_projector(Fr, Ta, Fi, Td, wb, wt)
    corrected = []
    for e in errs:
        g0, g1 = gradient_part(e[0], e[1])
        corrected.append([e[0] - g0, e[1] - g1, e[2]])
    Gc = np.zeros((19, 19))
    for c in range(3):
        A = np.stack([e[c] for e in corrected], 0)
        Gc += np.einsum("iab,jab,ab->ij", A, A, W2, optimize=True)
    Gc *= q
    out["trace_after_pressure_fit"] = float(np.trace(Gc))
    out["K7_op_all"] = k7(G_all)
    out["K7_op_swirl_lower_bound"] = k7(G_swirl)
    out["K7_op_meridional"] = k7(G_mer)
    out["K7_op_after_pressure_fit"] = k7(Gc)
    out["time_s"] = round(time.time() - t0, 1)
    Path(sys.argv[2]).write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
