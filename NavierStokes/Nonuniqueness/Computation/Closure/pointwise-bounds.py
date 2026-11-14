#!/usr/bin/env python3
"""Pointwise sizes of the even finite-rank fields (float64 mesh values, untrusted).

On a uniform (beta, theta) mesh of the quadrant (all of R^3 by axisymmetry and
reflection) the script records, for the stored fields phi_j (normalized with the
eig.mat vectors, quadrant convention):

* sup_x |grad phi_j(x)| in operator norm, in Frobenius norm, and the source's
  form sqrt(sum over the nine components of their squared sup norms);
* the pointwise finite-rank map norms with the Gram G_q of q_j = Q psi_j / lambda_j:
    GU_inf  = sup_x lambda_max(Phi(x) G_q Phi(x)^T)^(1/2),
    GU_grad = sup_x lambda_max(G_q^(1/2) M(x) G_q^(1/2))^(1/2),  M_ij = <grad phi_i, grad phi_j>_F,
  so that |U2(x)| <= GU_inf |U1| and |grad U2(x)|_F <= GU_grad |U1| for
  U2 = sum_j <U1, q_j> phi_j;
* the mesh-based Bernstein inflation factor for the trigonometric degrees.

Usage: pointwise-bounds.py DATA_DIR G_Q_NPY OUT_JSON [n_beta n_theta]
"""

import json
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import closure_fields as cf  # noqa: E402

KEYS = ("A11", "A12", "A13", "A21", "A22", "A23", "A31", "A32", "A33")


def main():
    data = Path(sys.argv[1])
    Gq = np.load(sys.argv[2])
    nb, nt = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (3000, 1500)
    t0 = time.time()
    m_even = len(cf.load_eig(str(data / "eig.mat"))["even"][0])
    phis = [cf.load_phi_even(str(data / f"phi_even/UP_phi_{j}.mat")) for j in range(m_even)]
    m = len(phis)
    w, Vv = np.linalg.eigh(Gq)
    Gh = Vv @ np.diag(np.sqrt(np.clip(w, 0, None))) @ Vv.T
    beta_all = np.linspace(0, np.pi / 2, nb + 1)
    th = np.linspace(0, np.pi / 2, nt + 1)
    sup_op = np.zeros(m)
    sup_fro = np.zeros(m)
    sup_comp = np.zeros((m, 9))
    sup_val = np.zeros(m)
    gu_inf = 0.0
    gu_grad = 0.0
    arg_inf = arg_grad = None
    for start in range(0, nb + 1, 250):
        b = beta_all[start:start + 250]
        vals = np.zeros((len(b), len(th), 3, m))
        grads = np.zeros((len(b), len(th), 3, 3, m))
        for j, fld in enumerate(phis):
            v = fld.physical(b, th)
            for c in range(3):
                vals[:, :, c, j] = v[c]
            G = fld.gradient(b, th, weighted=False)
            for k, key in enumerate(KEYS):
                i, l = divmod(k, 3)
                grads[:, :, i, l, j] = G[key]
                sup_comp[j, k] = max(sup_comp[j, k], float(np.abs(G[key]).max()))
        sup_val = np.maximum(sup_val, np.sqrt((vals ** 2).sum(2)).max((0, 1)))
        # pointwise operator norm of each gradient matrix
        sv = np.linalg.svd(np.moveaxis(grads, -1, 2), compute_uv=False)  # (b, t, m, 3)
        sup_op = np.maximum(sup_op, sv[..., 0].max((0, 1)))
        sup_fro = np.maximum(sup_fro, np.sqrt((grads ** 2).sum((2, 3))).max((0, 1)))
        # finite-rank pointwise maps
        PG = vals @ Gh                       # (b, t, 3, m)
        lam_inf = np.linalg.eigvalsh(PG @ np.swapaxes(PG, -1, -2))[..., -1]
        i = np.unravel_index(np.argmax(lam_inf), lam_inf.shape)
        if lam_inf[i] > gu_inf ** 2:
            gu_inf = float(np.sqrt(lam_inf[i]))
            arg_inf = [float(b[i[0]]), float(th[i[1]])]
        D = grads.reshape(len(b), len(th), 9, m) @ Gh   # (b, t, 9, m)
        lam_g = np.linalg.eigvalsh(D @ np.swapaxes(D, -1, -2))[..., -1]
        i = np.unravel_index(np.argmax(lam_g), lam_g.shape)
        if lam_g[i] > gu_grad ** 2:
            gu_grad = float(np.sqrt(lam_g[i]))
            arg_grad = [float(b[i[0]]), float(th[i[1]])]
        print("rows", start, "t", round(time.time() - t0, 1), flush=True)
    hb, ht = beta_all[1] - beta_all[0], th[1] - th[0]
    infl = 1 - ((hb * 1210) ** 2 + (ht * 610) ** 2) / 8
    out = {
        "mesh": [nb + 1, nt + 1],
        "bernstein_factor_degrees_1210_610": infl,
        "sup_grad_op": sup_op.tolist(),
        "sup_grad_frobenius": sup_fro.tolist(),
        "sup_value": sup_val.tolist(),
        "A_op_quadrant": float(np.sqrt((sup_op ** 2).sum())),
        "A_frobenius_quadrant": float(np.sqrt((sup_fro ** 2).sum())),
        "A_source_form_quadrant": float(np.sqrt((sup_comp ** 2).sum())),
        "sqrt_sum_sup_value_sq": float(np.sqrt((sup_val ** 2).sum())),
        "GU_inf_quadrant": gu_inf, "GU_inf_argmax_beta_theta": arg_inf,
        "GU_grad_frobenius_quadrant": gu_grad, "GU_grad_argmax_beta_theta": arg_grad,
        "loose_GU_inf": float(np.sqrt(np.linalg.eigvalsh(Gq)[-1] * (sup_val ** 2).sum())),
        "loose_GU_grad": float(np.sqrt(np.linalg.eigvalsh(Gq)[-1] * (sup_fro ** 2).sum())),
        "time_s": round(time.time() - t0, 1),
    }
    Path(sys.argv[3]).write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
