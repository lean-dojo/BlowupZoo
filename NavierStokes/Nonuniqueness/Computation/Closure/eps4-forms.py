#!/usr/bin/env python3
"""Forms of the angle bound eps4 for the shifted pencil (float64, untrusted).

For the shift delta of the compensation (A_delta = A + delta M on the ball modes, B the
energy Gram, C the eig.mat coefficients, Lambda the eigenvalues of eig.mat) the residual
coefficients are R = (A_delta C - B C Lambda) Lambda^-1 and w_j = |r_j|_E / lambda_j. The
script reports, for both parities,

* the Loewner (operator) form sqrt(lambda_max(G_E^-1/2 R^T B^-1 R G_E^-1/2));
* the norm form |w| / sqrt(lambda_min(G_E)) (Cauchy-Schwarz and b^T G_E b >= lambda_min |b|^2);
* the entrywise form sqrt(w^T |G_E^-1| w);
* the vector form sqrt(w^T G_E^-1 w) of Lemma 2, for comparison;

together with lambda_min(G_E) and |I - G_E|. The mode matrices are those of ball-capture.py.

Usage: eps4-forms.py DATA_DIR OUT_JSON [DELTA]
"""

import importlib.util
import json
import sys
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import closure_fields as cf  # noqa: E402

spec = importlib.util.spec_from_file_location("ball_capture", HERE / "ball-capture.py")
bc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bc)


def forms(A, M, B, C, lam, delta):
    Ad = A + delta * np.diag(M)
    Rr = (Ad @ C - B @ C @ np.diag(lam)) / lam[None, :]
    Binv = 1.0 / np.diag(B)
    GE = C.T @ B @ C
    GE = (GE + GE.T) / 2
    wE, VE = np.linalg.eigh(GE)
    GEm = VE @ np.diag(wE ** -0.5) @ VE.T
    GEinv = VE @ np.diag(1.0 / wE) @ VE.T
    w = np.sqrt(np.einsum("kj,k,kj->j", Rr, Binv, Rr))
    loewner = float(np.sqrt(np.linalg.eigvalsh(GEm @ (Rr.T @ (Binv[:, None] * Rr)) @ GEm)[-1]))
    return {"delta": delta, "loewner": loewner,
            "norm_form": float(np.linalg.norm(w) / np.sqrt(wE[0])),
            "entrywise_form": float(np.sqrt(w @ np.abs(GEinv) @ w)),
            "paper_vector_form": float(np.linalg.norm(GEm @ w)),
            "lambda_min_GE": float(wE[0]), "norm_I_minus_GE": float(np.max(np.abs(1 - wE))),
            "w": [float(x) for x in w]}


def main():
    data, out = Path(sys.argv[1]), Path(sys.argv[2])
    delta = float(Fr(sys.argv[3])) if len(sys.argv) > 3 else 1 / 5000
    Q = cf.load_Q(str(data / "approx_Q.mat"))
    rec = {"delta_Q": delta}
    for parity in ("even", "odd"):
        basis = cf.BallBasis(str(data / "bessel_zeros.mat"), parity)
        lam, C = cf.load_eig(str(data / "eig.mat"))[parity]
        A, M = bc.mode_matrix(basis, Q)
        A = (A + A.T) / 2
        B = np.diag(M * ((basis.alpha / cf.R_BALL) ** 2 + cf.ETA2))
        rec[parity] = forms(A, M, B, C, lam, delta)
        print(parity, {k: v for k, v in rec[parity].items() if k != "w"}, flush=True)
    out.write_text(json.dumps(rec, indent=1))


if __name__ == "__main__":
    main()
