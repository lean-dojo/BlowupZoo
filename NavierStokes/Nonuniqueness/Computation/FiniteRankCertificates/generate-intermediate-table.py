#!/usr/bin/env python3
"""Writes the intermediate table of the residual Gram certificate (float fit, untrusted).

For every stored even field j the target is q_j = Q psi-bar_j (the closure study's ball modes and
compensation in the Lean frame, zero outside B(0, 32)) in the weighted frame components
T_k = sin(beta) / cos(beta)^2 <frame_k, q_j>. The table is the weighted L^2 projection of T on
cos(2m beta), m <= 300, times cos(2l theta), sin(2l theta), sin((2l+1) theta), l < 150, for the
radial, polar and swirl components, computed on the split rule of the closure study (Gauss
1400 + 800 in beta, split at arctan(32/22); theta nodes k pi/1600 with the sine weights) and
rounded to 2^-30. Any table is valid in the certificate; this one makes both energies of
`even_residual_gram_of_split` of the size of the residual.

Output: --out DIR/intermediate-table-c<k>.hex for k = 0, 1, 2 (hex_rows%: row m holds the 19 x 150
entries of field a, mode l in slot 150 a + l, as integers on 2^-30). The report on stdout gives,
per field and in total, the float energies against the frozen operator field a_j (Lean units,
Euclidean volume / 4 pi): int |a_j - P_j|^2, int |q_j - P_j|^2 and its part outside B(0, 32).

Usage: generate-intermediate-table.py --data SOURCE_DATA --out DIR
(SOURCE_DATA holds bessel_zeros.mat and approx_Q.mat of the source repository; numpy with at most
four threads.)
"""
import argparse
import importlib.util
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
COMP = HERE.parent
K, LT, E = 300, 149, 30
FIELDS = 19


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--data", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    argv, sys.argv = sys.argv, ["x"]
    frf = load(COMP / "FiniteRank" / "finite-rank-fields.py", "frf")
    sys.argv = argv
    hexw = load(COMP / "CaptureCertificates" / "capture_hex.py", "capture_hex")
    cf, bi = frf.cf, frf.ball_input
    eig = str(COMP / "BallEigenpairs" / "results" / "eig-besselbasis.mat")
    bi.use_frame("lean")
    bi.use_eigen(eig)
    rp = COMP / "RefinedProfile" / "Data"
    prov = json.loads((rp / "provenance.json").read_text())

    def words(name):
        rec = prov["arrays"][name]
        t = (rp / f"{name}.hex").read_text().strip()
        return np.frombuffer(bytes.fromhex(t), dtype=">f8").astype(np.float64).reshape(
            tuple(rec["shape"]))

    U = cf.SpectralField({k: words(k) for k in ("u1", "u2", "u3", "p")}, 2, float(prov["scale"]))
    phis = frf.closure_even_fields()
    _, V = cf.load_eig(eig)["even"]
    basis = cf.BallBasis(str(Path(args.data) / "bessel_zeros.mat"), "even")
    Q = cf.load_Q(str(Path(args.data) / "approx_Q.mat"))
    t0 = time.time()
    beta, wb, inner = cf.beta_split_rule(1400, 800)
    th, wt = cf.theta_rule(800)
    SU, GU = U.series(beta, th), U.gradient(beta, th, weighted=True)
    b_in = beta[inner]
    rho = cf.SCALE * np.tan(b_in) / cf.R_BALL
    qpsi = cf.apply_Q(cf.eval_Q(Q, rho, th), basis.combine(rho, th, V))
    wgt = (np.tan(b_in) / np.cos(b_in))[:, None]
    qf = cf.QUADRANT_FROM_CODE * cf.SCALE
    sb, st = np.sqrt(wb)[:, None], np.sqrt(wt)[None, :]

    def norm2(f):
        return sum(float(np.sum(qf * (sb * fc * st) ** 2)) for fc in f)

    k = np.arange(K + 1)
    l = np.arange(LT + 1)
    Bb = np.cos(np.outer(beta, 2 * k))
    Bt = [np.cos(np.outer(th, 2 * l)), np.sin(np.outer(th, 2 * l)), np.sin(np.outer(th, 2 * l + 1))]
    pb = np.linalg.pinv(sb * Bb, rcond=1e-13)
    pt = [np.linalg.pinv(st.T * B, rcond=1e-13) for B in Bt]
    C = np.zeros((FIELDS, 3, K + 1, LT + 1), dtype=np.int64)
    tot = {"aP": 0.0, "qP": 0.0, "ext": 0.0}
    for j in range(FIELDS):
        fld = phis[j]
        q = [np.zeros((len(beta), len(th))) for _ in range(3)]
        for c in range(3):
            q[c][inner, :] = qpsi[c][:, :, j] * wgt
        lin = fld.linear(beta, th)
        conv = [x + y for x, y in zip(cf.transport(SU, fld.gradient(beta, th, weighted=True)),
                                      cf.transport(fld.series(beta, th), GU))]
        a = [lin[c] - conv[c] for c in range(3)]
        P = []
        for c in range(3):
            coef = pb @ (sb * q[c] * st) @ pt[c].T
            C[j, c] = np.rint(coef * 2.0 ** E).astype(np.int64)
            P.append(Bb @ (C[j, c] / 2.0 ** E) @ Bt[c].T)
        aP = norm2([a[c] - P[c] for c in range(3)])
        qP = norm2([q[c] - P[c] for c in range(3)])
        ext = sum(float(np.sum(qf * (sb * P[c] * st)[~inner] ** 2)) for c in range(3))
        tot["aP"] += aP
        tot["qP"] += qP
        tot["ext"] += ext
        print(json.dumps({"j": j, "aP": aP, "qP": qP, "ext": ext}), flush=True)
    bound = (np.sqrt(tot["aP"]) + np.sqrt(tot["qP"])) ** 2
    print(json.dumps({"total": tot, "bound": bound, "gamma": 1 / 347500,
                      "max_bits": int(np.abs(C).max()).bit_length(),
                      "seconds": round(time.time() - t0, 1)}))
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    for c in range(3):
        rows = [[int(C[j, c, m, ll]) for j in range(FIELDS) for ll in range(LT + 1)]
                for m in range(K + 1)]
        hexw.write_rows(str(out / f"intermediate-table-c{c}.hex"), rows)


if __name__ == "__main__":
    main()
