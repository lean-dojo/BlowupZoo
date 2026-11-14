#!/usr/bin/env python3
"""Capture constants of the ball pencil (A, B) for other numbers of captured modes (float64).

Section 6.3 captures every eigenvalue of the ball pencil above 0.46. For m captured modes this
script reports, at the shift delta_Q = 1/5000 of the closure study, the constants of
Closure/ball-capture.py (K6 on the Q_delta-orthogonal complement, eps4 in Loewner and norm form)
and, with the rounding rules of closure-route.py and the frozen parameters (K6 up(+3e-4, 4 digits),
eps4 up(1.05 x norm form, 3 digits)), M1 = K5 + K6 / (1 - eps4^2) and 1 - M1. For the odd counts it
adds the determinant-route quantities of closure-route.py at the radii and pointwise map norms of
the rerun of the closure study (ROUTE_JSON): c = down((1/4 - eta1 - M2) / (1 - M1), 3), eps_det (the
constant 4387/10000 of l4_ladyzhenskaya_gradient, tight maps) and the t_G windows for delta = 0 and
1/100. M2 uses the odd p0 of ROUTE_JSON (its term eps3 p0 / (1 - eps3) is about 1e-6).

Usage: capture-count.py DATA_DIR ROUTE_JSON OUT_JSON
"""

import importlib.util
import json
import math
import sys
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "Closure"))
import assemble as asm  # noqa: E402
import besselbasis as bb  # noqa: E402
import closure_fields as cf  # noqa: E402


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


bc = load("ball_capture", HERE.parent / "Closure" / "ball-capture.py")
e4 = load("eps4_forms", HERE.parent / "Closure" / "eps4-forms.py")
cr = load("closure_route", HERE.parent / "Closure" / "closure-route.py")

DELTA = Fr(1, 5000)
K5 = (Fr(9, 2) + DELTA) / (Fr(1, 200) + Fr(100 ** 2, 32 ** 2))
COUNTS = {"even": (17, 18, 19, 20, 21), "odd": (23, 24, 25, 26, 27)}


def main():
    data, route_path, out = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
    route = json.loads(route_path.read_text())
    det = route["iv_determinant_route"]
    maps = route["iii_finite_rank_maps"]
    r0, r1 = Fr(det["r0"]), Fr(det["r1"])
    gui, gug = Fr(maps["GU_inf"]), Fr(maps["GU_grad_frobenius"])
    odd = route["ii_shifted_compensation"]["odd"]
    M2o_route, M1o_route = Fr(odd["M2"]), Fr(odd["M1"])
    p_term = M2o_route - Fr(1, 200) * M1o_route
    Q = cf.load_Q(str(data / "approx_Q.mat"))
    rec = {"delta_Q": str(DELTA), "K5": str(K5), "rule": [1600, 800]}
    for parity in ("even", "odd"):
        S = bb.Sector(str(data / "bessel_zeros.mat"), parity)
        A, M = asm.assemble(S, Q, 1600, 800)
        Bd = ((S.alpha / bb.R_BALL) ** 2 + bb.ETA2) * M
        Bh = 1 / np.sqrt(Bd)
        w, U = np.linalg.eigh(Bh[:, None] * A * Bh[None, :])
        w, U = w[::-1], U[:, ::-1]
        rows = []
        for m in COUNTS[parity]:
            C = Bh[:, None] * U[:, :m]
            lam = w[:m]
            c = bc.constants(A, M, np.diag(Bd), C, lam, float(DELTA), 4.5)
            f = e4.forms(A, M, np.diag(Bd), C, lam, float(DELTA))
            K6 = cr.up(c["K6_exact"] + 3e-4)
            eps4 = cr.up(f["norm_form"] * 1.05, 3)
            M1 = K5 + K6 / (1 - eps4 ** 2)
            extra = {}
            if parity == "odd":
                a_o = Fr(1, 4) - Fr(199, 1000) - (Fr(1, 200) * M1 + p_term)
                c_ = cr.down(float(a_o / (1 - M1)), 3)
                cf_ = float(c_)
                CL = float(Fr(4387, 10000))
                kap = 0.25 ** 0.25 * 0.75 ** 0.75 * cf_ ** -0.25
                u1 = math.sqrt(CL) * float(r0) ** 0.25 * float(r1) ** 0.75 * math.sqrt(CL * kap) + CL * kap * float(r1)
                u2 = float(gui) * float(r0) / math.sqrt(cf_) + float(gug) * float(r0) / cf_
                eps_det = cr.up((u1 + u2) * 1.01, 3)
                extra = {"c": str(c_), "eps_det": str(eps_det),
                         "tG_window_delta_0": float((1 - M1) / eps_det),
                         "tG_window_delta_0.01": float((1 - M1 - Fr(1, 100)) / eps_det)}
            rows.append({"m": m, "lambda_m": float(w[m - 1]), "lambda_m_plus_1": float(w[m]),
                         "rule_lambda_ge_0.46": bool(w[m - 1] >= 0.46 > w[m]),
                         "K6_shifted_float": c["K6_exact"], "eps4_loewner": f["loewner"],
                         "eps4_norm_form": f["norm_form"], "K6": str(K6), "eps4": str(eps4),
                         "M1": float(M1), "one_minus_M1": float(1 - M1), **extra})
            print(parity, json.dumps(rows[-1]), flush=True)
        rec[parity] = rows
    out.write_text(json.dumps(rec, indent=1) + "\n")


if __name__ == "__main__":
    main()
