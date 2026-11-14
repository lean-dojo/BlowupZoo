#!/usr/bin/env python3
"""The amplification certificate of the frozen odd fields.

Inputs: Data/energy-center.json (the energy Gram centers of the frozen fields with the dual
weights, at 2^-30, enclosure radius 460: `frozenEnergy_enclosure`) and
Data/amplification-inputs.json (the Lean values of `Ball.oddGramCenterNum` at 2^-60, the ball
Gram of the compensated fields within 1e-6 + 2^-58 by `Ball.oddGram_mem`, and of
`Ball.oddCaptureEigenvalueRat`).

Output (with --write): Data/amplification-certificate.json with
  sLo, sHi   numerators at 2^-40 of rational bounds of the square roots of the capture eigenvalues,
  Q          the dual Gram midpoints `kappa_a kappa_b H_ab` at 2^-64, radius eQ,
  BAt, Lt, dt, gnum, gamma   the sandwich certificate `g B - B A B >= 0` of the determinant
             generator (`determinant-certificates.py`) for B = E + 25 eE 1, A = Q + 25 eQ 1.
Without --write the script recomputes the data and compares it with the file on disk.
"""
import argparse, importlib.util, json, math
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("dc", HERE / "determinant-certificates.py")
dc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(dc)

M = 25
S = 30
GAMMA = 30


def pair_index(a, b):
    return 25 * a - a * (a - 1) // 2 + (b - a)


def certificate():
    center = json.loads((HERE / "Data/energy-center.json").read_text())["center"]
    inp = json.loads((HERE / "Data/amplification-inputs.json").read_text())
    C = inp["gram_center"]
    mu = [Fr(x) for x in inp["capture_eigenvalue"]]
    E = [[center[pair_index(min(a, b), max(a, b))] * 2 ** (S - 30) for b in range(M)]
         for a in range(M)]
    eE = 460 * 2 ** S
    s_lo, s_hi = [], []
    for x in mu:
        r = math.isqrt(x.numerator * 2 ** 80 // x.denominator)
        while Fr(r, 2 ** 40) ** 2 > x:
            r -= 1
        while Fr(r + 1, 2 ** 40) ** 2 <= x:
            r += 1
        s_lo.append(r)
        s_hi.append(r + 1)
    e = Fr(1, 10 ** 6) + Fr(1, 2 ** 58)
    Q = [[0] * M for _ in range(M)]
    err = Fr(0)
    for a in range(M):
        for b in range(M):
            c = Fr(C[min(a, b)][max(a, b)], 2 ** 60)
            k_lo = Fr(2 ** 80, s_hi[a] * s_hi[b])
            k_hi = Fr(2 ** 80, s_lo[a] * s_lo[b])
            q = round((k_lo + k_hi) / 2 * c * 2 ** S)
            Q[a][b] = q
            err = max(err, max(abs(k_lo * c - Fr(q, 2 ** S)), abs(k_hi * c - Fr(q, 2 ** S))) +
                      k_hi * e)
    eQ = math.ceil(err * 2 ** S) + 1
    BE = dc.shift_diag(E, M * eE)
    AQ = dc.shift_diag(Q, M * eQ)
    Bf = dc.to_float([[Fr(v, 1 << S) for v in r] for r in BE])
    Af = dc.to_float([[Fr(v, 1 << S) for v in r] for r in AQ])
    wA, VA = np.linalg.eigh(Af)
    sA = VA @ np.diag(np.sqrt(np.clip(wA, 0, None))) @ VA.T
    gstar = float(np.linalg.eigvalsh(sA @ Bf @ sA)[-1])
    cert = dc.sandwich_certificate(BE, AQ, S, GAMMA, gstar * 1.02)
    g = Fr(cert["gnum"], 2 ** GAMMA)
    assert (Fr(1199) ** 2) * Fr(493, 1000) >= g, "1 + sqrt(g / c) > 1200"
    return {"sLo": s_lo, "sHi": s_hi, "Q": Q, "eE": eE, "eQ": eQ, "BAt": cert["BA"],
            "Lt": cert["L"], "dt": cert["d"], "gnum": cert["gnum"], "gamma": GAMMA}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    a = ap.parse_args()
    data = certificate()
    out = HERE / "Data/amplification-certificate.json"
    text = json.dumps(data)
    if a.write:
        out.write_text(text)
        print("wrote", out)
    else:
        same = out.exists() and json.loads(out.read_text()) == json.loads(text)
        print("data on disk", "agree" if same else "DIFFER")
    g = data["gnum"] / 2 ** GAMMA
    print("g", g, "t_G", 1 + math.sqrt(g / 0.493), "eQ", data["eQ"] / 2 ** S)


if __name__ == "__main__":
    main()
