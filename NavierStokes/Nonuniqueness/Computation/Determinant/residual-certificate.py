#!/usr/bin/env python3
"""The residual certificate of the frozen odd fields (PSD split with the summed energies).

Inputs: Data/residual-inputs.json (the Lean values of
`Shifted.gramCenter Shifted.Zero.residualGrams (min a b) (max a b)` at 2^-80, the centers of the residual Gram of the fields less their tables) and
Data/amplification-certificate.json (the square-root bounds sLo, sHi of the capture eigenvalues
at 2^-40 and the dual Gram midpoints Q at 2^-30 with radius eQ).

The split matrix of `residual_le_split_trace` with t = 8:
  R = 9 (A + 25 epsA 1) + (9/8) beta 1,
  A_ab = round(k_ab 22^3 c_ab / 2^80) at 2^-60 with k_ab the midpoint of [kLo, kHi],
  kLo = 2^80 / (sHi_a sHi_b), kHi = 2^80 / (sLo_a sLo_b) (the range of kappa_a kappa_b),
  epsA = 2^-29 + 2^-50 (the weighted Gram radius `resEpsA` and the error of A over the range),
  beta = BETA_NUM / 2^60, about 4e-6 (the bound of the summed energies of g - P),
so R has the numerators 72 A + (225 (2^34 + 2^13) + 9 BETA_NUM) 1 at 2^-63; and the dual Gram
bound Q + 25 eQ 1 at 2^-30. The sandwich certificate `g R - R Q R >= 0` (stored product RQ, dense
LDL^T factor) gives the residual bound with g_R = g / c and delta = sqrt(g) / c, c = 0.493.

Output (with --write): Data/residual-certificate.json with A, betaNum, RQ, L, d, gnum, gamma.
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
SA = 60
SR = 63
SQ = 30
GAMMA = 40
BETA_NUM = math.ceil(Fr(4, 10 ** 6) * 2 ** SA)
EPS_A2 = Fr(1, 2 ** 50)


def certificate():
    G = json.loads((HERE / "Data/residual-inputs.json").read_text())["gram_center"]
    amp = json.loads((HERE / "Data/amplification-certificate.json").read_text())
    s_lo, s_hi, Q, eQ = amp["sLo"], amp["sHi"], amp["Q"], amp["eQ"]
    A = [[0] * M for _ in range(M)]
    for a in range(M):
        for b in range(M):
            x = Fr(22 ** 3 * G[a][b], 2 ** 80)
            k_lo = Fr(2 ** 80, s_hi[a] * s_hi[b])
            k_hi = Fr(2 ** 80, s_lo[a] * s_lo[b])
            A[a][b] = round((k_lo + k_hi) / 2 * x * 2 ** SA)
            assert max(abs(k_lo * x - Fr(A[a][b], 2 ** SA)),
                       abs(k_hi * x - Fr(A[a][b], 2 ** SA))) <= EPS_A2
    R = dc.shift_diag([[72 * v for v in r] for r in A], 225 * (2 ** 34 + 2 ** 13) + 9 * BETA_NUM)
    AQ = dc.shift_diag(Q, M * eQ)
    Rf = np.array([[v / 2 ** SR for v in r] for r in R])
    Qf = np.array([[v / 2 ** SQ for v in r] for r in AQ])
    w, V = np.linalg.eigh(Qf)
    sq = V @ np.diag(np.sqrt(np.clip(w, 0, None))) @ V.T
    gstar = float(np.linalg.eigvalsh(sq @ Rf @ sq)[-1])
    gnum = int(math.ceil(gstar * 1.02 * 2 ** GAMMA))
    RQ = dc.matmul(R, AQ)
    S = GAMMA + 2 * SR + SQ
    Mn = [[gnum * R[i][j] * 2 ** (SR + SQ) - 2 ** GAMMA * sum(RQ[i][l] * R[l][j] for l in range(M))
           for j in range(M)] for i in range(M)]
    Mf = np.array([[float(Fr(v, 1 << S)) for v in r] for r in Mn])
    lam = np.linalg.eigvalsh((Mf + Mf.T) / 2)[0]
    assert lam > 0, lam
    L, d = dc.ldlt_factor(Mn, S, Fr(lam / 4))
    assert dc.ldlt_check(Mn, L, d, S, Fr(0))
    g = Fr(gnum, 2 ** GAMMA)
    c = Fr(493, 1000)
    assert g <= (c / 100) ** 2, "sqrt(g) / c > 1/100"
    return {"A": A, "betaNum": BETA_NUM, "RQ": RQ, "L": L, "d": d, "gnum": gnum, "gamma": GAMMA}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    a = ap.parse_args()
    data = certificate()
    out = HERE / "Data/residual-certificate.json"
    text = json.dumps(data)
    if a.write:
        out.write_text(text)
        print("wrote", out)
    else:
        same = out.exists() and json.loads(out.read_text()) == json.loads(text)
        print("data on disk", "agree" if same else "DIFFER")
    g = data["gnum"] / 2 ** GAMMA
    print("g", g, "delta", math.sqrt(g) / 0.493, "beta", data["betaNum"] / 2 ** SA)


if __name__ == "__main__":
    main()
