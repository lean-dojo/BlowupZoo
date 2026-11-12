#!/usr/bin/env python3
"""The residual certificate of a shifted family (PSD split through the shifted tables).

The adaptation of `../Determinant/residual-certificate.py` to the shifted families of the
eigenvalue bracket (`Shifted.shiftedResidual_pairing_le`). The split runs through the
intermediate fields X_j = 4 kappa_j c (T_{Q_j} + mu B_j), c = -(4 pi)^(-1/2):

  * the Gram matrix of S - X is 16 kappa_a kappa_b c^2 times the Gram matrix of the residuals
    of the stored fields less their tables, whose enclosure (center 4 pi 22^3 C_ab / 2^80,
    radius 4 pi 22^3 E_ab, the shape of `Shifted.residualGram_enclosure`) is the input:
    A_ab = round(16 k_ab 22^3 C_ab / 2^80) at 2^-60, k_ab the midpoint of [kLo, kHi] (the range of
    kappa_a kappa_b, from the square-root bounds of the route), within 2^-50 of both ends, and
    epsA = max_ab 16 kHi_ab 22^3 E_ab + 2^-50 (rounded up at 2^-60);
  * beta = (1 + 1/200) beta0 + 201 (4/pi) 26 R (epsilon = 1/200 in Young's inequality) with
    beta0 = resBetaNum / 2^60 the bound of the route at mu = 0 and
    R = pi^3 22^3 / 4 * 3 * 301 * 150 * 2^-72 the energy bound of the remainder fields
    (`Shifted.<TAG>.integral_norm_remainderField_sq_le`), so that
    (4/pi) R = pi^2 22^3 * 135450 * 2^-72, bounded with pi <= 4: beta = SHIFTED_BETA_NUM / 2^60
    (`Shifted.shiftedBetaNum`);
  * R = 9 (A + 25 epsA 1) + (9/8) beta 1 at 2^-63 (t = 8), Q = Q + 25 eQ 1 at 2^-30 (the dual Gram
    of the route), and the sandwich certificate g R - R Q R >= 0 (stored product RQ, dense LDL^T
    factor) gives the residual bound with g_R = g / omega and delta = sqrt(g) / omega,
    omega = 0.493 (`Frozen.energyWeight`).

Input: Data/<TAG>/residual-inputs.json with "gram_center" (the 2^-80 numerators C_ab of the
centers, a <= b used) and "weighted_radius" (the bound `resEpsA` of `residual-final.py`, at least
16 kHi_ab 22^3 E_ab for every pair, as "p/q"), and
`../Determinant/Data/amplification-certificate.json`. With --dry-run the inputs are those of the
route at mu = 0 scaled to the stored fields (C / 16, weighted radius 2^-29): a proxy of the size of
delta, not a certificate.

Output (with --write): Data/<TAG>/residual-certificate.json with A, epsANum, betaNum, RQ, L, d,
gnum, gamma and delta (sqrt(g) / omega rounded up at 10^-5, below the residual budget
1 - theta - eps t of the bracket). Without --write the script recomputes the data and compares
it with the file on disk. On the stored families delta is 27/2000 (Lower, budget 0.017055) and
169/12500 (Upper, budget 0.014694).

Usage: residual-certificate.py --tag Lower|Upper [--write] [--dry-run]
"""
import argparse, importlib.util, json, math
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("dc", HERE.parent / "Determinant" /
                                              "determinant-certificates.py")
dc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(dc)

M = 25
SA, SR, SQ, GAMMA = 60, 63, 30, 40
RES_BETA_NUM = 4611686018428          # `Eigenvalue.resBetaNum`, beta0 = RES_BETA_NUM / 2^60
EPS_ROUND = Fr(1, 2 ** 50)
PI_HI = Fr(4)
REMAINDER = PI_HI ** 2 * 22 ** 3 * 3 * 301 * 150 / 2 ** 72   # >= (4 / pi) R
OMEGA = Fr(493, 1000)
SHIFTED_BETA_NUM = 4664187071105   # `Shifted.shiftedBetaNum`
# The residual budgets 1 - θ - ε t of the bracket (`Frozen.oddCapture`, `epsSharp`, the
# amplification bounds 3329 and 3431): the rounded δ must lie strictly below them.
ODD_CAPTURE = Fr(5448501589, 57887826525)
EPS_SHARP = Fr(463, 20000000)
BUDGET = {"Lower": ODD_CAPTURE - EPS_SHARP * 3329, "Upper": ODD_CAPTURE - EPS_SHARP * 3431}


def inputs(tag, dry_run):
    amp = json.loads((HERE.parent / "Determinant/Data/amplification-certificate.json").read_text())
    if dry_run:
        G = json.loads((HERE.parent / "Determinant/Data/residual-inputs.json").read_text())
        return [[Fr(v, 16) for v in r] for r in G["gram_center"]], None, amp
    G = json.loads((HERE / "Data" / tag / "residual-inputs.json").read_text())
    return [[Fr(v) for v in r] for r in G["gram_center"]], Fr(G["weighted_radius"]), amp


def certificate(tag, dry_run=False):
    C, weighted_radius, amp = inputs(tag, dry_run)
    s_lo, s_hi, Q, eQ = amp["sLo"], amp["sHi"], amp["Q"], amp["eQ"]
    A = [[0] * M for _ in range(M)]
    for a in range(M):
        for b in range(M):
            x = 16 * Fr(22 ** 3) * C[min(a, b)][max(a, b)] / 2 ** 80
            k_lo = Fr(2 ** 80, s_hi[a] * s_hi[b])
            k_hi = Fr(2 ** 80, s_lo[a] * s_lo[b])
            A[a][b] = round((k_lo + k_hi) / 2 * x * 2 ** SA)
            assert max(abs(k_lo * x - Fr(A[a][b], 2 ** SA)),
                       abs(k_hi * x - Fr(A[a][b], 2 ** SA))) <= EPS_ROUND
    eps = Fr(1, 2 ** 29) if dry_run else weighted_radius
    eps_num = math.ceil((eps + EPS_ROUND) * 2 ** SA)
    beta = Fr(201, 200) * Fr(RES_BETA_NUM, 2 ** 60) + 201 * 26 * REMAINDER
    beta_num = math.ceil(beta * 2 ** SA)
    assert beta_num == SHIFTED_BETA_NUM
    R = dc.shift_diag([[72 * v for v in r] for r in A], 225 * 8 * eps_num + 9 * beta_num)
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
    n = math.floor(math.sqrt(g) / OMEGA * 10 ** 5)
    while g > (Fr(n, 10 ** 5) * OMEGA) ** 2:
        n += 1
    return {"A": A, "epsANum": eps_num, "betaNum": beta_num, "RQ": RQ, "L": L, "d": d,
            "gnum": gnum, "gamma": GAMMA, "delta": f"{n}/{10 ** 5}"}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tag", required=True, choices=sorted(BUDGET))
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    a = ap.parse_args()
    data = certificate(a.tag, a.dry_run)
    delta = Fr(data["delta"])
    print("g", data["gnum"] / 2 ** GAMMA, "delta", float(delta), "budget", float(BUDGET[a.tag]),
          "epsA", data["epsANum"] / 2 ** SA, "beta", data["betaNum"] / 2 ** SA)
    if a.dry_run:
        return
    assert delta < BUDGET[a.tag], "delta not below the residual budget"
    out = HERE / "Data" / a.tag / "residual-certificate.json"
    text = json.dumps(data)
    if a.write:
        out.write_text(text)
        print("wrote", out)
    else:
        same = out.exists() and json.loads(out.read_text()) == json.loads(text)
        print("data on disk", "agree" if same else "DIFFER")
        if not same:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
