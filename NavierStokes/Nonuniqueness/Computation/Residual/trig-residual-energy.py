#!/usr/bin/env python3
"""Float64 evaluation of the residual tables of the published candidate.

Evaluates the closed forms of the residual tables (`eval_residualTrig` in Profile/ResidualTrig.lean
with the value lemmas `eval_drift`, `eval_convection_*`, `eval_radialLaplacian`,
`eval_angularLaplacian_*`, `eval_pressureGradient_*` of Profile/CompactifiedTrig.lean) from the
published words in Profile/Data,
at the nodes of the exact quadrant rule (trapezoid in beta with N = 606, sine rule in theta with
P = 612, as `TrigPoly2.integral_integral_sum_sq_mul_sin_eq_rule` needs for degrees
(1210, 610)), and forms the compactified residual energy
4 pi sum_j sum_n w_j w'_n sum_c r_c(beta_j, theta_n)^2 (`compactifiedResidualEnergy_eq_quadrant`).
The result is compared with the float value of the published candidate's residual energy recorded
in Computation/Closure/frozen.json, which was computed from the authors' residual operator.

Every factor is evaluated in its separable form: radial sines (or their quotients by sin beta)
times angular series (or their quotients by sin theta). Usage: trig-residual-energy.py
[--check] (exit 1 if the relative difference exceeds 1e-6).
"""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "..", "Profile", "Data")
FROZEN = os.path.join(HERE, "..", "Closure", "frozen.json")

M, L, SCALE = 300, 150, 22.0
N_BETA, P_THETA = 606, 612


def words(name, rows):
    text = open(os.path.join(DATA, name + ".hex")).read().split()
    raw = bytes.fromhex("".join(text))
    a = np.frombuffer(raw, dtype=">f8").astype(float)
    return a.reshape(rows, L)


def half_central_binomial(n):
    return float(np.prod([1.0 - 1.0 / (2.0 * (k + 1)) for k in range(n)]))


def even_conversion():
    """conv[l, j]: coefficient of cos(2 j theta) in P_{2(l+1)}(cos theta)."""
    conv = np.zeros((L, L + 1))
    for l in range(L):
        n = l + 1
        for j in range(0, min(n, L) + 1):
            conv[l, j] = (1.0 if j == 0 else 2.0) * half_central_binomial(n + j) * \
                half_central_binomial(n - j)
    return conv


def overwritten_polar(radial):
    """polarCoefficients: -(1/mu_l) div_mat(M, "01") applied to each radial column."""
    out = np.zeros((M + 1, L))
    for l in range(L):
        c = radial[:, l]
        d = np.zeros(M + 1)
        for m in range(M):
            d[m] += 1.5 * c[m]
            d[m + 1] += (m + 1) / 2.0 * c[m]
            if m >= 1:
                d[m - 1] -= m / 2.0 * c[m]
        mu = (2.0 * l + 2.0) * (2.0 * l + 3.0)
        out[:, l] = -d / mu
    return out


def radial_factors(beta, count):
    """sin((2m+1) b), its two derivatives, and sin((2m+1) b) / sin b (= 1 + 2 sum cos(2 i b))."""
    k = 2.0 * np.arange(count) + 1.0
    arg = np.outer(beta, k)
    s, c = np.sin(arg), np.cos(arg)
    quot = np.ones((len(beta), count))
    cum = np.zeros(len(beta))
    for m in range(1, count):
        cum = cum + 2.0 * np.cos(2.0 * m * beta)
        quot[:, m] = 1.0 + cum
    return s, c * k, -s * k * k, quot


def main():
    radial = words("u1", M)
    swirl = words("u3", M)
    pressure = words("p", M)
    conv = even_conversion()
    polar = overwritten_polar(radial)

    beta = np.arange(N_BETA + 1) * np.pi / (2 * N_BETA)
    theta = np.arange(P_THETA + 1) * np.pi / (2 * P_THETA)
    S, Cb = np.sin(beta)[:, None], np.cos(beta)[:, None]
    T, Ct = np.sin(theta)[None, :], np.cos(theta)[None, :]

    sr, sr1, sr2, er = radial_factors(beta, M + 1)
    # pressure radial cosines
    kp = 2.0 * np.arange(M) + 1.0
    cp, cp1 = np.cos(np.outer(beta, kp)), -np.sin(np.outer(beta, kp)) * kp

    j = np.arange(L + 1)
    cosj = np.cos(np.outer(2.0 * j, theta))            # cos(2 j theta)
    sinj = np.sin(np.outer(2.0 * j, theta))
    Y = conv @ cosj                                    # scalarAngularBasis
    Yt = -(conv * (2.0 * j)) @ sinj                    # d/dtheta
    Pol = (conv * (2.0 * j)) @ sinj                    # polarAngularBasis = -Y'
    Pol1 = (conv * (2.0 * j) ** 2) @ cosj
    Pol2 = -(conv * (2.0 * j) ** 3) @ sinj
    # sin(2 j theta) / sin theta = 2 sum_{i < j} cos((2i+1) theta), with derivatives
    odd = 2.0 * np.arange(L) + 1.0
    co, so = np.cos(np.outer(odd, theta)), np.sin(np.outer(odd, theta))
    tri = np.array([[2.0 if i < jj else 0.0 for i in range(L)] for jj in range(L + 1)])
    Kq = (conv * (2.0 * j)) @ tri                      # coefficients on cos((2i+1) theta)
    K, K1, K2 = Kq @ co, -(Kq * odd) @ so, -(Kq * odd ** 2) @ co
    lsw = 2.0 * np.arange(L) + 1.0
    ss, ss1, ss2 = np.sin(np.outer(lsw, theta)), np.cos(np.outer(lsw, theta)) * lsw[:, None], \
        -np.sin(np.outer(lsw, theta)) * lsw[:, None] ** 2
    D = np.ones((L, len(theta)))                       # sin((2l+1) t)/sin t
    cum = np.zeros(len(theta))
    for l in range(1, L):
        cum = cum + 2.0 * np.cos(2.0 * l * theta)
        D[l] = 1.0 + cum
    D1 = np.zeros_like(D)
    D2 = np.zeros_like(D)
    for l in range(1, L):
        i = np.arange(1, l + 1)
        D1[l] = -(2.0 * (2.0 * i)) @ np.sin(np.outer(2.0 * i, theta))
        D2[l] = -(2.0 * (2.0 * i) ** 2) @ np.cos(np.outer(2.0 * i, theta))
    cl = np.cos(np.outer(2.0 * np.arange(L), theta))
    cl1 = -np.sin(np.outer(2.0 * np.arange(L), theta)) * (2.0 * np.arange(L))[:, None]

    f = lambda R, A, Th: R @ A @ Th
    U0 = f(sr[:, :M], radial, Y); U0b = f(sr1[:, :M], radial, Y); U0bb = f(sr2[:, :M], radial, Y)
    U0t = f(sr[:, :M], radial, Yt)
    V0 = f(er[:, :M], radial, Y); V0t = f(er[:, :M], radial, Yt)
    Z0 = -f(er[:, :M], radial, K); Z0t = -f(er[:, :M], radial, K1)
    U1 = f(sr, polar, Pol); U1b = f(sr1, polar, Pol); U1bb = f(sr2, polar, Pol)
    U1t = f(sr, polar, Pol1)
    W1 = f(er, polar, K); W1t = f(er, polar, K1); W1tt = f(er, polar, K2)
    U2 = f(sr[:, :M], swirl, ss); U2b = f(sr1[:, :M], swirl, ss); U2bb = f(sr2[:, :M], swirl, ss)
    U2t = f(sr[:, :M], swirl, ss1)
    Q2 = f(sr[:, :M], swirl, D)
    W2 = f(er[:, :M], swirl, D); W2t = f(er[:, :M], swirl, D1); W2tt = f(er[:, :M], swirl, D2)
    P = f(cp, pressure, cl); Pb = f(cp1, pressure, cl); Pt = f(cp, pressure, cl1)
    s = SCALE

    def drift(U, Ub):
        return -0.5 * (S * Cb * U + S ** 2 * Ub)

    def lapr(U, Ub, Ubb):
        return (-3 * S * Cb ** 3 * U + (2 * Cb ** 4 - 2 * S ** 2 * Cb ** 2) * Ub +
                S * Cb ** 3 * Ubb) / s ** 2

    r0 = (drift(U0, U0b) + (S * Cb * U0 * (Cb * U0b - S * U0) +
          Cb * (U1 * U0t - U1 ** 2 - U2 ** 2)) / s - lapr(U0, U0b, U0bb) -
          Cb * (2 * Ct * Z0 + T * Z0t - 2 * V0 - 4 * Ct * W1 - 2 * T * W1t) / s ** 2 -
          (S * Cb * Pb - S ** 2 * P) / s)
    r1 = (drift(U1, U1b) + (S * Cb * U0 * (Cb * U1b - S * U1) +
          Cb * (U1 * U1t + U0 * U1 - Ct * U2 * Q2)) / s - lapr(U1, U1b, U1bb) -
          Cb * (-2 * T * W1 + 3 * Ct * W1t + T * W1tt + 2 * V0t) / s ** 2 - Pt / s)
    r2 = (drift(U2, U2b) + (S * Cb * U0 * (Cb * U2b - S * U2) +
          Cb * (U1 * U2t + U0 * U2 + Ct * U1 * Q2)) / s - lapr(U2, U2b, U2bb) -
          Cb * (-2 * T * W2 + 3 * Ct * W2t + T * W2tt) / s ** 2)

    h = np.ones(N_BETA + 1); h[[0, -1]] = 0.5
    wb = np.pi / (2 * N_BETA) * h
    k = np.arange(P_THETA + 1)
    hk = np.ones(P_THETA + 1); hk[[0, -1]] = 0.5
    wt = (2.0 / P_THETA) * hk * ((hk / (1 - 4.0 * k * k)) @ np.cos(2 * np.outer(k, theta)))
    energy = 4 * np.pi * wb @ (r0 ** 2 + r1 ** 2 + r2 ** 2) @ wt
    ref = json.load(open(FROZEN))["published_candidate"]
    rel = abs(energy - ref["energy_float"]) / ref["energy_float"]
    print(json.dumps({"energy": energy, "frozen_float_value": ref["energy_float"],
                      "relative_difference": rel, "bound": ref["residualEnergyBound"],
                      "max_abs_r": [float(np.abs(r).max()) for r in (r0, r1, r2)]}, indent=1))
    if "--check" in sys.argv and rel > 1e-6:
        sys.exit(1)


if __name__ == "__main__":
    main()
