"""Quadrature rules on the compactified quadrant [0, pi/2]^2 with the weight sin(theta).

The uniform exact rule is the tensor product of the endpoint-halved trapezoid rule in beta on N0
intervals and the rule in theta whose weights integrate cos(2 k theta) sin(theta) exactly for
k <= N1. It is exact for squares of fields whose beta frequencies all have one parity, such as
the stationary residual of the profile; residuals on the odd and even finite-rank sectors mix
both parities. The quarter rule integrates every trigonometric polynomial of degree below P/2
over [0, pi/2] from values at the full-period nodes 2 pi j / P, whatever the parities.
Gauss-Legendre rules on subintervals of beta handle integrands that are only piecewise smooth,
such as those involving the ball modes supported in r <= 32.
"""

import mpmath
import numpy as np

from ddarith import DD, dd_from_mpf, dd_matmul, dd_sum
from spectral_basis import Nodes


def exact_rule(N0, N1, dd=False):
    """Nodes and weights of the exact rule; in double-double if requested."""
    beta = Nodes.uniform(N0)
    theta = Nodes.uniform(N1)
    if not dd:
        wb = np.full(N0 + 1, np.pi / 2 / N0)
        wb[[0, -1]] /= 2
        k = np.arange(N1 + 1)
        hw = np.ones(N1 + 1)
        hw[[0, -1]] = 0.5
        wt = (2.0 / N1) * ((hw / (1 - 4.0 * k * k)) @ np.cos(2 * np.outer(k, theta.x))) * hw
        return beta, wb, theta, wt
    with mpmath.workdps(40):
        h = mpmath.pi / (2 * N0)
        wb = [h / 2 if j in (0, N0) else h for j in range(N0 + 1)]
        wt = []
        for n in range(N1 + 1):
            s = mpmath.mpf(0)
            for k in range(N1 + 1):
                c = mpmath.cospi(mpmath.mpf(2 * k * n) / (2 * N1)) / (1 - 4 * k * k)
                s += c / 2 if k in (0, N1) else c
            w = 2 * s / N1
            wt.append(w / 2 if n in (0, N1) else w)
        return beta, dd_from_mpf(wb), theta, dd_from_mpf(wt)


def quarter_rule(P, dd=False):
    """Nodes 2 pi j / P (j = 0 .. P-1) over the full period and weights w_j with
    sum_j w_j g(beta_j) = int_0^{pi/2} g for every trigonometric polynomial g of degree < P / 2,
    whatever the parity of its frequencies. The weights are
    w_j = (1/P) (pi/2 + 2 sum_{m=1}^{P/2-1} (sin(m pi/2) cos(m beta_j)
                                               + (1 - cos(m pi/2)) sin(m beta_j)) / m)."""
    if P % 4:
        raise ValueError("P must be a multiple of 4")
    nodes = Nodes(num=2 * np.arange(P), den=P)
    m = np.arange(1, P // 2)
    a = np.array([(0.0, 1.0, 0.0, -1.0)[k % 4] for k in m]) / m        # sin(m pi / 2) / m
    b = np.array([(0.0, 1.0, 2.0, 1.0)[k % 4] for k in m]) / m         # (1 - cos(m pi / 2)) / m
    if not dd:
        X = np.outer(nodes.x, m)
        w = (np.pi / 2 + 2 * (np.cos(X) @ a + np.sin(X) @ b)) / P
        return nodes, w
    with mpmath.workdps(40):
        A = dd_from_mpf([mpmath.mpf((0, 1, 0, -1)[k % 4]) / k for k in m])
        B = dd_from_mpf([mpmath.mpf((0, 1, 2, 1)[k % 4]) / k for k in m])
        half_pi = dd_from_mpf([mpmath.pi / 2])[0]
    S, C = nodes.sincos(m, dd=True)
    w = (dd_matmul(C, A.reshape(-1, 1)) + dd_matmul(S, B.reshape(-1, 1))).reshape(-1)
    w = (w * 2.0 + half_pi) / float(P)
    return nodes, w


def gauss_beta(splits):
    """Gauss-Legendre nodes and weights on consecutive beta intervals [(a, b, n), ...]."""
    xs, ws = [], []
    for a, b, n in splits:
        x, w = np.polynomial.legendre.leggauss(n)
        xs.append((a + b) / 2 + (b - a) / 2 * x)
        ws.append((b - a) / 2 * w)
    return Nodes(x=np.concatenate(xs)), np.concatenate(ws)


def weighted_sq(vals, wb, wt):
    """sum_ij wb_i wt_j sum_c vals_c[i, j]^2 (binary64)."""
    return float(sum(wb @ (v * v) @ wt for v in vals))


def weighted_inner(a, b, wb, wt):
    return float(sum(wb @ (x * y) @ wt for x, y in zip(a, b)))


def weighted_sq_dd(vals, wb, wt):
    """The same sum in double-double."""
    acc = None
    for v in vals:
        sq = v * v
        rows = dd_sum(sq * DD(np.broadcast_to(wt.hi[None, :], sq.shape),
                              np.broadcast_to(wt.lo[None, :], sq.shape)), axis=1)
        tot = dd_sum(rows * wb)
        acc = tot if acc is None else acc + tot
    return acc
