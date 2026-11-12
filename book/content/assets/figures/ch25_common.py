"""Shared data for the Chapter 25 moment figures (NS paper, (8.24), (8.25), Lemma 8.7). Not a figure.

Illustrative choices: lambda = 0.3, a(eta) = 1, x0 = 1.2, d = 0.35. Patch power law (8.24):
G = 0, V = a x^(-1-2 lambda). Bumps eta_j(x) = a_j^(-1) eta0(x / a_j), a_j = e^(jd).
"""
import numpy as np

lam = 0.3
a = 1.0
d = 0.35
x = np.linspace(0.9, 3.0, 8001)
V = a * x ** (-1 - 2 * lam)


def eta0(x):
    u = (x - 1.1) / 0.2
    out = np.zeros_like(x)
    m = (u > 0) & (u < 1)
    out[m] = np.exp(-1 / (u[m] * (1 - u[m])))
    return out


aj = np.exp(d * np.arange(3))
bumps = np.array([eta0(x / aj[j]) / aj[j] for j in range(3)])
mom = lambda f: np.trapezoid(f, x)
mu = {p: mom(x ** p * eta0(x)) for p in (2, -2 - 2 * lam, -2 * lam, 1, 1 - 2 * lam)}
E = lambda p, j: np.exp(j * d * p)
A_theta = np.array([[mu[2] * E(2, j) for j in range(3)],
                    [2 * a * mu[-2 - 2 * lam] * E(-2 - 2 * lam, j) for j in range(3)],
                    [-a * mu[-2 * lam] * E(-2 * lam, j) for j in range(3)]])
A_z = np.array([[mu[1] * E(1, j) for j in range(2)],
                [a * mu[1 - 2 * lam] * E(1 - 2 * lam, j) for j in range(2)]])


def solve(P, Jt, Jz):
    """Lemma 8.7: (u) = A_theta^(-1)(0, -P, -Jz), (s) = A_z^(-1)(0, -Jtheta)."""
    u = np.linalg.solve(A_theta, [0.0, -P, -Jz])
    s = np.linalg.solve(A_z, [0.0, -Jt])
    return u @ bumps, s @ bumps[:2]


def five_rows(dv, gd, G=0.0):
    """Left sides of (8.25), with R = x in the q normalized patch."""
    R = x
    return np.array([mom(R ** 2 * dv), mom(R * gd), mom(2 * V / R * dv),
                     mom(R ** 2 * (G * dv + V * gd)), mom(2 * R * G * gd - R * V * dv)])
