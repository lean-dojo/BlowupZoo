"""Shared illustrative background and pulse solver for the Chapter 24 figures (NS paper, Section 7).

Not a figure. The background numbers are illustrative: F0 = 1 and g0 = (R F_R, G_R) = (-3, 1),
which corresponds to a = 3, b_s = 1, v_s = 10/3 in (4.11) and (4.20). Then
lambda0^2 = -2 F0 N_theta (2 F0 N_theta + |g0|) = 2.4 and c0 = lambda0 / (2 F0 N_theta) = -0.8165.
We take u* = 1, eps k^2 = 1 and pulse length L_s = 60 (the paper has L_s of order S* = l^2).
"""
import numpy as np
from scipy.integrate import solve_ivp, quad

F0 = 1.0
g0 = np.array([-3.0, 1.0])                 # (R F_R, G_R), components (theta, z)
N = g0 / np.linalg.norm(g0)
Kt = np.array([-N[1], N[0]])               # quarter turn K = (-N_z, N_theta)
lam0 = np.sqrt(-2 * F0 * N[0] * (2 * F0 * N[0] + np.linalg.norm(g0)))
c0 = lam0 / (2 * F0 * N[0])
ustar = 1.0
epsk2 = 1.0
Ls = 60.0
Bs = np.sqrt(lam0 / (epsk2 * (1 + ustar ** 2) ** 1.5))
Ac = -c0 * np.sqrt(1 + ustar ** 2)

Kmat = np.array([[0.0, -2 * F0, 0.0],
                 [2 * F0 + g0[0], 0.0, 0.0],
                 [g0[1], 0.0, 0.0]])           # (7.6), components (r, theta, z)


def s_of(v, sigma):
    return sigma * (ustar / 2 + ustar * v / Ls)   # (7.2)


def tangential_normal(sigma):
    """(p/R0, p_z) = B_s (K - sigma u* g0 / (L_s |g0|^2)), before rounding."""
    return Bs * (Kt - sigma * ustar * g0 / (Ls * g0 @ g0))


def n_phi(v, sigma):
    """(7.4) with frozen coefficients: n = (x0 - v g0.(p/R, p_z), p/R, p_z)."""
    tan = tangential_normal(sigma)
    x0 = sigma * Bs * ustar / 2
    return np.array([x0 - v * (g0 @ tan), tan[0], tan[1]])


def n_phi_prime(sigma):
    tan = tangential_normal(sigma)
    return np.array([-(g0 @ tan), 0.0, 0.0])


def A_phi(v, sigma):
    n = n_phi(v, sigma)
    return -Kmat + np.outer(n, n @ Kmat - n_phi_prime(sigma)) / (n @ n)   # (7.6)


def lam(v, sigma=1):
    return lam0 / np.sqrt(1 + s_of(v, sigma) ** 2)                        # (7.10)


def dref(v, sigma=1):
    return epsk2 * Bs ** 2 * (1 + s_of(v, sigma) ** 2)                    # (7.11)


def logP(v):
    """log of (7.12), integrated from L_s/2."""
    v = np.atleast_1d(v)
    return np.array([quad(lambda w: lam(w) - dref(w), Ls / 2, x)[0] for x in v])


def frame(v, sigma):
    """U = [e_r - s_a K_a, N_a] and B = U M of (7.7), (7.8)."""
    n = n_phi(v, sigma)
    tan = n[1:]
    Ka = tan / np.linalg.norm(tan)
    Na = np.array([Ka[1], -Ka[0]])
    sa = n[0] / np.linalg.norm(tan)
    u1 = np.array([1.0, -sa * Ka[0], -sa * Ka[1]])
    u2 = np.array([0.0, Na[0], Na[1]])
    s = s_of(v, sigma)
    M = np.array([[1.0, 1.0], [c0 * np.sqrt(1 + s * s), -c0 * np.sqrt(1 + s * s)]])
    return np.column_stack([u1, u2]), np.column_stack([u1, u2]) @ M, sa, Ka, Na


def pulse(sigma, v_eval):
    """Lemma 7.4: t' = A_Phi t - d t with t(0) = B(0) (P(0), 0)."""
    P0 = np.exp(logP(0.0)[0])
    _, B0, *_ = frame(0.0, sigma)
    t0 = B0 @ np.array([P0, 0.0])

    def rhs(v, t):
        n = n_phi(v, sigma)
        return A_phi(v, sigma) @ t - epsk2 * (n @ n) * t

    sol = solve_ivp(rhs, (0, Ls), t0, t_eval=v_eval, rtol=1e-10, atol=1e-16, method="DOP853")
    return sol.y.T


def xy(t, v, sigma):
    U, _, sa, Ka, Na = frame(v, sigma)
    x = t @ U[:, 0] / (U[:, 0] @ U[:, 0])
    y = t @ U[:, 1]
    return x, y


def larger_text():
    """Type sizes for the Chapter 24 figures, set after figstyle.setup() so that the text stays
    legible when the reader shrinks a 1800 px figure to a 700 px column."""
    import matplotlib.pyplot as plt
    plt.rcParams.update({
        "font.size": 12,
        "axes.titlesize": 13,
        "axes.labelsize": 12.5,
        "xtick.labelsize": 11.5,
        "ytick.labelsize": 11.5,
        "legend.fontsize": 11.5,
    })
