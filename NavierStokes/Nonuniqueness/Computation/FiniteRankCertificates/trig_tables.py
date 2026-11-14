"""Two-variable trigonometric tables in the layout of Lean's `TrigPoly2` (float64, untrusted).

A table of degrees (Kb, Kt) is a dict {(i, j): array (Kb+1, Kt+1)} with i, j in {0, 1}:
coefficient (i, j, k, l) multiplies trig_i(k beta) trig_j(l theta), trig_0 = cos, trig_1 = sin.
The operations mirror PDE/Analysis/SpecialFunctions/Trigonometric/TrigPoly2*.lean and
Profile/CompactifiedTrig.lean (dbeta, dtheta, the coordinate products, the quotients by sin, the
operator tables), so moments and l1 norms computed here are those of the Lean tables.
"""
from fractions import Fraction

import numpy as np

KEYS = ((0, 0), (0, 1), (1, 0), (1, 1))


def zeros(kb, kt):
    return {key: np.zeros((kb + 1, kt + 1)) for key in KEYS}


def degrees(t):
    a = t[(0, 0)]
    return a.shape[0] - 1, a.shape[1] - 1


def resize(t, kb, kt):
    out = zeros(kb, kt)
    ob, ot = degrees(t)
    nb, nt = min(ob, kb), min(ot, kt)
    for key in KEYS:
        if np.any(t[key][nb + 1:, :]) or np.any(t[key][:, nt + 1:]):
            raise ValueError("resize would drop modes")
        out[key][:nb + 1, :nt + 1] = t[key][:nb + 1, :nt + 1]
    return out


def add(*ts):
    kb = max(degrees(t)[0] for t in ts)
    kt = max(degrees(t)[1] for t in ts)
    out = zeros(kb, kt)
    for t in ts:
        b, th = degrees(t)
        for key in KEYS:
            out[key][:b + 1, :th + 1] += t[key]
    return out


def scale(c, t):
    return {key: c * t[key] for key in KEYS}


def sub(a, b):
    return add(a, scale(-1.0, b))


def dbeta(t):
    kb, kt = degrees(t)
    k = np.arange(kb + 1)[:, None]
    return {(0, j): k * t[(1, j)] for j in (0, 1)} | {(1, j): -k * t[(0, j)] for j in (0, 1)}


def dtheta(t):
    kb, kt = degrees(t)
    l = np.arange(kt + 1)[None, :]
    return {(i, 0): l * t[(i, 1)] for i in (0, 1)} | {(i, 1): -l * t[(i, 0)] for i in (0, 1)}


def _mul_coord_axis(a_cos, a_sin, by_sin, axis):
    """Multiply the pair (cos part, sin part) along one axis by cos x (by_sin False) or sin x."""
    n = a_cos.shape[axis]
    shape = list(a_cos.shape)
    shape[axis] = n + 1
    c = np.zeros(shape)
    s = np.zeros(shape)

    def sl(x, lo, hi):
        idx = [slice(None)] * x.ndim
        idx[axis] = slice(lo, hi)
        return tuple(idx)

    # cos x cos kx = (cos (k+1)x + cos (k-1)x) / 2 ; cos x sin kx = (sin (k+1)x + sin (k-1)x) / 2
    # sin x cos kx = (sin (k+1)x - sin (k-1)x) / 2 ; sin x sin kx = (cos (k-1)x - cos (k+1)x) / 2
    if not by_sin:
        c[sl(c, 1, n + 1)] += a_cos / 2
        s[sl(s, 1, n + 1)] += a_sin / 2
        # k - 1 >= 0 for k >= 1
        c[sl(c, 0, n - 1)] += a_cos[sl(a_cos, 1, n)] / 2
        s[sl(s, 0, n - 1)] += a_sin[sl(a_sin, 1, n)] / 2
        # k = 0: cos(-x) = cos x, sin 0 = 0
        c[sl(c, 1, 2)] += a_cos[sl(a_cos, 0, 1)] / 2
    else:
        s[sl(s, 1, n + 1)] += a_cos / 2
        c[sl(c, 1, n + 1)] -= a_sin / 2
        s[sl(s, 0, n - 1)] -= a_cos[sl(a_cos, 1, n)] / 2
        c[sl(c, 0, n - 1)] += a_sin[sl(a_sin, 1, n)] / 2
        # k = 0: sin x cos 0 = sin x, i.e. -sin(-x)/2 = +sin x / 2
        s[sl(s, 1, 2)] += a_cos[sl(a_cos, 0, 1)] / 2
    # sin 0 column carries no function; keep it zero
    s[sl(s, 0, 1)] = 0
    return c, s


def mul_sinb(t, by_sin=True):
    kb, kt = degrees(t)
    out = zeros(kb + 1, kt)
    for j in (0, 1):
        c, s = _mul_coord_axis(t[(0, j)], t[(1, j)], by_sin, 0)
        out[(0, j)] += c
        out[(1, j)] += s
    return out


def mul_cosb(t):
    return mul_sinb(t, by_sin=False)


def mul_sint(t, by_sin=True):
    kb, kt = degrees(t)
    out = zeros(kb, kt + 1)
    for i in (0, 1):
        c, s = _mul_coord_axis(t[(i, 0)], t[(i, 1)], by_sin, 1)
        out[(i, 0)] += c
        out[(i, 1)] += s
    return out


def mul_cost(t):
    return mul_sint(t, by_sin=False)


def _div_sin_axis(a_sin, axis):
    """Quotient by sin x of a pure sine series along `axis`: sin(kx)/sin x as cosines."""
    n = a_sin.shape[axis]
    a = np.moveaxis(a_sin, axis, 0)
    out = np.zeros((max(n - 1, 1),) + a.shape[1:])
    # sin(kx)/sin x = sum_{m = k-1, k-3, ...} c_m cos(mx), c_0 = 1, else 2
    # suffix sums over the same parity
    acc = {0: np.zeros(a.shape[1:]), 1: np.zeros(a.shape[1:])}
    for m in range(n - 2, -1, -1):
        k = m + 1
        acc[k % 2] = acc[k % 2] + a[k]
        out[m] = (1.0 if m == 0 else 2.0) * acc[k % 2]
    return np.moveaxis(out, 0, axis)


def div_sinb(t):
    kb, kt = degrees(t)
    if np.any(t[(0, 0)]) or np.any(t[(0, 1)]):
        raise ValueError("div_sinb of a table with cosines in beta")
    out = zeros(max(kb - 1, 0), kt)
    for j in (0, 1):
        out[(0, j)] = _div_sin_axis(t[(1, j)], 0)[:kb, :]
    return out


def div_sint(t):
    kb, kt = degrees(t)
    if np.any(t[(0, 0)]) or np.any(t[(1, 0)]):
        raise ValueError("div_sint of a table with cosines in theta")
    out = zeros(kb, max(kt - 1, 0))
    for i in (0, 1):
        out[(i, 0)] = _div_sin_axis(t[(i, 1)], 1)[:, :kt]
    return out


def trig_matrix(freqs, x, kind):
    return np.cos(np.outer(x, freqs)) if kind == 0 else np.sin(np.outer(x, freqs))


def evaluate(t, beta, theta):
    """Values on the tensor grid beta x theta."""
    kb, kt = degrees(t)
    kbs, kts = np.arange(kb + 1), np.arange(kt + 1)
    out = np.zeros((len(beta), len(theta)))
    for (i, j) in KEYS:
        if t[(i, j)].any():
            out += trig_matrix(kbs, beta, i) @ t[(i, j)] @ trig_matrix(kts, theta, j).T
    return out


def moment(t, a, b):
    kb, kt = degrees(t)
    w = (np.arange(kb + 1)[:, None] ** a) * (np.arange(kt + 1)[None, :] ** b)
    return float(sum((np.abs(t[key]) * w).sum() for key in KEYS))


def l1(t):
    return moment(t, 0, 0)


# ---------------------------------------------------------------- the field tables

def even_cosine_coefficient(n, j):
    """Coefficient of cos(2 j theta) in P_{2n}(cos theta) (Lean evenCosineCoefficient)."""
    if j > n:
        return Fraction(0)

    def hcb(m):
        r = Fraction(1)
        for k in range(m):
            r *= 1 - Fraction(1, 2 * (k + 1))
        return r
    return (1 if j == 0 else 2) * hcb(n + j) * hcb(n - j)


def conversion_matrix(L):
    """conv[l, j] = evenAngularConversion L l j = evenCosineCoefficient (l + 1) j, float."""
    conv = np.zeros((L, L + 1))
    hc = [Fraction(1)]
    for k in range(2 * L + 2):
        hc.append(hc[-1] * (1 - Fraction(1, 2 * (k + 1))))
    for l in range(L):
        n = l + 1
        for j in range(min(n, L) + 1):
            conv[l, j] = float((1 if j == 0 else 2) * hc[n + j] * hc[n - j])
    return conv


def even_sine_polar_overwrite(radial):
    """Polar coefficients (M+1) x L: -(mu_l)^-1 times the "00" stencil applied to radial[:, l]."""
    M, L = radial.shape
    out = np.zeros((M + 1, L))
    for l in range(L):
        mu = (2 * l + 2) * (2 * l + 3)
        c = radial[:, l]
        d = np.zeros(M + 1)
        for m in range(M):
            d[m] += 1.5 * c[m]
            d[m + 1] += (2 * m + 3) / 4 * c[m]
            if m >= 1:
                d[m - 1] -= (2 * m + 1) / 4 * c[m]
        out[:, l] = -d / mu
    return out


def decaying_velocity_tables(radial, swirl, conv=None):
    """Lean DecayingTrig.{radial,polar,swirl}Table: degrees (2M + 2, 2L)."""
    M, L = radial.shape
    if conv is None:
        conv = conversion_matrix(L)
    polar = even_sine_polar_overwrite(radial)
    kb, kt = 2 * M + 2, 2 * L
    rad, pol, sw = zeros(kb, kt), zeros(kb, kt), zeros(kb, kt)
    # radial: sum_l sum_m sum_j a[m,l] conv[l,j] sin((2m+2) b) cos(2 j t)
    R = radial @ conv                      # (M, L+1): coefficient of sin((2m+2)b) cos(2jt)
    rad[(1, 0)][np.ix_(2 * np.arange(M) + 2, 2 * np.arange(L + 1))] = R
    jj = 2 * np.arange(L + 1)
    Pc = polar @ (conv * jj[None, :])      # (M+1, L+1): sin((2m+2)b) sin(2jt)
    pol[(1, 1)][np.ix_(2 * np.arange(M + 1) + 2, 2 * np.arange(L + 1))] = Pc
    sw[(1, 1)][np.ix_(2 * np.arange(M) + 2, 2 * np.arange(L) + 1)] = swirl
    return [rad, pol, sw]


def pressure_table(p):
    """CompactifiedTrig.pressureTable: cos((2m+1) b) cos(2 l t), degrees (2M + 1, 2L)."""
    M, L = p.shape
    t = zeros(2 * M + 1, 2 * L)
    t[(0, 0)][np.ix_(2 * np.arange(M) + 1, 2 * np.arange(L))] = p
    return t


def candidate_velocity_tables(radial, polar, swirl, conv=None):
    """CandidateTrig tables: sin((2m+1) b) families, degrees (2M + 1, 2L); polar overwritten."""
    M, L = radial.shape
    if conv is None:
        conv = conversion_matrix(L)
    kb, kt = 2 * M + 1, 2 * L
    rad, pol, sw = zeros(kb, kt), zeros(kb, kt), zeros(kb, kt)
    rad[(1, 0)][np.ix_(2 * np.arange(M) + 1, 2 * np.arange(L + 1))] = radial @ conv
    jj = 2 * np.arange(L + 1)
    pol[(1, 1)][np.ix_(2 * np.arange(M + 1) + 1, 2 * np.arange(L + 1))] = polar @ (conv * jj)
    sw[(1, 1)][np.ix_(2 * np.arange(M) + 1, 2 * np.arange(L) + 1)] = swirl
    return [rad, pol, sw]


def gradient_tables(s, U):
    """CompactifiedTrig.gradient s U i j (frame matrix of the derivative)."""
    cb, sb = mul_cosb, mul_sinb
    q0, q1, q2 = div_sinb(U[0]), div_sinb(U[1]), div_sinb(U[2])
    sw_bt = div_sint(q2)
    pol_bt = div_sint(q1)
    G = [[None] * 3 for _ in range(3)]
    for r in range(3):
        G[r][0] = scale(1 / s, cb(cb(sub(cb(dbeta(U[r])), sb(U[r])))))
    G[0][1] = scale(1 / s, cb(cb(sub(dtheta(q0), q1))))
    G[0][2] = scale(-1 / s, cb(cb(q2)))
    G[1][1] = scale(1 / s, cb(cb(add(dtheta(q1), q0))))
    G[1][2] = scale(-1 / s, cb(cb(mul_cost(sw_bt))))
    G[2][1] = scale(1 / s, cb(cb(dtheta(q2))))
    G[2][2] = scale(1 / s, add(cb(cb(q0)), cb(cb(mul_cost(pol_bt)))))
    return G
