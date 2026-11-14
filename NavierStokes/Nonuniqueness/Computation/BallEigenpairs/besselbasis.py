"""The divergence-free ball basis `besselBasis 32` on B(0, 32), evaluated in float64.

This module is untrusted numerics. It evaluates the Lean basis
`PDE.Fluid.Stokes.Ball.besselBasis 32 k l alpha` at the roots of the pinned table
bessel_zeros.mat, in the order of the mode index of the eigenvector tables (even sector:
meridional modes of even degree, then azimuthal modes of odd degree; odd sector: meridional
modes of odd degree, starting with the zero mode e_z at the root alpha = 0 of degree 1, then
azimuthal modes of even degree; every stored degree satisfies `Admissible k l := 1 <= l`).

Two independent evaluations are provided.

* Spherical form (`Sector.values`, `Sector.gradients`): with s = r / 32, the components in the
  frame (e_r, e_theta, e_phi) are, by `besselBasis_meridional_point` and
  `besselBasis_azimuthal_point`,
      meridional: (l A s^(l-1) + B j_l(alpha s) / s) P_l(cos theta) e_r
                  + (A s^(l-1) + B / (l (l + 1)) (alpha j_(l-1)(alpha s) - l j_l(alpha s) / s))
                    d/dtheta P_l(cos theta) e_theta,
      azimuthal:  sqrt(2 alpha / pi) j_l(alpha s) d/dtheta P_l(cos theta) e_phi,
      zero mode:  cos(theta) e_r - sin(theta) e_theta = e_z,
  with A = -(alpha^2 - (l + 2)(l - 1)) sqrt(2/pi) j_l(alpha) / alpha and
  B = (alpha^2 - l (l - 1)(l + 2)) sqrt(2/pi) / alpha.  The polar and azimuthal angular factor is
  +d/dtheta P_l(cos theta) = -sin(theta) P_l'(cos theta).
* Cartesian form (`cartesian_basis`): the definition of `mode R k l alpha` itself, with the zonal
  solid harmonic h_l(x) = |x|^l P_l(x_3 / |x|), B_m(t) = g_m(kappa sqrt t), g_m(x) = j_m(x) / x^m,
  kappa = alpha / R:
      meridional: l kappa^2 B_(l+1) h_l x + ((l + 1) B_l - kappa^2 |x|^2 B_(l+1) + b) grad h_l,
                  b = l ((l + 1) g_(l+1)(alpha) - alpha^2 g_(l+2)(alpha)),
      azimuthal:  B_l (x cross grad h_l),
  multiplied by the factors of `besselBasis`: c_Y R^(-(l-1)) with
  c_Y = (alpha^2 - l (l-1)(l+2)) sqrt(2/pi) alpha^(l-1) / (l (l+1)), and
  sqrt(2 alpha / pi) alpha^l R^(-l).  It uses no spherical frame.

Ball integrals use the normalization of the eigenvector tables: Euclidean volume divided by
4 pi, so that for axisymmetric integrands the pairing is
R^3 int_0^1 s^2 ds int_0^(pi/2) sin(theta) d theta over the upper quadrant times the parity
factor 1 (the lower half doubles the upper half and 2 pi / (4 pi) halves it).
"""

import math

import numpy as np
import scipy.io
from scipy.special import spherical_jn

R_BALL = 32.0
ETA2 = 0.005
SQ2PI = math.sqrt(2.0 / math.pi)


def stored_roots(table):
    """Rows of a root table: the first entry always, then entries up to the first zero."""
    out = []
    for row in np.asarray(table, dtype=float):
        lst = [float(row[0])]
        for v in row[1:]:
            if v == 0:
                break
            lst.append(float(v))
        out.append(lst)
    return out


def legendre_tables(lmax, x):
    """P_l(x) and P_l'(x) for l = 0..lmax, arrays of shape (lmax + 1, len(x))."""
    x = np.asarray(x, dtype=float)
    P = np.zeros((lmax + 1, x.size))
    D = np.zeros((lmax + 1, x.size))
    P[0] = 1.0
    if lmax >= 1:
        P[1] = x
        D[1] = 1.0
    for l in range(1, lmax):
        P[l + 1] = ((2 * l + 1) * x * P[l] - l * P[l - 1]) / (l + 1)
        D[l + 1] = D[l - 1] + (2 * l + 1) * P[l]
    return P, D


def angular_tables(lmax, theta):
    """P_l(cos theta) and +d/dtheta P_l(cos theta) = -sin(theta) P_l'(cos theta)."""
    P, D = legendre_tables(lmax, np.cos(theta))
    return P, -np.sin(theta)[None, :] * D


class Block:
    """The modes of one kind and degree: roots alphas, kind 'meridional' or 'azimuthal'."""

    def __init__(self, kind, l, alphas):
        self.kind, self.l, self.alphas = kind, l, np.asarray(alphas, dtype=float)
        self.n = len(alphas)

    def coefficients(self):
        l, a = self.l, self.alphas
        with np.errstate(divide="ignore", invalid="ignore"):
            A = -(a * a - (l + 2) * (l - 1)) * SQ2PI * spherical_jn(l, a) / a
            B = (a * a - l * (l - 1) * (l + 2)) * SQ2PI / a
        return A, B

    def radial(self, s, derivative=False):
        """Radial profiles at s = r / R in (0, 1]: dict component -> array (len(s), n).

        Components 0, 1, 2 are the e_r, e_theta, e_phi factors; `derivative` gives d/ds."""
        s = np.asarray(s, dtype=float)[:, None]
        l, a = self.l, self.alphas[None, :]
        if self.kind == "azimuthal":
            c = np.sqrt(2.0 * a / math.pi)
            if derivative:
                return {2: c * a * spherical_jn(l, a * s, derivative=True)}
            return {2: c * spherical_jn(l, a * s)}
        zero = self.alphas == 0.0
        A, B = self.coefficients()
        A, B = A[None, :], B[None, :]
        cX = B / (l * (l + 1))
        x = a * s
        jl, jm = spherical_jn(l, x), spherical_jn(l - 1, x)
        with np.errstate(divide="ignore", invalid="ignore"):
            if not derivative:
                Y = l * A * s ** (l - 1) + B * jl / s
                X = A * s ** (l - 1) + cX * (a * jm - l * jl / s)
            else:
                djl = spherical_jn(l, x, derivative=True)
                djm = spherical_jn(l - 1, x, derivative=True)
                Y = l * (l - 1) * A * s ** max(l - 2, 0) * (l >= 2) + B * (a * djl / s - jl / s ** 2)
                X = ((l - 1) * A * s ** max(l - 2, 0) * (l >= 2)
                     + cX * (a * a * djm - l * a * djl / s + l * jl / s ** 2))
        if zero.any():
            # the zero mode e_z = cos(theta) e_r - sin(theta) e_theta (degree 1, root 0)
            assert l == 1
            Y[:, zero] = 0.0 if derivative else 1.0
            X[:, zero] = 0.0 if derivative else 1.0
        return {0: Y, 1: X}


class Sector:
    """Ordered ball modes of one sector ('even' or 'odd') in the eigenvector-table order."""

    def __init__(self, bessel_path, parity):
        bz = scipy.io.loadmat(bessel_path)
        Y, Z = stored_roots(bz["Y_zeros"]), stored_roots(bz["Z_zeros"])
        want = 0 if parity == "even" else 1
        self.parity = parity
        self.blocks = [Block("meridional", l, Y[l - 1]) for l in range(1, len(Y) + 1) if l % 2 == want]
        self.blocks += [Block("azimuthal", l, Z[l - 1]) for l in range(1, len(Z) + 1) if l % 2 != want]
        self.offsets = np.cumsum([0] + [b.n for b in self.blocks])
        self.N = int(self.offsets[-1])
        self.alpha = np.concatenate([b.alphas for b in self.blocks])
        self.degree = np.concatenate([np.full(b.n, b.l) for b in self.blocks])
        self.kind = np.concatenate([np.full(b.n, b.kind) for b in self.blocks])
        self.lmax = max(b.l for b in self.blocks)
        assert all(b.l >= 1 for b in self.blocks)

    def mode_list(self):
        return [(str(k), int(l), float(a)) for k, l, a in zip(self.kind, self.degree, self.alpha)]

    def mass_and_energy_diagonal(self, n_s=4000, n_t=400):
        """|b_k|^2 and the energy-Gram diagonal (alpha_k^2/R^2 + eta2) |b_k|^2 (quadrature)."""
        s, ws = gauss(n_s, 0.0, 1.0)
        t, wt = gauss(n_t, 0.0, math.pi / 2)
        P, dP = angular_tables(self.lmax, t)
        wsin = wt * np.sin(t)
        M = np.zeros(self.N)
        for b, o in zip(self.blocks, self.offsets):
            rad = b.radial(s)
            for c, F in rad.items():
                ang = P[b.l] if c == 0 else dP[b.l]
                M[o:o + b.n] += R_BALL ** 3 * ((ws * s ** 2) @ F ** 2) * (wsin @ ang ** 2)
        return M, ((self.alpha / R_BALL) ** 2 + ETA2) * M

    def values(self, s, theta, V=None):
        """Components (e_r, e_theta, e_phi) of all modes (V None) or of sum_k V[k, j] b_k, on the
        tensor grid s x theta (theta in [0, pi]): three arrays (len(s), len(theta), ncols)."""
        P, dP = angular_tables(self.lmax, theta)
        ncols = self.N if V is None else V.shape[1]
        out = [np.zeros((len(s), len(theta), ncols)) for _ in range(3)]
        for b, o in zip(self.blocks, self.offsets):
            for c, F in b.radial(s).items():
                ang = P[b.l] if c == 0 else dP[b.l]
                if V is None:
                    out[c][:, :, o:o + b.n] = F[:, None, :] * ang[None, :, None]
                else:
                    out[c] += (F @ V[o:o + b.n])[:, None, :] * ang[None, :, None]
        return out

    def values_at(self, s, theta, V=None):
        """Components (e_r, e_theta, e_phi) at paired points (s_p, theta_p): three arrays
        (P, ncols), of all modes (V None) or of sum_k V[k, j] b_k."""
        s, theta = np.asarray(s, dtype=float), np.asarray(theta, dtype=float)
        P, dP = angular_tables(self.lmax, theta)
        ncols = self.N if V is None else V.shape[1]
        out = [np.zeros((len(s), ncols)) for _ in range(3)]
        for b, o in zip(self.blocks, self.offsets):
            for c, F in b.radial(s).items():
                ang = (P[b.l] if c == 0 else dP[b.l])[:, None]
                if V is None:
                    out[c][:, o:o + b.n] = F * ang
                else:
                    out[c] += (F @ V[o:o + b.n]) * ang
        return out

    def gradients(self, s, theta, V):
        """Values u and the nine components of grad u (Frobenius-orthonormal, standard spherical
        formulas for axisymmetric fields) of sum_k V[k, j] b_k on the grid, physical units."""
        P, dP = angular_tables(self.lmax, theta)
        # second angular derivative d^2/dtheta^2 P_l(cos theta) = -l(l+1) P_l - cot(theta) dP
        cot = np.cos(theta) / np.sin(theta)
        ddP = -np.arange(self.lmax + 1)[:, None] * (np.arange(self.lmax + 1)[:, None] + 1) * P \
            - cot[None, :] * dP
        m = V.shape[1]
        u = [np.zeros((len(s), len(theta), m)) for _ in range(3)]
        ur = [np.zeros_like(x) for x in u]
        ut = [np.zeros_like(x) for x in u]
        for b, o in zip(self.blocks, self.offsets):
            C = V[o:o + b.n]
            rad, drad = b.radial(s), b.radial(s, derivative=True)
            for c in rad:
                a0 = P[b.l] if c == 0 else dP[b.l]
                a1 = dP[b.l] if c == 0 else ddP[b.l]
                F, dF = rad[c] @ C, drad[c] @ C / R_BALL
                u[c] += F[:, None, :] * a0[None, :, None]
                ur[c] += dF[:, None, :] * a0[None, :, None]
                ut[c] += F[:, None, :] * a1[None, :, None]
        r = (R_BALL * np.asarray(s))[:, None, None]
        ct = cot[None, :, None]
        Ur, Ut, Up = u
        grad = [ur[0], ur[1], ur[2],
                (ut[0] - Ut) / r, (ut[1] + Ur) / r, ut[2] / r,
                -Up / r, -Up * ct / r, (Ur + Ut * ct) / r]
        return u, grad


def gauss(n, a, b):
    x, w = np.polynomial.legendre.leggauss(n)
    return (a + b) / 2 + (b - a) / 2 * x, (b - a) / 2 * w


# ---------------------------------------------------------------------- Cartesian form

def reduced_bessel(m, x):
    """g_m(x) = j_m(x) / x^m for x >= 0 (power series for small x, j_m(x) / x^m otherwise)."""
    x = np.asarray(x, dtype=float)
    out = np.empty_like(x)
    small = x * x < 2.0 * (m + 1.5)
    xs = x[small]
    # g_m(x) = sum_k (-x^2/2)^k / (k! (2m + 2k + 1)!!)
    term = np.full(xs.shape, 1.0 / _double_factorial(2 * m + 1))
    acc = term.copy()
    k = 0
    while True:
        k += 1
        term = term * (-(xs * xs) / 2.0) / (k * (2 * m + 2 * k + 1))
        acc = acc + term
        if k > 4 and np.all(np.abs(term) <= 1e-18 * np.abs(acc)):
            break
    out[small] = acc
    xl = x[~small]
    out[~small] = spherical_jn(m, xl) / xl ** m
    return out


def _double_factorial(n):
    r = 1.0
    for k in range(n, 0, -2):
        r *= k
    return r


def solid_harmonic(l, X):
    """h_l(x) = |x|^l P_l(x_3/|x|) and its Cartesian gradient at points X (P, 3)."""
    r = np.linalg.norm(X, axis=1)
    t = X[:, 2] / r
    P, D = legendre_tables(l, t)
    h = r ** l * P[l]
    # grad h = l r^(l-2) P_l(t) x + r^l P_l'(t) grad(t),  grad t = e_3 / r - x_3 x / r^3
    gt = -X * (X[:, 2] / r ** 3)[:, None]
    gt[:, 2] += 1.0 / r
    gh = (l * r ** (l - 2) * P[l])[:, None] * X + (r ** l * D[l])[:, None] * gt
    return h, gh


def cartesian_basis(kind, l, alpha, X, R=R_BALL):
    """besselBasis R kind l alpha at Cartesian points X (P, 3), from the definition of `mode`."""
    X = np.asarray(X, dtype=float)
    if kind == "meridional" and alpha == 0.0:
        out = np.zeros_like(X)
        out[:, 2] = 1.0
        return out
    kappa = alpha / R
    rr = np.linalg.norm(X, axis=1)
    h, gh = solid_harmonic(l, X)
    if kind == "azimuthal":
        Bl = reduced_bessel(l, kappa * rr)
        swirl = np.cross(X, gh)
        c = math.sqrt(2.0 * alpha / math.pi) * alpha ** l * R ** (-l)
        return c * Bl[:, None] * swirl
    g = lambda m, x: float(reduced_bessel(m, np.array([x]))[0])  # noqa: E731
    bcoef = l * ((l + 1) * g(l + 1, alpha) - alpha ** 2 * g(l + 2, alpha))
    Bl = reduced_bessel(l, kappa * rr)
    Bl1 = reduced_bessel(l + 1, kappa * rr)
    field = (l * kappa ** 2 * Bl1 * h)[:, None] * X + \
        ((l + 1) * Bl - kappa ** 2 * rr ** 2 * Bl1 + bcoef)[:, None] * gh
    cY = (alpha ** 2 - l * (l - 1) * (l + 2)) * SQ2PI * alpha ** (l - 1) / (l * (l + 1))
    return cY * R ** (-(l - 1)) * field


def cartesian_field(sector, X, V):
    """sum_k V[k, j] besselBasis(k) at points X (P, 3): array (P, ncols, 3), Cartesian form.

    Per block the field is (sum_q V_q c_q f1_q(|x|)) h_l x + (sum_q V_q c_q f2_q(|x|)) grad h_l
    (meridional) or (sum_q V_q c_q B_l(kappa_q^2 |x|^2)) x cross grad h_l (azimuthal), with the
    factors of `cartesian_basis`."""
    X = np.asarray(X, dtype=float)
    R = R_BALL
    r = np.linalg.norm(X, axis=1)
    t = X[:, 2] / r
    P, D = legendre_tables(sector.lmax, t)
    gt = -X * (X[:, 2] / r ** 3)[:, None]
    gt[:, 2] += 1.0 / r
    out = np.zeros((X.shape[0], V.shape[1], 3))
    for b, o in zip(sector.blocks, sector.offsets):
        C = V[o:o + b.n]
        if not np.any(C):
            continue
        l = b.l
        h = r ** l * P[l]
        gh = (l * r ** (l - 2) * P[l])[:, None] * X + (r ** l * D[l])[:, None] * gt
        if b.kind == "azimuthal":
            F = np.stack([math.sqrt(2.0 * a / math.pi) * a ** l * R ** (-l)
                          * reduced_bessel(l, (a / R) * r) for a in b.alphas], 1)
            out += (F @ C)[:, :, None] * np.cross(X, gh)[:, None, :]
            continue
        F1 = np.zeros((X.shape[0], b.n))
        F2 = np.zeros((X.shape[0], b.n))
        for q, a in enumerate(b.alphas):
            if a == 0.0:
                out += C[q][None, :, None] * np.array([0.0, 0.0, 1.0])[None, None, :]
                continue
            kap = a / R
            g = lambda m, x: float(reduced_bessel(m, np.array([x]))[0])  # noqa: E731
            bcoef = l * ((l + 1) * g(l + 1, a) - a ** 2 * g(l + 2, a))
            cY = (a ** 2 - l * (l - 1) * (l + 2)) * SQ2PI * a ** (l - 1) / (l * (l + 1)) * R ** (-(l - 1))
            Bl, Bl1 = reduced_bessel(l, kap * r), reduced_bessel(l + 1, kap * r)
            F1[:, q] = cY * l * kap ** 2 * Bl1
            F2[:, q] = cY * ((l + 1) * Bl - kap ** 2 * r ** 2 * Bl1 + bcoef)
        out += (F1 @ C)[:, :, None] * (h[:, None] * X)[:, None, :] + (F2 @ C)[:, :, None] * gh[:, None, :]
    return out


def spherical_to_cartesian(comps, theta, phi):
    """u = c_r e_r + c_theta e_theta + c_phi e_phi at points (arrays (P,) or (P, m))."""
    st, ct, sp, cp = np.sin(theta), np.cos(theta), np.sin(phi), np.cos(phi)
    er = np.stack([st * cp, st * sp, ct], -1)
    et = np.stack([ct * cp, ct * sp, -st], -1)
    ep = np.stack([-sp, cp, np.zeros_like(theta)], -1)
    c1, c2, c3 = comps
    if c1.ndim == 1:
        return c1[:, None] * er + c2[:, None] * et + c3[:, None] * ep
    return (c1[:, :, None] * er[:, None, :] + c2[:, :, None] * et[:, None, :]
            + c3[:, :, None] * ep[:, None, :])
