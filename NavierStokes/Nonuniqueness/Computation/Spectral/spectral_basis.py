"""Trigonometric spectral basis of the Hou-Wang-Yang fields in compactified coordinates.

A field is stored as four coefficient arrays u1 (radial), u2 (polar), u3 (azimuthal) and p
(pressure) in the coordinates (beta, theta), with r = scale * tan(beta) and theta the polar
angle. Each array is radial index by angular index. The radial and angular basis of each
component is fixed by a boundary code: "00" is sin(2n x), "01" is sin((2n-1) x), "10" is
cos((2n-1) x) and "11" is cos(2(n-1) x); the radial code "1d" is
cos((2n-1) x) - cos((2n+1) x) = 2 sin(x) sin(2n x), the cosine series of "10" type that vanish
at x = 0. The angular coefficients of u1 and u2 are in the Legendre families P_l(cos theta) and
d/dtheta P_l(cos theta); conversion matrices take them to the trigonometric basis. The source
uses three boundary sets: 1 for the odd sector (eigenfunction and odd finite-rank fields, with
a separate radial code for the first angular mode), 2 for the profile and 3 for the even
finite-rank fields. Set 4 is an odd-sector layout whose fields behave at the origin like smooth
fields: every radial family has the right beta-parity, and every velocity column except the
degree-1 columns of u1 and u2 vanishes at beta = 0.

The divergence-free condition is imposed exactly by overwriting the polar coefficients from the
radial ones (the polar overwrite). Every table can be produced in binary64 or in double-double;
the double-double path needs nodes that are rational multiples of pi.
"""

from fractions import Fraction
from functools import lru_cache

import h5py
import numpy as np
from scipy.io import loadmat

from ddarith import DD, sincos_rational

# Boundary codes per component: (radial, angular); a radial pair (first, rest) means that the
# first angular mode uses its own radial code.
BOUNDARY_SETS = {
    1: {"u1": (("10", "00"), "10"), "u2": (("10", "00"), "01"), "u3": ("00", "00"),
        "p": (("10", "00"), "10")},
    2: {"u1": ("01", "11"), "u2": ("01", "00"), "u3": ("01", "01"), "p": ("10", "11")},
    3: {"u1": ("00", "11"), "u2": ("00", "00"), "u3": ("00", "01"), "p": ("10", "11")},
    # Odd sector with the behaviour of smooth fields at the origin (not a source layout). A
    # smooth field has u_r and u_theta of angular degree l like r^(l-1) and a swirl of degree l
    # like r^l there, so the degree-1 columns of u1 and u2 use cos((2n-1) beta), every other
    # column of u1, u2 and u3 the family "1d", which vanishes at beta = 0, and p uses
    # sin(2n beta). All radial keys of this set are regular at beta = 0 and beta = pi.
    4: {"u1": (("10", "1d"), "10"), "u2": (("10", "1d"), "01"), "u3": ("1d", "00"),
        "p": ("00", "10")},
}

ODD_SETS = (1, 4)


# Exact angular conversions (Chebyshev and Legendre families).

def _double_fact(n):
    out = [Fraction(1)]
    b = Fraction(1)
    for i in range(2, n - 1, 2):
        b *= 1 - Fraction(1, i)
        out.append(b)
    return out


@lru_cache(maxsize=None)
def che2len(n, flag=False):
    """Rows: Legendre P_{2i+d}(x) = sum_j A[i, j] T_{2j+d}(x), d = 1 if flag else 0."""
    b = _double_fact(4 * (n + 1))
    A = [[Fraction(0)] * (n + 1) for _ in range(n + 1)]
    for i in range(n + 1):
        for j in range(i + 1):
            if flag:
                A[i][j] = 2 * b[i + j + 1] * b[i - j]
            else:
                A[i][j] = 2 * b[i + j] * b[i - j] / (2 if j == 0 else 1)
    return A


def _transpose(A):
    return [list(r) for r in zip(*A)]


@lru_cache(maxsize=None)
def conversion(N, bdry):
    """Exact matrix taking N Legendre-family coefficients to trigonometric coefficients
    (rows: Legendre index, columns: trigonometric index); direction 1 of the source."""
    if bdry == "11":
        return tuple(tuple(r) for r in che2len(N)[1:])
    if bdry == "10":
        return tuple(tuple(r) for r in che2len(N - 1, True))
    if bdry == "00":
        At = _transpose(che2len(N))
        At = [r[1:] for r in At[1:]]                 # rows j, cols i (j, i >= 1)
        M = [[2 * (j + 1) * At[j][i] for i in range(N)] for j in range(N)]
        return tuple(tuple(r) for r in _transpose(M))
    if bdry == "01":
        At = _transpose(che2len(N - 1, True))
        M = [[(2 * (j + 1) - 1) * At[j][i] for i in range(N)] for j in range(N)]
        return tuple(tuple(r) for r in _transpose(M))
    raise ValueError(bdry)


def conversion_matrix(N, bdry, dd=False):
    C = conversion(N, bdry)
    hi = np.array([[float(x) for x in r] for r in C])
    if not dd:
        return hi
    lo = np.array([[float(x - Fraction(h)) for x, h in zip(r, hr)] for r, hr in zip(C, hi)])
    return DD(hi, lo)


def pressure_conversion(N, bdry):
    """Legendre basis of the pressure angular modes: P_{2l} (l = 0..N-1) for "11" and
    P_{2l-1} (l = 1..N) for "10", taken to cos(2(n-1) theta) or cos((2n-1) theta)."""
    A = che2len(N - 1, bdry == "10")
    return np.array([[float(x) for x in r] for r in A])


def swirl_conversion(N, bdry):
    """d/dtheta P_l(cos theta) family of the swirl angular modes ("01": l odd, "00": l even)."""
    return conversion_matrix(N, bdry)


# Nodes and trigonometric tables.

class Nodes:
    """Evaluation nodes x_j; exact nodes are pi * num_j / den with integers num_j."""

    def __init__(self, x=None, num=None, den=None):
        if num is not None:
            self.num = np.asarray(num, dtype=np.int64)
            self.den = int(den)
            self.x = np.pi * self.num / self.den
        else:
            self.num = None
            self.den = None
            self.x = np.asarray(x, dtype=np.float64)

    @classmethod
    def uniform(cls, N, den_factor=1, start=0):
        """Nodes pi j / (2 N) for j = start .. N."""
        return cls(num=np.arange(start, N + 1) * den_factor, den=2 * N * den_factor)

    def __len__(self):
        return len(self.x)

    def exact(self):
        return self.num is not None

    def lines(self, frac_num, frac_den):
        """Mask of nodes equal to pi * frac_num / frac_den modulo 2 pi."""
        if self.exact():
            a = self.num * frac_den
            return np.mod(a - frac_num * self.den, 2 * self.den * frac_den) == 0
        target = np.pi * frac_num / frac_den
        return (np.abs(self.x - target) < 1e-14) | (np.abs(self.x - target - 2 * np.pi) < 1e-14)

    def sincos(self, n, dd=False):
        """sin(n x) and cos(n x) for an integer vector n (table shape len(x) x len(n))."""
        n = np.asarray(n, dtype=np.int64)
        if dd:
            if not self.exact():
                raise ValueError("double-double tables need rational nodes")
            return sincos_rational(np.outer(self.num, n), self.den)
        X = np.outer(self.x, n)
        return np.sin(X), np.cos(X)


def _mode_numbers(N, bdry):
    """Frequencies of the N basis functions; for "1d" the frequency m = 2n of sin(m x) in
    2 sin(x) sin(m x)."""
    n = 2 * np.arange(1, N + 1)
    if bdry == "11":
        n = n - 2
    elif bdry in ("01", "10"):
        n = n - 1
    return n


LAP_R = ("Laplacian_θ_r", "Laplacian_ϕ_r")
LAP_T = ("Laplacian_θ_θ", "Laplacian_ϕ_θ")
D1 = ("D11_r_w", "D21_θ_w", "D31_ϕ_w")
D2 = ("D11_r_sym", "D11_r", "D21_θ", "D31_ϕ")
D3 = ("D12_r_sym", "D23_ϕ_sym")
D4 = ("D12_θ_sym", "D13_ϕ_sym")
D5 = ("D22_r_sym", "D22_θ_sym", "D33_r_sym", "D33_θ_sym", "D12_r", "D22_θ", "D32_ϕ", "D22_r",
      "D33_r", "D33_θ", "D12_θ", "D13_ϕ", "D23_ϕ")
D6 = ("D12_r_w", "D22_θ_w", "D32_ϕ_w", "D22_r_w", "D33_r_w", "D33_θ_w", "D12_θ_w", "D13_ϕ_w",
      "D23_ϕ_w")
NEEDS_F_SIN = ("Cot", "Laplacian_r_r", "Laplacian_θ_r_r", "D23_ϕ_θ_sym") + D3 + D4 + D5


def trig_table(N, nodes, key, bdry, dd=False):
    """Values at the nodes of the operator `key` applied to the N basis functions of `bdry`
    (shape len(nodes) x N); the formulas are those of the source routine trig_func."""
    n = _mode_numbers(N, bdry)
    m = len(nodes)
    if key == "zero":
        return DD(np.zeros((m, N))) if dd else np.zeros((m, N))
    vanishing = bdry == "1d"
    use_cos = bdry[0] == "1" and not vanishing
    one = np.ones(1)
    s1, c1 = nodes.sincos(one, dd)
    s2, c2 = nodes.sincos(2 * one, dd)
    s4, c4 = nodes.sincos(4 * one, dd)
    sn, cn = nodes.sincos(n, dd)
    nr = n.astype(np.float64)[None, :]
    if vanishing:
        if key in ("Laplacian_r_θ",) + LAP_T:
            raise ValueError(f"{key} is an angular key; {bdry} is a radial family")
        f = (s1 * sn) * 2.0
        df = (c1 * sn) * 2.0 + (s1 * cn) * (2.0 * nr)
        d2f = (c1 * cn) * (4.0 * nr) - (s1 * sn) * (2.0 * nr * nr + 2.0)
    elif use_cos:
        f, df = cn, -(sn * nr)
        d2f = -(f * (nr * nr))
    else:
        f, df = sn, cn * nr
        d2f = -(f * (nr * nr))
    zl = nodes.lines(0, 1)
    pl = nodes.lines(1, 1)

    def zeros_like_table():
        return DD(np.zeros((m, N))) if dd else np.zeros((m, N))

    f_sin = None
    if key in NEEDS_F_SIN and vanishing:
        f_sin = sn * 2.0
    elif key in NEEDS_F_SIN:
        if use_cos and (zl.any() or pl.any()):
            raise ValueError(f"{key} on a cosine family is singular at the nodes 0 and pi")
        safe = ~(zl | pl)
        f_sin = zeros_like_table()
        f_sin[safe] = f[safe] / s1[safe]
        f_sin[zl] = np.broadcast_to(nr, (int(zl.sum()), N))
        f_sin[pl] = np.broadcast_to(-nr if bdry == "00" else nr, (int(pl.sum()), N))
    if key == "I":
        return f
    if key == "D":
        return df
    if key == "D2":
        return d2f
    if key == "Cot":
        return c1 * f_sin
    if key == "Cos":
        return c1 * f
    if key == "Tan":
        # At a zero x0 of cos x the basis function vanishes and f sin x / cos x tends to
        # -f'(x0); the values at pi / 2 and 3 pi / 2 use this limit for each family.
        h = nodes.lines(1, 2) | nodes.lines(3, 2)
        out = zeros_like_table()
        out[~h] = f[~h] * s1[~h] / c1[~h]
        out[h] = -df[h]
        return out
    if key == "Scale":
        return (s1 * 0.5) * (c1 * f + s1 * df)
    if key == "Scale_T":
        return -((s1 * 0.5) * (c1 * f + s1 * df))
    if key == "Laplacian_r_r":
        term1 = (c4 * 3.0 - 19.0) * f_sin
        term2 = (c1 * 4.0) * (c2 * 4.0 * df + s2 * d2f)
        return (c1 * (term1 + term2)) * 0.125
    if key == "Laplacian_r_θ":
        assert use_cos
        safe = ~(zl | pl)
        df_sin = zeros_like_table()
        df_sin[safe] = df[safe] / s1[safe]
        df_sin[zl] = np.broadcast_to(-nr * nr, (int(zl.sum()), N))
        df_sin[pl] = np.broadcast_to(nr * nr if bdry == "11" else -nr * nr, (int(pl.sum()), N))
        return df_sin * c1 + d2f
    if key == "Laplacian_θ_r_r":
        return -((f_sin * c1 + df) * 2.0)
    if key in LAP_R:
        return (c1 * c1) * (-(s2 * f * 3.0) + c2 * df * 4.0 + s2 * d2f) * 0.5
    if key in LAP_T:
        out = zeros_like_table()
        safe = ~(zl | pl)
        out[safe] = df[safe] * (c1[safe] / s1[safe]) - f[safe] / (s1[safe] * s1[safe]) + d2f[safe]
        return out
    if key == "Laplacian_r_odd":
        return (((s2 * 2.0 + s4) * d2f) * 0.125 + ((c2 * 4.0 + c4 + 3.0) * df) * 0.5
                - ((s2 * 14.0 + s4 * 3.0) * f) * 0.125)
    if key == "Laplacian_θ_odd":
        return (((s2 * 2.0 + s4) * d2f) * 0.125 + ((c2 * 2.0 + c4 + 1.0) * df) * 0.5
                - ((s2 * 6.0 + s4 * 3.0) * f) * 0.125)
    if key == "Laplacian_inter_odd":
        return (s2 * 0.25) * f - ((c2 + 1.0) * 0.25) * df
    if key == "D_p_r":
        return s1 * (c1 * df - s1 * f)
    if key in D1:
        return (s2 * 0.5) * (c1 * df - s1 * f)
    if key in D2:
        return (c1 * c1) * (c1 * df - s1 * f)
    if key in D3:
        return (c1 * c1 * 0.5) * f_sin
    if key in D4:
        return (c1 * c1 * 0.25) * ((c2 - 3.0) * f_sin + c1 * df * 2.0)
    if key in D5:
        return (c1 * c1) * f_sin
    if key in D6:
        return c1 * f
    if key == "D23_ϕ_θ_sym":
        return df - f_sin * c1
    raise ValueError(key)


# Divergence-free map (polar overwrite).

def div_matrix(M, bdry):
    """Matrix D (M+1 x M) with polar coefficients -D u1 / (l (l+1)) in the radial family of u1.
    For "1d" the "10" relation applied to cos((2n-1) x) - cos((2n+1) x) gives
    -(n-1)/2 h_{n-1} + 2 h_n + (n+1)/2 h_{n+1} in the same family h."""
    if bdry == "1d":
        D = np.zeros((M + 1, M))
        for j in range(M):
            D[j, j] = 2.0
            D[j + 1, j] = (j + 2) / 2
            if j >= 1:
                D[j - 1, j] = -j / 2
        return D
    d = (np.arange(1, M + 1) + 0.5) / 2
    if bdry != "00":
        d = d - 0.25
    D = np.zeros((M + 1, M))
    D[:M, :M] += 1.5 * np.eye(M)
    for j in range(M):
        D[j + 1, j] += d[j]
        if j >= 1:
            D[j - 1, j] -= d[j - 1]
    return D


def polar_from_radial(u1, bdry_index):
    """Polar coefficients (M+1 x L) that make the field exactly divergence free."""
    M, L = u1.shape
    rad = BOUNDARY_SETS[bdry_index]["u1"][0]
    if isinstance(rad, str):
        lam = 2.0 * np.arange(1, L + 1)
        lam = lam * (lam + 1)
        out = div_matrix(M, rad) @ u1
    else:
        first, rest = rad
        lam = 2.0 * np.arange(1, L + 1) - 1
        lam = lam * (lam + 1)
        out = div_matrix(M, rest) @ u1
        out[:, 0] = div_matrix(M, first) @ u1[:, 0]
    return out * (-1.0 / lam)[None, :]


def polar_map_matrices(M, L, bdry_index):
    """(Dfirst, Drest, scale) with u2 = D u1 * scale columnwise; Dfirst acts on column 0."""
    rad = BOUNDARY_SETS[bdry_index]["u1"][0]
    if isinstance(rad, str):
        lam = 2.0 * np.arange(1, L + 1)
        D = div_matrix(M, rad)
        return D, D, -1.0 / (lam * (lam + 1))
    first, rest = rad
    lam = 2.0 * np.arange(1, L + 1) - 1
    return div_matrix(M, first), div_matrix(M, rest), -1.0 / (lam * (lam + 1))


# Fields.

class SpectralField:
    """Coefficient arrays of a field (radial index x angular index) with its boundary set."""

    def __init__(self, u1, u2, u3, p, bdry_index, scale=22.0, multiplier=None, overwrite=True):
        self.u1 = np.asarray(u1, dtype=np.float64)
        self.u3 = np.asarray(u3, dtype=np.float64)
        self.p = np.asarray(p, dtype=np.float64)
        self.stored_u2 = np.asarray(u2, dtype=np.float64)
        self.bdry_index = bdry_index
        self.scale = float(scale)
        self.multiplier = multiplier
        self.u2 = polar_from_radial(self.u1, bdry_index) if overwrite else self.stored_u2

    @property
    def M(self):
        return self.u3.shape[0]

    @property
    def L(self):
        return self.u3.shape[1]

    def coefficient(self, comp):
        return getattr(self, comp)

    def copy_with(self, u1, u3, p):
        return SpectralField(u1, polar_from_radial(u1, self.bdry_index), u3, p, self.bdry_index,
                             self.scale)


def load_field(path, bdry_index, overwrite=True):
    """Read a source .mat field file (MAT v5 or v7.3) in radial x angular orientation."""
    try:
        d = loadmat(path)
        arr = {k: d[k] for k in ("u1", "u2", "u3", "p")}
        scale = float(np.asarray(d["scl_fac"]).ravel()[0])
        mult = float(np.asarray(d["lambda"]).ravel()[0]) if "lambda" in d else None
    except NotImplementedError:
        with h5py.File(path, "r") as f:
            arr = {k: f[k][()].T for k in ("u1", "u2", "u3", "p")}
            scale = float(np.asarray(f["scl_fac"][()]).ravel()[0])
            mult = float(np.asarray(f["lambda"][()]).ravel()[0]) if "lambda" in f else None
    return SpectralField(arr["u1"], arr["u2"], arr["u3"], arr["p"], bdry_index, scale, mult,
                         overwrite)


def angular_counts(bdry_index, L):
    """Number of trigonometric angular modes of each component after conversion."""
    extra = BOUNDARY_SETS[bdry_index]["u1"][1] == "11"
    return {"u1": L + 1 if extra else L, "u2": L, "u3": L, "p": L}


def conv_for(comp, bdry_index, L, dd=False):
    """Conversion matrix applied on the right of u1 and u2 coefficients (None otherwise)."""
    if comp not in ("u1", "u2"):
        return None
    return conversion_matrix(L, BOUNDARY_SETS[bdry_index][comp][1], dd)
