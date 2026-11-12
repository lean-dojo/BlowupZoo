"""Float64 evaluation of the Hou-Wang-Yang data for the closure study.

This module is untrusted numerics. It reads the pinned data of the repository
HouGroup2026/3d-navier-stokes-nonuniqueness (commit 615ee6f3) and evaluates, on
arbitrary (beta, theta) grids:

* the profile U (UP.mat, boundary set 2) and the even finite-rank fields phi_j
  (phi_even/UP_phi_j.mat, boundary set 3), each with the source's divergence-free
  overwrite of the polar coefficients and its conversion matrices;
* the source's linear operator, weighted gradient and transport products;
* the ball modes psi_k on B(0, 32) (Bessel zeros in bessel_zeros.mat), the
  eigenvectors of eig.mat and the compensation matrix Q (approx_Q.mat).

Conventions.  The physical radius is r = 22 tan(beta).  A stored trigonometric
series S represents u / cos(beta); physical values are cos(beta) S ('Cos' key),
and the weighted values used by the residuals are tan(beta) S, which equal
u tan(beta) / cos(beta).  For weighted fields f, g the source pairing is
22 * int int f g sin(theta) dbeta dtheta over the quadrant, and the Euclidean
pairing on R^3 is 4 pi 22^3 times the quadrant integral.  Ball quantities from
eig.mat are normalized in the quadrant convention (Euclidean / (4 pi)).
"""

import numpy as np
import scipy.io
import h5py
from scipy.special import jv

SOURCE_COMMIT = "615ee6f3eca3abad7b5814fe9334bcd80bea0328"
SCALE = 22.0
R_BALL = 32.0
ETA2 = 0.005
BETA_STAR = float(np.arctan(R_BALL / SCALE))
FOUR_PI = 4.0 * np.pi
# Euclidean L2(R^3) pairing = EUCLID_FROM_CODE * source pairing
EUCLID_FROM_CODE = FOUR_PI * SCALE ** 2
# quadrant (ball) pairing = QUADRANT_FROM_CODE * source pairing
QUADRANT_FROM_CODE = SCALE ** 2

# boundary sets of My_Vector.jl: (u1, u2, u3, p) -> (radial, angular)
BDRY_SET = {
    2: {"u1": ("01", "11"), "u2": ("01", "00"), "u3": ("01", "01"), "p": ("10", "11")},
    3: {"u1": ("00", "11"), "u2": ("00", "00"), "u3": ("00", "01"), "p": ("10", "11")},
}


# ---------------------------------------------------------------- trigonometric basis

def nrow_for(n_modes, bdry):
    n = 2.0 * np.arange(1, n_modes + 1)
    if bdry == "11":
        n -= 2
    elif bdry in ("01", "10"):
        n -= 1
    return n


D1_KEYS = ("D11_r_w", "D21_θ_w", "D31_ϕ_w")
D2_KEYS = ("D11_r_sym", "D11_r", "D21_θ", "D31_ϕ")
D5_KEYS = ("D22_r_sym", "D22_θ_sym", "D33_r_sym", "D33_θ_sym", "D12_r", "D22_θ", "D32_ϕ",
           "D22_r", "D33_r", "D33_θ", "D12_θ", "D13_ϕ", "D23_ϕ")
D6_KEYS = ("D12_r_w", "D22_θ_w", "D32_ϕ_w", "D22_r_w", "D33_r_w", "D33_θ_w", "D12_θ_w",
           "D13_ϕ_w", "D23_ϕ_w")


def trig(n_modes, x, key, bdry):
    """Port of My_Fourier.jl trig_func: values at x of `key` applied to the basis."""
    x = np.asarray(x, dtype=float)
    n = nrow_for(n_modes, bdry)[None, :]
    X = x[:, None]
    zl = (np.abs(x) < 1e-14) | (np.abs(x - 2 * np.pi) < 1e-14)
    pl = np.abs(x - np.pi) < 1e-14
    cosb = bdry[0] == "1"
    f = np.cos(X * n) if cosb else np.sin(X * n)
    df = -n * np.sin(X * n) if cosb else n * np.cos(X * n)
    d2f = -(n ** 2) * f
    s, c = np.sin(X), np.cos(X)
    with np.errstate(divide="ignore", invalid="ignore"):
        fs = f / s
        dfs = df / s
    if not cosb:
        fs[zl, :] = n
        fs[pl, :] = -n if bdry == "00" else n
    else:
        dfs[zl, :] = -n ** 2
        dfs[pl, :] = n ** 2 if bdry == "11" else -n ** 2
    s2, c2, c4 = np.sin(2 * X), np.cos(2 * X), np.cos(4 * X)
    if key == "I":
        return f
    if key == "D":
        return df
    if key == "Cos":
        return c * f
    if key == "Tan":
        with np.errstate(divide="ignore", invalid="ignore"):
            r = f * s / c
        ph = np.abs(x - np.pi / 2) < 1e-14
        if ph.any():
            v = np.tile(n[0], (int(ph.sum()), 1))
            v[:, 1::2] *= -1
            r[ph, :] = v
        return r
    if key == "Cot":
        return c * fs
    if key == "Scale":
        return (s / 2) * (c * f + s * df)
    if key == "Laplacian_r_r":
        return (c * ((-19 + 3 * c4) * fs + 4 * c * (4 * c2 * df + s2 * d2f))) / 8
    if key == "Laplacian_r_θ":
        return dfs * c + d2f
    if key == "Laplacian_θ_r_r":
        return -2 * (fs * c + df)
    if key in ("Laplacian_θ_r", "Laplacian_ϕ_r"):
        return (c ** 2) * (-3 * s2 * f + 4 * c2 * df + s2 * d2f) / 2
    if key in ("Laplacian_θ_θ", "Laplacian_ϕ_θ"):
        with np.errstate(divide="ignore", invalid="ignore"):
            r = df * (c / s) - f / s ** 2 + d2f
        r[zl, :] = 0
        r[pl, :] = 0
        return r
    if key == "D_p_r":
        return s * (-s * f + c * df)
    if key in D1_KEYS:
        return (s2 / 2) * (-s * f + c * df)
    if key in D2_KEYS:
        return c ** 2 * (-s * f + c * df)
    if key in D5_KEYS:
        return c ** 2 * fs
    if key in D6_KEYS:
        return c * f
    raise ValueError(key)


def double_fact(n):
    res = [1.0]
    b = 1.0
    for i in range(2, n - 1, 2):
        b *= 1.0 - 1.0 / i
        res.append(b)
    return res


def che2len(n, flag=False):
    A = np.zeros((n + 1, n + 1))
    b = double_fact(4 * (n + 1))
    for i in range(n + 1):
        for j in range(i + 1):
            if flag:
                A[i, j] = 2 * b[i + j + 1] * b[i - j]
            else:
                A[i, j] = 2 * b[i + j] * b[i - j]
                if j == 0:
                    A[i, j] /= 2
    return A


def conv_mat_dir1(n_modes, bdry):
    """conversion_mat(N, bdry, 1): spherical-harmonic to trigonometric coefficients."""
    n = np.arange(1, n_modes + 1)
    if bdry == "10":
        return che2len(n_modes - 1, True)
    if bdry == "01":
        return (np.diag(2.0 * n - 1) @ che2len(n_modes - 1, True).T).T
    if bdry == "00":
        return (np.diag(2.0 * n) @ che2len(n_modes).T[1:, 1:]).T
    if bdry == "11":
        return che2len(n_modes)[1:, :]
    raise ValueError(bdry)


def div_mat(m, bdry):
    eye = np.vstack([np.eye(m), np.zeros((1, m))])
    diag = (np.arange(1, m + 1) + 0.5) / 2
    if bdry != "00":
        diag = diag - 0.25
    L = np.diag(diag, -1) - np.diag(diag, 1)
    return 1.5 * eye + L[:, :-1]


# ---------------------------------------------------------------- spectral fields

class SpectralField:
    """Velocity and pressure coefficients in one boundary set (2 or 3)."""

    def __init__(self, coef, bdry_index, scale=SCALE):
        self.bdry_index = bdry_index
        self.bdry = BDRY_SET[bdry_index]
        self.scale = scale
        self.coef = dict(coef)
        m0, m1 = self.coef["u1"].shape
        self.m0, self.m1 = m0, m1
        # divergence-free overwrite of the polar coefficients (set_div_free!)
        lbd = 2.0 * np.arange(1, m1 + 1)
        lbd = lbd * (lbd + 1)
        u2 = div_mat(m0, self.bdry["u1"][0]) @ self.coef["u1"] @ np.diag(-1.0 / lbd)
        self.u2_overwrite_change = float(np.max(np.abs(u2 - self.coef["u2"])))
        self.u2_stored = self.coef["u2"]
        self.coef["u2"] = u2
        self.conv = {"u1": conv_mat_dir1(m1, "11"), "u2": conv_mat_dir1(m1, "00")}

    def nmodes(self, comp):
        return {"u1": (self.m0, self.m1 + 1), "u2": (self.m0 + 1, self.m1),
                "u3": (self.m0, self.m1), "p": (self.m0, self.m1)}[comp]

    def op(self, comp, rkeys, tkey, beta, theta, coef=None):
        br, bt = self.bdry[comp]
        nr, nt = self.nmodes(comp)
        L = sum(a * trig(nr, beta, k, br) for k, a in rkeys)
        Rm = trig(nt, theta, tkey, bt).T
        if comp in self.conv:
            Rm = self.conv[comp] @ Rm
        C = self.coef[comp] if coef is None else coef
        return (L @ C) @ Rm

    # values -----------------------------------------------------------------
    def series(self, beta, theta):
        """The stored series S = u / cos(beta) (the 'I' key), as used by transport."""
        return [self.op(k, [("I", 1.0)], "I", beta, theta) for k in ("u1", "u2", "u3")]

    def physical(self, beta, theta):
        return [self.op(k, [("Cos", 1.0)], "I", beta, theta) for k in ("u1", "u2", "u3")]

    def weighted(self, beta, theta):
        return [self.op(k, [("Tan", 1.0)], "I", beta, theta) for k in ("u1", "u2", "u3")]

    def gradient(self, beta, theta, weighted=True):
        """Nine components A11..A33 of the source gradient (get_gradient)."""
        a = 1.0 / self.scale
        w = "_w" if weighted else ""
        G = {
            "A11": self.op("u1", [("D11_r" + w, a)], "I", beta, theta),
            "A12": self.op("u2", [("D21_θ" + w, a)], "I", beta, theta),
            "A13": self.op("u3", [("D31_ϕ" + w, a)], "I", beta, theta),
            "A21": self.op("u1", [("D12_r" + w, a)], "D", beta, theta)
            + self.op("u2", [("D12_θ" + w, -a)], "I", beta, theta),
            "A22": self.op("u1", [("D22_r" + w, a)], "I", beta, theta)
            + self.op("u2", [("D22_θ" + w, a)], "D", beta, theta),
            "A23": self.op("u3", [("D32_ϕ" + w, a)], "D", beta, theta),
            "A31": self.op("u3", [("D13_ϕ" + w, -a)], "I", beta, theta),
            "A32": self.op("u3", [("D23_ϕ" + w, -a)], "Cot", beta, theta),
            "A33": self.op("u1", [("D33_r" + w, a)], "I", beta, theta)
            + self.op("u2", [("D33_θ" + w, a)], "Cot", beta, theta),
        }
        return G

    def linear(self, beta, theta):
        """Source get_linear applied to (u, p): weighted (1/2)u + (1/2)x.grad u + Laplacian + pressure."""
        al, be = self.scale ** -2, 1.0 / self.scale
        l1 = (self.op("u1", [("Cot", al)], "Laplacian_r_θ", beta, theta)
              + self.op("u1", [("Laplacian_r_r", al), ("Scale", 1.0)], "I", beta, theta)
              + self.op("u2", [("Cot", al)], "Laplacian_θ_r_r", beta, theta)
              + self.op("p", [("D_p_r", be)], "I", beta, theta))
        l2 = (self.op("u2", [("Cot", al)], "Laplacian_θ_θ", beta, theta)
              + self.op("u2", [("Laplacian_θ_r", al), ("Scale", 1.0)], "I", beta, theta)
              + self.op("u1", [("Cot", 2 * al)], "D", beta, theta)
              + self.op("p", [("I", be)], "D", beta, theta))
        l3 = (self.op("u3", [("Cot", al)], "Laplacian_ϕ_θ", beta, theta)
              + self.op("u3", [("Laplacian_ϕ_r", al), ("Scale", 1.0)], "I", beta, theta))
        return [l1, l2, l3]


def transport(series_a, grad_b):
    """mul_A_gradB_local (not transposed): (A . grad) B in the source weighting."""
    a1, a2, a3 = series_a
    G = grad_b
    return [a1 * G["A11"] + a2 * G["A21"] + a3 * G["A31"],
            a1 * G["A12"] + a2 * G["A22"] + a3 * G["A32"],
            a1 * G["A13"] + a2 * G["A23"] + a3 * G["A33"]]


def load_profile(path):
    d = scipy.io.loadmat(path)
    coef = {k: np.asarray(d[k], dtype=float) for k in ("u1", "u2", "u3", "p")}
    return SpectralField(coef, 2, float(d["scl_fac"][0, 0]))


def load_phi_even(path):
    with h5py.File(path, "r") as f:
        coef = {k: np.asarray(f[k][()], dtype=float).T for k in ("u1", "u2", "u3", "p")}
        scl = float(f["scl_fac"][()][0])
        file_conv = {"u1": np.asarray(f["u1_conv_mat"][()]).T,
                     "u2": np.asarray(f["u2_conv_mat"]["parent"][()]).T}
    fld = SpectralField(coef, 3, scl)
    fld.file_conv = file_conv
    return fld


# ---------------------------------------------------------------- quadrature

def gauss(n, a, b):
    x, w = np.polynomial.legendre.leggauss(n)
    return (a + b) / 2 + (b - a) / 2 * x, (b - a) / 2 * w


def theta_rule(n1):
    """Nodes k pi/(2 n1) and weights, including sin(theta), exact for cos(2 k theta), k <= n1."""
    t = np.arange(n1 + 1) * (np.pi / 2 / n1)
    k = np.arange(n1 + 1)
    hw = np.ones(n1 + 1)
    hw[[0, -1]] = 0.5
    wt = (2.0 / n1) * ((hw / (1 - 4.0 * k * k)) @ np.cos(2 * np.outer(k, t))) * hw
    return t, wt


def beta_split_rule(n_in, n_out):
    """Gauss rules on [0, beta*] and [beta*, pi/2]; returns nodes, weights, inner mask."""
    b1, w1 = gauss(n_in, 0.0, BETA_STAR)
    b2, w2 = gauss(n_out, BETA_STAR, np.pi / 2)
    return np.concatenate([b1, b2]), np.concatenate([w1, w2]), np.arange(n_in + n_out) < n_in


# ---------------------------------------------------------------- ball modes and Q

def mat_to_lst(Z):
    out = []
    for l in range(Z.shape[0]):
        lst = []
        for j in range(Z.shape[1]):
            if j > 0 and Z[l, j] == 0:
                break
            lst.append(float(Z[l, j]))
        out.append(lst)
    return out


def radial_mode(l, a, r, vari):
    """Radial factors of the Neumann-type Stokes modes on the unit ball (source eval_Ur)."""
    if l == 1 and a == 0:
        return np.ones_like(r)
    if vari == "Z":
        return jv(l + 0.5, a * r) / np.sqrt(r)
    A = -(a * a - (l + 2) * (l - 1)) * jv(l + 0.5, a) / a ** 1.5
    B = (a * a - l * (l - 1) * (l + 2)) / a ** 1.5
    if vari == "X":
        return A * r ** (l - 1) + (B / (l * (l + 1))) * (
            a * jv(l - 0.5, a * r) - l * jv(l + 0.5, a * r) / r) / np.sqrt(r)
    return l * A * r ** (l - 1) + B * jv(l + 0.5, a * r) / r ** 1.5


def conv1(n_modes, bdry):
    return conv_mat_dir1(n_modes, bdry)


def trig_i(n_modes, x, bdry):
    n = nrow_for(n_modes, bdry)
    return np.cos(np.outer(x, n)) if bdry[0] == "1" else np.sin(np.outer(x, n))


class BallBasis:
    """Ball modes in the order of eig.mat for one parity (even: Y-even then Z-odd)."""

    def __init__(self, bessel_path, parity):
        bz = scipy.io.loadmat(bessel_path)
        self.Yp = mat_to_lst(bz["Y_zeros"])
        self.Zp = mat_to_lst(bz["Z_zeros"])
        self.parity = parity
        blocks = []
        if parity == "even":
            for l in range(1, len(self.Yp) + 1):
                if l % 2 == 0:
                    blocks.append(("Y", l, self.Yp[l - 1]))
            for l in range(1, len(self.Zp) + 1):
                if l % 2 == 1:
                    blocks.append(("Z", l, self.Zp[l - 1]))
        else:
            for l in range(1, len(self.Yp) + 1):
                if l % 2 == 1:
                    blocks.append(("Y", l, self.Yp[l - 1]))
            for l in range(1, len(self.Zp) + 1):
                if l % 2 == 0:
                    blocks.append(("Z", l, self.Zp[l - 1]))
        self.blocks = blocks
        self.alpha = np.concatenate([np.array(b[2]) for b in blocks])
        self.lvals = np.concatenate([np.full(len(b[2]), b[1]) for b in blocks])
        self.kind = np.concatenate([np.full(len(b[2]), 0 if b[0] == "Y" else 1) for b in blocks])
        self.N = len(self.alpha)
        if parity == "even":
            self.ang = {"Y": "11", "X": "00", "Z": "01"}
        else:
            self.ang = {"Y": "10", "X": "01", "Z": "00"}

    def angular_tables(self, th, lh=48):
        return {b: conv1(lh, b) @ trig_i(lh + (b == "11"), th, b).T for b in ("00", "01", "10", "11")}

    def modes(self, rho, th, cols=None):
        """Full mode values (3 components) on the tensor grid, shape (nr, nt, N)."""
        Uth = self.angular_tables(th)
        comps = [np.zeros((len(rho), len(th), self.N)) for _ in range(3)]
        cur = 0
        for kind, l, alphas in self.blocks:
            n = len(alphas)
            idx = (l + 1) // 2 - 1
            if kind == "Y":
                UY = np.stack([radial_mode(l, a, rho, "Y") for a in alphas], 1)
                UX = np.stack([radial_mode(l, a, rho, "X") for a in alphas], 1)
                comps[0][:, :, cur:cur + n] = UY[:, None, :] * Uth[self.ang["Y"]][idx][None, :, None]
                comps[1][:, :, cur:cur + n] = UX[:, None, :] * Uth[self.ang["X"]][idx][None, :, None]
            else:
                UZ = np.stack([radial_mode(l, a, rho, "Z") for a in alphas], 1)
                comps[2][:, :, cur:cur + n] = UZ[:, None, :] * Uth[self.ang["Z"]][idx][None, :, None]
            cur += n
        assert cur == self.N
        return comps

    def combine(self, rho, th, V):
        """Fields sum_k V[k, j] psi_k on the grid, shape (nr, nt, m), block by block."""
        Uth = self.angular_tables(th)
        m = V.shape[1]
        comps = [np.zeros((len(rho), len(th), m)) for _ in range(3)]
        cur = 0
        for kind, l, alphas in self.blocks:
            n = len(alphas)
            C = V[cur:cur + n, :]
            idx = (l + 1) // 2 - 1
            if kind == "Y":
                UY = np.stack([radial_mode(l, a, rho, "Y") for a in alphas], 1) @ C
                UX = np.stack([radial_mode(l, a, rho, "X") for a in alphas], 1) @ C
                comps[0] += UY[:, None, :] * Uth[self.ang["Y"]][idx][None, :, None]
                comps[1] += UX[:, None, :] * Uth[self.ang["X"]][idx][None, :, None]
            else:
                UZ = np.stack([radial_mode(l, a, rho, "Z") for a in alphas], 1) @ C
                comps[2] += UZ[:, None, :] * Uth[self.ang["Z"]][idx][None, :, None]
            cur += n
        assert cur == V.shape[0]
        return comps


Q_BDRY = {"A11": ("10", "11"), "A12": ("10", "00"), "A13": ("00", "01"),
          "A22": ("10", "11"), "A23": ("00", "00"), "A33": ("00", "11")}
Q_INDEX = [["A11", "A12", "A13"], ["A12", "A22", "A23"], ["A13", "A23", "A33"]]


def load_Q(path):
    with h5py.File(path, "r") as f:
        return {k: np.asarray(f[k][()], dtype=float).T for k in Q_BDRY}


def eval_Q(Q, rho, th):
    """Entries of Q at rho = r/32 in [0, 1] (zero is not imposed outside the ball)."""
    return {k: trig_i(300, rho * np.pi / 2, Q_BDRY[k][0]) @ Q[k] @ trig_i(150, th, Q_BDRY[k][1]).T
            for k in Q}


def apply_Q(Qv, comps):
    """Q applied to a vector field given as three arrays (broadcast over trailing axes)."""
    out = []
    for i in range(3):
        s = 0
        for j in range(3):
            q = Qv[Q_INDEX[i][j]]
            s = s + (q[..., None] * comps[j] if comps[j].ndim == q.ndim + 1 else q * comps[j])
        out.append(s)
    return out


def load_eig(path):
    E = scipy.io.loadmat(path)
    return {"even": (E["eig_val_even"][:, 0].astype(float), E["eig_vec_even"].astype(float)),
            "odd": (E["eig_val_odd"][:, 0].astype(float), E["eig_vec_odd"].astype(float))}


# ---------------------------------------------------------------- residuals and projections

def even_residuals(U, phis, V, basis, Q, beta, th, inner):
    """Weighted residuals U.grad phi_j + phi_j.grad U + Q psi_j - lin(phi_j) with the stored pressures.

    Q psi_j (weighted by tan(beta)/cos(beta)) is added on the nodes beta < beta* marked by `inner`.
    """
    SU = U.series(beta, th)
    GU = U.gradient(beta, th, weighted=True)
    bi = beta[inner]
    rho = SCALE * np.tan(bi) / R_BALL
    Psi = basis.combine(rho, th, V)
    QPsi = apply_Q(eval_Q(Q, rho, th), Psi)
    wgt = (np.tan(bi) / np.cos(bi))[:, None]
    errs = []
    for j, fld in enumerate(phis):
        Sphi = fld.series(beta, th)
        Gphi = fld.gradient(beta, th, weighted=True)
        lin = fld.linear(beta, th)
        conv = [a + b for a, b in zip(transport(SU, Gphi), transport(Sphi, GU))]
        e = [conv[c] - lin[c] for c in range(3)]
        for c in range(3):
            e[c][inner, :] += QPsi[c][:, :, j] * wgt
        errs.append(e)
    return errs


def separable_solver(A1, B1, A2, B2):
    """Solver of A1 X B1 + A2 X B2 = C for symmetric A1, B2 >= 0 and A2, B1 > 0.

    The two pencils are diagonalized simultaneously: A1 Ua = A2 Ua diag(al) with
    Ua^T A2 Ua = 1 and B2 Vb = B1 Vb diag(bt) with Vb^T B1 Vb = 1.
    """
    from scipy.linalg import eigh as geigh
    al, Ua = geigh(A1, A2)
    bt, Vb = geigh(B2, B1)
    denom = al[:, None] + bt[None, :]
    return lambda C: Ua @ ((Ua.T @ C @ Vb) / denom) @ Vb.T


def pressure_gradient_tables(beta, th, kp, lp):
    """Weighted gradient of the pressure p = sum P_kl cos((2k-1) beta) cos((2l-2) theta).

    The radial component is Fr P Ta^T and the polar component Fi P Td^T, with the source
    operators of `SpectralField.linear` (boundary set ("10", "11")).
    """
    be = 1.0 / SCALE
    return (be * trig(kp, beta, "D_p_r", "10"), be * trig(kp, beta, "I", "10"),
            trig(lp, th, "I", "11"), trig(lp, th, "D", "11"))


def solenoidal_tables(beta, th, m0, m1):
    """Weighted solenoidal meridional fields of boundary set 3 with radial coefficients X (m0 x m1).

    The polar coefficients follow from the source's divergence-free map, so the radial
    component is Rb1 X Ta1^T and the polar component Rb2 X Ta2^T.
    """
    lbd = 2.0 * np.arange(1, m1 + 1)
    lbd = lbd * (lbd + 1)
    Rb1 = trig(m0, beta, "Tan", "00")
    Rb2 = trig(m0 + 1, beta, "Tan", "00") @ div_mat(m0, "00")
    Ta1 = trig(m1 + 1, th, "I", "11") @ conv_mat_dir1(m1, "11").T
    Ta2 = trig(m1, th, "I", "00") @ conv_mat_dir1(m1, "00").T @ np.diag(-1.0 / lbd)
    return Rb1, Ta1, Rb2, Ta2


def two_term_projector(R1, T1, R2, T2, wb, wt):
    """L2-orthogonal projection of (f0, f1) onto {(R1 X T1^T, R2 X T2^T)} in the weights wb x wt."""
    WB, WT = wb[:, None], wt[:, None]
    solve = separable_solver(R1.T @ (WB * R1), T1.T @ (WT * T1), R2.T @ (WB * R2), T2.T @ (WT * T2))

    def project(f0, f1):
        X = solve(R1.T @ (WB * f0 * WT.T) @ T1 + R2.T @ (WB * f1 * WT.T) @ T2)
        return R1 @ X @ T1.T, R2 @ X @ T2.T

    return project
