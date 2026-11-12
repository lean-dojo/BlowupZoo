"""Ball modes psi_j, the compensation matrix Q and the right-hand sides Q psi_j.

The approximate eigenvectors of <u, Q v> = lambda <u, v>_E on the ball of radius R = 32 are
combinations of divergence-free Stokes-type modes built from spherical Bessel functions
J_{l+1/2}(alpha rho) / sqrt(rho) in the unit-ball variable rho = r / R: a poloidal pair (Y radial,
X polar) and a toroidal mode (Z azimuthal) for each degree l and each root alpha of the source's
boundary functions f_Y, f_Z. The even group (even sector) has Y/X modes of even l and Z modes of
odd l; the odd group the opposite parities, and contains the constant field e_z (l = 1, alpha = 0).

Q is stored with the radial variable x = (pi / 2) rho, so its expansion uses cos((2n-1) x) and
sin(2n x) in x. Right-hand sides are returned with the weight tan(beta)/cos(beta) of the code
convention, on beta nodes with beta <= arctan(R / 22).
"""

import h5py
import numpy as np
from scipy.io import loadmat
from scipy.special import jv

from spectral_basis import Nodes, conversion_matrix, trig_table

R_BALL = 32.0
Q_BOUNDARY = {"A11": ("10", "11"), "A12": ("10", "00"), "A13": ("00", "01"),
              "A22": ("10", "11"), "A23": ("00", "00"), "A33": ("00", "11")}
Q_KEYS = (("A11", "A12", "A13"), ("A12", "A22", "A23"), ("A13", "A23", "A33"))


def _roots(table):
    out = []
    for row in table:
        lst = [row[0]]
        for v in row[1:]:
            if v == 0:
                break
            lst.append(v)
        out.append(lst)
    return out


class BallModes:
    def __init__(self, data_dir):
        bz = loadmat(f"{data_dir}/bessel_zeros.mat")
        self.Y = _roots(bz["Y_zeros"])
        self.Z = _roots(bz["Z_zeros"])
        E = loadmat(f"{data_dir}/eig.mat")
        self.eigval = {"even": E["eig_val_even"][:, 0], "odd": E["eig_val_odd"][:, 0]}
        self.eigvec = {"even": E["eig_vec_even"], "odd": E["eig_vec_odd"]}
        with h5py.File(f"{data_dir}/approx_Q.mat", "r") as f:
            self.Q = {k: f[k][()].T for k in Q_BOUNDARY}

    @staticmethod
    def radial(l, alpha, rho, vari):
        """Radial profile of the Y, X or Z mode of degree l and root alpha at rho >= 0."""
        if l == 1 and alpha == 0:
            return np.ones_like(rho)
        out = np.zeros_like(rho)
        pos = rho > 0
        r = rho[pos]
        if vari == "Z":
            out[pos] = jv(l + 0.5, alpha * r) / np.sqrt(r)
            return out
        A = -(alpha ** 2 - (l + 2) * (l - 1)) * jv(l + 0.5, alpha) / alpha ** 1.5
        B = (alpha ** 2 - l * (l - 1) * (l + 2)) / alpha ** 1.5
        if vari == "X":
            out[pos] = A * r ** (l - 1) + (B / (l * (l + 1))) * (
                alpha * jv(l - 0.5, alpha * r) - l * jv(l + 0.5, alpha * r) / r) / np.sqrt(r)
        else:
            out[pos] = l * A * r ** (l - 1) + B * jv(l + 0.5, alpha * r) / r ** 1.5
        if l == 1:
            out[~pos] = A + np.sqrt(2 / np.pi) / 3 * B * alpha ** 1.5
        return out

    def psi(self, group, rho, theta):
        """Components (Y, X, Z) of all eigenvectors of a group on the grid rho x theta, as
        arrays of shape (len(rho), len(theta), m)."""
        V = self.eigvec[group]
        m = V.shape[1]
        lmax = max(len(self.Y), len(self.Z))
        lh = (lmax + 1) // 2
        ang = {b: conversion_matrix(lh, b) @ trig_table(lh + (b == "11"), theta, "I", b).T
               for b in ("00", "01", "10", "11")}
        cy, cx, cz = (("11", "00", "01") if group == "even" else ("10", "01", "00"))
        comps = [np.zeros((len(rho), len(theta), m)) for _ in range(3)]
        cur = 0
        want = 0 if group == "even" else 1
        for l in range(1, len(self.Y) + 1):
            if l % 2 != want:
                continue
            roots = self.Y[l - 1]
            C = V[cur:cur + len(roots)]
            cur += len(roots)
            uy = np.stack([self.radial(l, a, rho, "Y") for a in roots], 1) @ C
            ux = np.stack([self.radial(l, a, rho, "X") for a in roots], 1) @ C
            row = (l + 1) // 2 - 1
            comps[0] += uy[:, None, :] * ang[cy][row][None, :, None]
            comps[1] += ux[:, None, :] * ang[cx][row][None, :, None]
        for l in range(1, len(self.Z) + 1):
            if l % 2 == want:
                continue
            roots = self.Z[l - 1]
            C = V[cur:cur + len(roots)]
            cur += len(roots)
            uz = np.stack([self.radial(l, a, rho, "Z") for a in roots], 1) @ C
            comps[2] += uz[:, None, :] * ang[cz][(l + 1) // 2 - 1][None, :, None]
        assert cur == V.shape[0], (cur, V.shape)
        return comps

    def q_values(self, rho, theta):
        x = Nodes(x=rho * np.pi / 2)
        out = {}
        for k, (br, bt) in Q_BOUNDARY.items():
            C = self.Q[k]
            radial = trig_table(C.shape[0], x, "I", br) @ C
            out[k] = radial @ trig_table(C.shape[1], theta, "I", bt).T
        return out

    def rhs(self, group, beta, theta, scale=22.0):
        """Weighted Q psi_j on beta nodes inside the ball: list of 3 arrays (nb, nt, m)."""
        b = beta.x
        rho = np.tan(b) * scale / R_BALL
        P = self.psi(group, rho, theta)
        Qv = self.q_values(rho, theta)
        w = (np.tan(b) / np.cos(b))[:, None, None]
        return [sum(Qv[Q_KEYS[i][j]][:, :, None] * P[j] for j in range(3)) * w for i in range(3)]
