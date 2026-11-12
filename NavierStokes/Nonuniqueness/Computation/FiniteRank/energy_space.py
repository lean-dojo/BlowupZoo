"""Galerkin energy space of divergence-free axisymmetric fields (float64, untrusted).

The space V consists of the exactly divergence-free spectral fields of one boundary set with
M radial and L angular coefficients (u1 and u3 free, u2 the polar overwrite of u1), as in the
least-squares solver of `Spectral/lsq_solver.py`. On V the energy form is

    E(h, g) = int grad h : grad g + c int h . g        (Euclidean volume on R^3),

and for an L2 field F the Galerkin representer z in V of the functional h -> int F . h solves
E(z, v) = <F, v> for all v in V. Then <F, G>_{V*} = E(z_F, z_G) is the Galerkin dual Gram: a
lower bound of the dual pairing over the whole energy space, and over the solenoidal fields of
the sector when V lies in it. It increases to that value as M and L grow.

All quantities are computed in the code convention of `Spectral/operators.py`: values and
gradients are multiplied by sin(beta) / cos(beta)^2 and integrated with weight
22 sin(theta) dbeta dtheta over the quadrant. Euclidean pairings, energy forms and dual
pairings are 4 pi 22^2 times the code values; with the ball eigenvectors of eig.mat
normalized in the quadrant convention (Euclidean / (4 pi)), the quadrant values (22^2 times
the code values) are those of the Euclidean problem with normalized ball modes.

The gradient terms of `operators.gradient_terms` carry the weight tan(beta); a pointwise factor
1 / cos(beta) gives the weight of the values. The normal operator of E on V decouples by
Legendre degree in the continuum, so the block of each degree, assembled exactly on the
quadrature grid, is the preconditioner of the conjugate gradient iteration.
"""

import sys
import time
from pathlib import Path

import numpy as np
from scipy.linalg import cho_factor, cho_solve

SPECTRAL = Path(__file__).resolve().parent.parent / "Spectral"
sys.path.insert(0, str(SPECTRAL))

from operators import Evaluator, gradient_terms, identity_terms  # noqa: E402
from spectral_basis import BOUNDARY_SETS, ODD_SETS, polar_map_matrices, \
    swirl_conversion  # noqa: E402

FAMS = ("u1", "u3")


class _Term:
    def __init__(self, out, fam, Lr, Lr0, R, D):
        self.out, self.fam, self.Lr, self.Lr0, self.R, self.D = out, fam, Lr, Lr0, R, D


class EnergySpace:
    """Divergence-free Galerkin space of one boundary set and its energy form with weight c."""

    NOUT = 12   # nine gradient components, then three values times sqrt(c)

    def __init__(self, bdry_index, M, L, beta, wb, theta, wt, c, scale=22.0, log=print):
        t0 = time.time()
        self.bdry_index, self.M, self.L, self.c = bdry_index, M, L, float(c)
        self.W = scale * np.outer(wb, wt)
        self.log = log
        self.odd = bdry_index in ODD_SETS
        ev = Evaluator(bdry_index, M, L, beta, theta)
        Dfirst, Drest, s = polar_map_matrices(M, L, bdry_index)
        self.polar = (Dfirst, Drest, s)
        self.conv = swirl_conversion(L, BOUNDARY_SETS[bdry_index]["u3"][1])
        inv_cos = np.broadcast_to((1.0 / np.cos(beta.x))[:, None], self.W.shape).copy()
        sc = np.full(self.W.shape, np.sqrt(self.c))
        raw = []
        for (i, j), ts in gradient_terms(bdry_index, scale).items():
            raw += [(3 * i + j, t, inv_cos) for t in ts]
        for i, ts in identity_terms("Tan").items():
            raw += [(9 + i, t, sc) for t in ts]
        self.terms = []
        for o, t, D in raw:
            Lr = ev.radial(t.comp, t.radial)
            Lr0 = None
            if ev.has_first(t.comp):
                Lr0 = ev.radial(t.comp, t.first if t.first is not None else t.radial, first=True)
            R = ev.angular(t.comp, t.angular)
            if t.comp == "u3":
                if Lr0 is not None:
                    raise ValueError("a first-column radial family of u3 is not supported")
                self.terms.append(_Term(o, "u3", Lr, None, self.conv @ R, D))
            elif t.comp == "u2":
                Lr0u = (Lr0 if Lr0 is not None else Lr) @ Dfirst if self.odd else None
                self.terms.append(_Term(o, "u1", Lr @ Drest, Lr0u, s[:, None] * R, D))
            elif t.comp == "u1":
                self.terms.append(_Term(o, "u1", Lr, Lr0, R, D))
            else:
                raise ValueError(t.comp)
        self.log(f"  energy space {bdry_index} {M}x{L}: setup {time.time() - t0:.1f} s, "
                 f"{len(self.terms)} terms")

    # coefficient dicts fam -> (M, L, nb)

    def zeros(self, nb):
        return {f: np.zeros((self.M, self.L, nb)) for f in FAMS}

    def from_fields(self, fields):
        """Coefficients of SpectralField objects of this boundary set (u2 is not used)."""
        x = self.zeros(len(fields))
        iz = np.linalg.inv(self.conv)
        for b, fld in enumerate(fields):
            if fld.u1.shape != (self.M, self.L) or fld.bdry_index != self.bdry_index:
                raise ValueError("field outside this space")
            x["u1"][:, :, b] = fld.u1
            x["u3"][:, :, b] = fld.u3 @ iz
        return x

    def _radial(self, t, C):
        M, L, nb = C.shape
        X = (t.Lr @ C.reshape(M, L * nb)).reshape(-1, L, nb)
        if t.Lr0 is not None:
            X[:, 0, :] = t.Lr0 @ C[:, 0, :]
        return X

    def apply(self, x, outputs=None):
        """Weighted gradient (outputs 0..8) and sqrt(c) times the values (9..11), each of shape
        (nb, nbeta, ntheta)."""
        outs = range(self.NOUT) if outputs is None else outputs
        out = {o: 0.0 for o in outs}
        for t in self.terms:
            if t.out not in out:
                continue
            X = self._radial(t, x[t.fam])
            out[t.out] = out[t.out] + np.einsum("ilb,lk->bik", X, t.R, optimize=True) * t.D
        return out

    def adjoint(self, Y):
        """Transpose of `apply` with the quadrature weights, for a dict output -> array."""
        nb = next(iter(Y.values())).shape[0]
        g = self.zeros(nb)
        for t in self.terms:
            if t.out not in Y:
                continue
            Z = Y[t.out] * (self.W * t.D)
            X = np.einsum("bik,lk->ilb", Z, t.R, optimize=True)
            G = (t.Lr.T @ X.reshape(X.shape[0], -1)).reshape(self.M, self.L, nb)
            if t.Lr0 is not None:
                G[:, 0, :] = t.Lr0.T @ X[:, 0, :]
            g[t.fam] += G
        return g

    def normal(self, x):
        return self.adjoint(self.apply(x))

    def pairing_vector(self, F):
        """b with b . x = code pairing of F (three weighted arrays (nb, nbeta, ntheta)) with
        the field of coefficients x."""
        g = self.adjoint({9 + i: F[i] for i in range(3)})
        return {k: v / np.sqrt(self.c) for k, v in g.items()}

    def gram(self, x, y=None):
        """Code energy Gram E(x_i, y_j) from the grid values."""
        ax = self.apply(x)
        ay = ax if y is None else self.apply(y)
        return sum(np.einsum("aik,bik->ab", ax[o] * self.W, ay[o], optimize=True)
                   for o in range(self.NOUT))

    def energy_parts(self, x):
        """Code values of |grad h|^2 and |h|^2 for each column."""
        ax = self.apply(x)
        g = sum(np.einsum("aik,aik->a", ax[o] * self.W, ax[o]) for o in range(9))
        m = sum(np.einsum("aik,aik->a", ax[o] * self.W, ax[o]) for o in range(9, 12)) / self.c
        return g, m

    @staticmethod
    def dot(a, b):
        return sum(np.einsum("mlb,mlb->b", a[f], b[f]) for f in FAMS)

    @staticmethod
    def dot_matrix(a, b):
        return sum(np.einsum("mla,mlb->ab", a[f], b[f]) for f in FAMS)

    # block preconditioner and conjugate gradients

    def build_preconditioner(self):
        t0 = time.time()
        M, L = self.M, self.L
        nblk = L
        offs = {"u1": 0, "u3": M}
        blocks = np.zeros((nblk, 2 * M, 2 * M))
        by_out = {o: [t for t in self.terms if t.out == o] for o in range(self.NOUT)}
        for o, ts in by_out.items():
            for a_pos, ta in enumerate(ts):
                for tb in ts[a_pos:]:
                    Dab = self.W * ta.D * tb.D
                    h = Dab @ (ta.R * tb.R).T              # (nbeta, L)
                    for d in range(nblk):
                        hd = h[:, d]
                        ra = ta.Lr0 if (d == 0 and ta.Lr0 is not None) else ta.Lr
                        rb = tb.Lr0 if (d == 0 and tb.Lr0 is not None) else tb.Lr
                        blk = ra.T @ (hd[:, None] * rb)
                        ia, ib = offs[ta.fam], offs[tb.fam]
                        blocks[d, ia:ia + M, ib:ib + M] += blk
                        if tb is not ta:
                            blocks[d, ib:ib + M, ia:ia + M] += blk.T
        self.pc = []
        for d in range(nblk):
            B = blocks[d]
            shift = 1e-14 * np.median(np.abs(np.diag(B)))
            self.pc.append(cho_factor(B + shift * np.eye(2 * M)))
        self.log(f"  energy blocks {time.time() - t0:.1f} s")

    def precondition(self, g):
        z = {f: np.empty_like(g[f]) for f in FAMS}
        for d, pc in enumerate(self.pc):
            v = np.concatenate([g["u1"][:, d, :], g["u3"][:, d, :]])
            w = cho_solve(pc, v)
            z["u1"][:, d, :] = w[:self.M]
            z["u3"][:, d, :] = w[self.M:]
        return z

    def solve(self, b, maxiter=100, rtol=1e-11, monitor=None):
        """Preconditioned conjugate gradients for E z = b, column by column."""
        nb = b["u1"].shape[2]
        x = self.zeros(nb)
        r = {k: v.copy() for k, v in b.items()}
        z = self.precondition(r)
        p = {k: v.copy() for k, v in z.items()}
        rz = self.dot(r, z)
        r0 = np.sqrt(np.maximum(rz, 1e-300))
        hist = []
        for it in range(maxiter):
            Ap = self.normal(p)
            alpha = rz / self.dot(p, Ap)
            for f in FAMS:
                x[f] += p[f] * alpha[None, None, :]
                r[f] -= Ap[f] * alpha[None, None, :]
            z = self.precondition(r)
            rz_new = self.dot(r, z)
            rel = np.sqrt(np.abs(rz_new)) / r0
            hist.append(rel)
            if monitor is not None:
                monitor(it, rel)
            if np.all(rel < rtol):
                break
            beta = rz_new / rz
            rz = rz_new
            for f in FAMS:
                p[f] = z[f] + p[f] * beta[None, None, :]
        return x, np.array(hist)
