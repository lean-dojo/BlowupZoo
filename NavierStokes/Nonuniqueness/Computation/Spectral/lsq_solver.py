"""Galerkin least-squares solver for L_Ubar phi = -f on one axisymmetric sector.

The unknown phi lies in the exactly divergence-free spectral space of a boundary set: free
coefficients are the radial u1 (Legendre family P_l), the swirl u3 and the pressure p (both
re-expressed in their Legendre families for the solve), while the polar u2 is the polar
overwrite of u1. The residual lfs(phi) + f, in the code-weighted L2 norm (proportional to the
Euclidean L2(R^3) norm), is minimised over these coefficients. The discrete norm uses
Gauss-Legendre nodes in beta, split at arctan(32/22) where the right-hand sides Q psi_j stop, and
the exact rule in theta.

The normal equations are solved by a Krylov method (preconditioned conjugate gradients or
restarted GMRES) with a per-angular-mode block preconditioner: for every Legendre degree the
exact diagonal block of the normal matrix, including the convection terms, is assembled and
factored by Cholesky. Several right-hand sides are processed together.
"""

import time

import numpy as np
from scipy.linalg import cho_factor, cho_solve

from operators import Evaluator, gradient_terms, linear_terms, value_terms
from spectral_basis import BOUNDARY_SETS, ODD_SETS, polar_map_matrices, pressure_conversion, \
    swirl_conversion

FAMILIES = ("u1", "u3", "p")


class SolverTerm:
    def __init__(self, out, fam, Lr, Lr0, R, D):
        self.out = out      # output component 0, 1, 2
        self.fam = fam      # unknown family u1, u3 or p
        self.Lr = Lr        # radial table (nodes x M) for angular columns >= 1
        self.Lr0 = Lr0      # radial table for column 0 (odd boundary set) or None
        self.R = R          # angular table (L x theta nodes) in the unknown's basis
        self.D = D          # pointwise multiplier on the grid, or a scalar


class GalerkinLSQ:
    def __init__(self, profile, bdry_index, M, L, beta, wb, theta, wt, scale=22.0, log=print):
        t0 = time.time()
        self.bdry_index, self.M, self.L = bdry_index, M, L
        self.beta, self.theta = beta, theta
        self.W = scale * np.outer(wb, wt)
        self.log = log
        ev = Evaluator(bdry_index, M, L, beta, theta)
        pe = Evaluator(profile.bdry_index, profile.M, profile.L, beta, theta)
        U = pe.evaluate_all(profile, value_terms())
        gU = pe.evaluate_all(profile, gradient_terms(profile.bdry_index, profile.scale))
        Dfirst, Drest, s = polar_map_matrices(M, L, bdry_index)
        self.polar = (Dfirst, Drest, s)
        conv = {"u3": swirl_conversion(L, BOUNDARY_SETS[bdry_index]["u3"][1]),
                "p": pressure_conversion(L, BOUNDARY_SETS[bdry_index]["p"][1])}
        self.conv = conv
        self.odd = bdry_index in ODD_SETS
        raw = []
        for o, ts in linear_terms(bdry_index, scale).items():
            raw += [(o, t, -1.0) for t in ts]
        for (i, j), ts in gradient_terms(bdry_index, scale).items():
            raw += [(j, t, U[i]) for t in ts]
        for i, ts in value_terms().items():
            for j in range(3):
                raw += [(j, t, gU[(i, j)]) for t in ts]
        self.terms = []
        for o, t, D in raw:
            Lr = ev.radial(t.comp, t.radial)
            Lr0 = None
            if ev.has_first(t.comp):
                Lr0 = ev.radial(t.comp, t.first if t.first is not None else t.radial, first=True)
            R = ev.angular(t.comp, t.angular)
            if t.comp in conv and Lr0 is not None:
                # The source switches the radial family on the first trigonometric column of
                # this component, so in the Legendre unknowns the term splits in two.
                C = conv[t.comp]
                self.terms.append(SolverTerm(o, t.comp, Lr0, None, C[:, :1] @ R[:1], D))
                self.terms.append(SolverTerm(o, t.comp, Lr, None, C[:, 1:] @ R[1:], D))
                continue
            if t.comp == "u2":
                fam = "u1"
                Lr0 = (Lr0 if Lr0 is not None else Lr) @ Dfirst if self.odd else None
                Lr = Lr @ Drest
                R = s[:, None] * R
            elif t.comp in conv:
                fam = t.comp
                R = conv[t.comp] @ R
            else:
                fam = t.comp
            self.terms.append(SolverTerm(o, fam, Lr, Lr0, R, D))
        self.log(f"  operator setup {time.time() - t0:.1f} s, {len(self.terms)} terms")

    # coefficient vectors: dict fam -> array (M, L, nb)

    def zeros(self, nb):
        return {f: np.zeros((self.M, self.L, nb)) for f in FAMILIES}

    def _radial(self, t, C):
        M, L, nb = C.shape
        X = (t.Lr @ C.reshape(M, L * nb)).reshape(-1, L, nb)
        if t.Lr0 is not None:
            X[:, 0, :] = t.Lr0 @ C[:, 0, :]
        return X

    def apply(self, x):
        """Values lfs(phi(x)) on the grid: a list of 3 arrays of shape (nb, nbeta, ntheta)."""
        out = [0.0, 0.0, 0.0]
        for t in self.terms:
            X = self._radial(t, x[t.fam])                       # (nbeta, L, nb)
            V = np.einsum("ilb,lk->bik", X, t.R, optimize=True)
            out[t.out] = out[t.out] + V * t.D
        return out

    def adjoint(self, Y):
        """Transpose of apply with the quadrature weights: Y -> A^T W Y."""
        nb = Y[0].shape[0]
        g = self.zeros(nb)
        WY = [y * self.W for y in Y]
        for t in self.terms:
            Z = WY[t.out] * t.D                                  # (nb, nbeta, ntheta)
            X = np.einsum("bik,lk->ilb", Z, t.R, optimize=True)  # (nbeta, L, nb)
            G = (t.Lr.T @ X.reshape(X.shape[0], -1)).reshape(self.M, self.L, nb)
            if t.Lr0 is not None:
                G[:, 0, :] = t.Lr0.T @ X[:, 0, :]
            g[t.fam] += G
        return g

    def normal(self, x):
        return self.adjoint(self.apply(x))

    def residual_sq(self, x, f):
        r = self.apply(x)
        return np.array([sum(np.sum(self.W * (r[c][b] + f[c][b]) ** 2) for c in range(3))
                         for b in range(x["u1"].shape[2])])

    # block preconditioner

    def build_preconditioner(self, merge_low=1, keep_blocks=False):
        """Exact diagonal blocks of the normal matrix, one per Legendre degree; the lowest
        `merge_low` degrees form a single block that also keeps their mutual coupling."""
        t0 = time.time()
        nblk = self.L if self.odd else self.L + 1
        M = self.M
        units = {}
        for d in range(nblk):
            o = {}
            for fam in FAMILIES:
                j = d if self.odd else (d if fam == "p" else d - 1)
                if 0 <= j < self.L:
                    o[fam] = j
            units[d] = o
        merge_low = max(1, min(merge_low, nblk))
        groups = [list(range(merge_low))] + [[d] for d in range(merge_low, nblk)]
        offs = []
        for g in groups:
            o, n = {}, 0
            for d in g:
                for fam in FAMILIES:
                    if fam in units[d]:
                        o[(d, fam)] = (n, units[d][fam])
                        n += M
            offs.append(o)
        blocks = [np.zeros((sum(1 for _ in o) * M,) * 2) for o in offs]

        def aligned(t):
            A = np.zeros((nblk, t.R.shape[1]))
            for d in range(nblk):
                if t.fam in units[d]:
                    A[d] = t.R[units[d][t.fam]]
            return A

        def radial(t, j):
            return t.Lr0 if (j == 0 and t.Lr0 is not None) else t.Lr

        AR = [aligned(t) for t in self.terms]
        by_out = {o: [i for i, t in enumerate(self.terms) if t.out == o] for o in range(3)}
        low = groups[0]
        for o, idx in by_out.items():
            for a_pos, a in enumerate(idx):
                ta = self.terms[a]
                for b in idx[a_pos:]:
                    tb = self.terms[b]
                    Dab = self.W * (ta.D * tb.D)
                    if np.isscalar(Dab):
                        Dab = np.broadcast_to(Dab, self.W.shape)
                    h = Dab @ (AR[a] * AR[b]).T                   # (nbeta, nblk)
                    for gi in range(1 if merge_low > 1 else 0, len(groups)):
                        d = groups[gi][0]
                        if (d, ta.fam) not in offs[gi] or (d, tb.fam) not in offs[gi]:
                            continue
                        hd = h[:, d]
                        if not np.any(hd):
                            continue
                        ia, ja = offs[gi][(d, ta.fam)]
                        ib, jb = offs[gi][(d, tb.fam)]
                        blk = radial(ta, ja).T @ (hd[:, None] * radial(tb, jb))
                        blocks[gi][ia:ia + M, ib:ib + M] += blk
                        if a != b:
                            blocks[gi][ib:ib + M, ia:ia + M] += blk.T
                    if merge_low > 1:
                        pairs = [(ta, tb, a, b)] + ([(tb, ta, b, a)] if a != b else [])
                        for tx, ty, x, y in pairs:
                            hx = np.einsum("ik,dk,ek->ide", Dab, AR[x][low], AR[y][low])
                            for d1 in low:
                                for d2 in low:
                                    if (d1, tx.fam) not in offs[0] or (d2, ty.fam) not in offs[0]:
                                        continue
                                    hd = hx[:, d1, d2]
                                    if not np.any(hd):
                                        continue
                                    i1, j1 = offs[0][(d1, tx.fam)]
                                    i2, j2 = offs[0][(d2, ty.fam)]
                                    blocks[0][i1:i1 + M, i2:i2 + M] += \
                                        radial(tx, j1).T @ (hd[:, None] * radial(ty, j2))
        self.blocks = blocks if keep_blocks else None
        self.pc = []
        for B in blocks:
            shift = 1e-14 * np.median(np.abs(np.diag(B)))
            self.pc.append(cho_factor(B + shift * np.eye(len(B))))
        self.offs = offs
        self.log(f"  block preconditioner {time.time() - t0:.1f} s, {len(groups)} blocks "
                 f"(lowest {merge_low} degrees merged)")

    def precondition(self, g):
        nb = g["u1"].shape[2]
        z = self.zeros(nb)
        for gi, o in enumerate(self.offs):
            order = sorted(o.items(), key=lambda kv: kv[1][0])
            v = np.concatenate([g[fam][:, j, :] for (d, fam), (n, j) in order])
            w = cho_solve(self.pc[gi], v)
            for (d, fam), (n, j) in o.items():
                z[fam][:, j, :] = w[n:n + self.M]
        return z

    # Krylov solvers on the normal equations A^T W A x = -A^T W f

    @staticmethod
    def _dot(a, b):
        return sum(np.einsum("mlb,mlb->b", a[f], b[f]) for f in FAMILIES)

    @staticmethod
    def _axpy(alpha, x, y):
        return {f: y[f] + x[f] * alpha[None, None, :] for f in FAMILIES}

    def solve_cg(self, f, x0=None, maxiter=200, rtol=1e-12, monitor=None, deflation=None):
        """Preconditioned conjugate gradients on the normal equations. `deflation` is a list of
        coefficient dicts (one column each) spanning directions removed from the Krylov space
        (deflated CG of Saad, Yeung, Erhel and Guyomarc'h): the iterates keep the residual
        orthogonal to them, which removes isolated small eigenvalues they approximate."""
        nb = f[0].shape[0]
        x = self.zeros(nb) if x0 is None else {k: v.copy() for k, v in x0.items()}
        rhs = self.adjoint([-fc for fc in f])
        Z = NZ = Einv = None
        if deflation:
            Z = [{k: np.repeat(v, nb, axis=2) for k, v in z.items()} for z in deflation]
            NZ = [self.normal(z) for z in Z]
            E = np.array([[self._dot(Z[i], NZ[j])[0] for j in range(len(Z))]
                          for i in range(len(Z))])
            Einv = np.linalg.inv(E)

        def project(v, w):
            """v - Z E^{-1} (N Z)^T w (columnwise)."""
            if Z is None:
                return v
            c = Einv @ np.array([self._dot(NZ[i], w) for i in range(len(Z))])
            out = {k: vv.copy() for k, vv in v.items()}
            for i in range(len(Z)):
                out = self._axpy(-c[i], Z[i], out)
            return out

        r = {k: rhs[k] - v for k, v in self.normal(x).items()}
        if Z is not None:
            c = Einv @ np.array([self._dot(Z[i], r) for i in range(len(Z))])
            for i in range(len(Z)):
                x = self._axpy(c[i], Z[i], x)
                r = self._axpy(-c[i], NZ[i], r)
        z = self.precondition(r)
        p = project(z, z)
        rz = self._dot(r, z)
        r0 = np.sqrt(np.maximum(self._dot(rhs, self.precondition(rhs)), 1e-300))
        hist = []
        for it in range(maxiter):
            Ap = self.normal(p)
            alpha = rz / self._dot(p, Ap)
            x = self._axpy(alpha, p, x)
            r = self._axpy(-alpha, Ap, r)
            z = self.precondition(r)
            rz_new = self._dot(r, z)
            rel = np.sqrt(np.abs(rz_new)) / r0
            hist.append(rel)
            if monitor is not None:
                monitor(it, x, rel)
            if np.all(rel < rtol):
                break
            beta = rz_new / rz
            rz = rz_new
            p = project(self._axpy(beta, p, z), z)
        return x, np.array(hist)

    def solve_gmres(self, f, x0=None, restart=40, maxiter=200, rtol=1e-12, monitor=None):
        """Right-preconditioned restarted GMRES on the normal equations, column by column."""
        nb = f[0].shape[0]
        x = self.zeros(nb) if x0 is None else {k: v.copy() for k, v in x0.items()}
        rhs = self.adjoint([-fc for fc in f])
        hist = []
        bnorm = np.sqrt(self._dot(rhs, rhs))
        total = 0
        while total < maxiter:
            r = {k: rhs[k] - v for k, v in self.normal(x).items()}
            beta0 = np.sqrt(self._dot(r, r))
            V = [{k: v / beta0[None, None, :] for k, v in r.items()}]
            H = np.zeros((restart + 1, restart, nb))
            Z = []
            k_used = 0
            for k in range(restart):
                z = self.precondition(V[k])
                Z.append(z)
                w = self.normal(z)
                for i in range(k + 1):
                    H[i, k] = self._dot(w, V[i])
                    w = self._axpy(-H[i, k], V[i], w)
                H[k + 1, k] = np.sqrt(self._dot(w, w))
                V.append({kk: vv / H[k + 1, k][None, None, :] for kk, vv in w.items()})
                k_used = k + 1
                total += 1
                res = []
                for b in range(nb):
                    e1 = np.zeros(k_used + 1)
                    e1[0] = beta0[b]
                    y, *_ = np.linalg.lstsq(H[:k_used + 1, :k_used, b], e1, rcond=None)
                    res.append(np.linalg.norm(H[:k_used + 1, :k_used, b] @ y - e1) / bnorm[b])
                hist.append(np.array(res))
                if np.all(hist[-1] < rtol) or total >= maxiter:
                    break
            for b in range(nb):
                e1 = np.zeros(k_used + 1)
                e1[0] = beta0[b]
                y, *_ = np.linalg.lstsq(H[:k_used + 1, :k_used, b], e1, rcond=None)
                for i in range(k_used):
                    for fam in FAMILIES:
                        x[fam][:, :, b] += y[i] * Z[i][fam][:, :, b]
            if monitor is not None:
                monitor(total, x, hist[-1])
            if np.all(hist[-1] < rtol):
                break
        return x, np.array(hist)

    # conversion to and from the source layout

    def to_field_arrays(self, x, b):
        """Source-layout coefficient arrays (u1, u2, u3, p) of column b."""
        c1 = x["u1"][:, :, b]
        u3 = x["u3"][:, :, b] @ self.conv["u3"]
        p = x["p"][:, :, b] @ self.conv["p"]
        Dfirst, Drest, s = self.polar
        u2 = Drest @ c1
        if self.odd:
            u2[:, 0] = Dfirst @ c1[:, 0]
        return c1, u2 * s[None, :], u3, p

    def from_fields(self, fields):
        nb = len(fields)
        x = self.zeros(nb)
        iz = np.linalg.inv(self.conv["u3"])
        ip = np.linalg.inv(self.conv["p"])
        for b, fld in enumerate(fields):
            x["u1"][:, :, b] = fld.u1
            x["u3"][:, :, b] = fld.u3 @ iz
            x["p"][:, :, b] = fld.p @ ip
        return x
