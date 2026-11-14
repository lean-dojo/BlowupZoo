"""Minimal dual-norm residual solves of L phi = -f (float64, untrusted).

The least-squares solver of `Spectral/lsq_solver.py` minimizes the code-weighted L2 norm of the
residual R = lfs(phi) + f. The determinant route measures the residual in the dual of the
energy space instead. Here the trial space is that of the least-squares solver (u1, u3, p of
one boundary set) and the residual is measured against a Galerkin test space V_T of
divergence-free fields (`energy_space.EnergySpace`):

    J(x) = b(R)^T G^-1 b(R),   b(R) = P^T W R (pairings with the basis of V_T),

with G the energy Gram of V_T. Its normal equations are A^T W P G^-1 P^T W A x = -A^T W P G^-1 P^T W f;
G^-1 is applied by the exact per-degree blocks of G, and the least-squares block preconditioner
is used for the outer conjugate gradients. The pressure is in the null space (V_T is
solenoidal) and keeps its starting value. With V_T larger than the trial velocity space the
minimum is a proper Petrov-Galerkin solution.
"""

import time

import numpy as np


class DualResidualSolver:
    def __init__(self, lsq, test_space):
        self.S = lsq
        self.T = test_space
        self.sc = np.sqrt(test_space.c)

    def _riesz_values(self, R):
        """Grid values P G^-1 P^T W R of the Galerkin representers of the residual fields."""
        b = self.T.pairing_vector(R)
        z = self.T.precondition(b)
        v = self.T.apply(z, outputs=(9, 10, 11))
        return [v[9 + i] / self.sc for i in range(3)], b, z

    def dual_sq(self, x, f):
        R = self.S.apply(x)
        R = [R[c] + f[c] for c in range(3)]
        _, b, z = self._riesz_values(R)
        return self.T.dot(b, z), np.array([np.sum(self.S.W * sum(R[c][k] ** 2 for c in range(3)))
                                            for k in range(R[0].shape[0])])

    def normal(self, x):
        v, _, _ = self._riesz_values(self.S.apply(x))
        return self.S.adjoint(v)

    def solve(self, f, x0, maxiter=60, rtol=1e-8, log=print):
        S = self.S
        v, _, _ = self._riesz_values(f)
        rhs = S.adjoint([-fc for fc in v])
        x = {k: a.copy() for k, a in x0.items()}
        r = {k: rhs[k] - a for k, a in self.normal(x).items()}
        z = S.precondition(r)
        p = {k: a.copy() for k, a in z.items()}
        rz = S._dot(r, z)
        r0 = np.sqrt(np.maximum(np.abs(rz), 1e-300))
        hist = []
        t0 = time.time()
        for it in range(maxiter):
            Ap = self.normal(p)
            alpha = rz / S._dot(p, Ap)
            x = S._axpy(alpha, p, x)
            r = S._axpy(-alpha, Ap, r)
            z = S.precondition(r)
            rz_new = S._dot(r, z)
            rel = np.sqrt(np.abs(rz_new)) / r0
            hist.append(float(np.max(rel)))
            if it % 10 == 0:
                log(f"  dual it {it}: max relative preconditioned residual {np.max(rel):.3e} "
                    f"({time.time() - t0:.0f} s)")
            if np.all(rel < rtol):
                break
            beta = rz_new / rz
            rz = rz_new
            p = S._axpy(beta, p, z)
        return x, hist
