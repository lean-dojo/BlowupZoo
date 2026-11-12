"""Operators of the self-similar Navier-Stokes system on spectral fields.

With r = a tan(beta) (a = 22) and a field stored as U / cos(beta), every operator below returns
the value of the corresponding physical quantity times the weight sin(beta) / cos(beta)^2, so
that the code-convention L2 norm is a * int int |.|^2 sin(theta) dbeta dtheta over the quadrant
and the Euclidean L2(R^3) norm is sqrt(4 pi) * a times it.

The source linear operator (get_linear) is lin(U, P) = U/2 + x.grad U/2 + Laplacian U - grad P in
the scaled variables, and the source left-hand side of the linearized equation is
lfs(phi) = Ubar.grad phi + phi.grad Ubar - lin(phi, pi), the operator L^U of HWY Section 4.1 (the
display before (4.1)) written with the gradient of the pressure pi, in the stored pressure sign,
for the Leray projection. The stationary residual is Ubar.grad Ubar - lin(Ubar, Pbar).
"""

import numpy as np

from ddarith import dd_matmul
from spectral_basis import BOUNDARY_SETS, ODD_SETS, angular_counts, conv_for, trig_table

COMPONENTS = ("u1", "u2", "u3", "p")


class Term:
    """One separable term: radial keys (with coefficients), radial keys for the first angular
    column (odd boundary set) and an angular key, acting on one input component."""

    def __init__(self, comp, radial, angular, first=None):
        self.comp = comp
        self.radial = radial
        self.angular = angular
        self.first = first


def linear_terms(bdry_index, scale):
    """Output component index -> terms of lin (source get_linear, transpose = false)."""
    al = scale ** -2
    be = 1.0 / scale
    z = [("zero", 0.0)]
    return {
        0: [Term("u1", [("Cot", al)], "Laplacian_r_θ", z),
            Term("u1", [("Laplacian_r_r", al), ("Scale", 1.0)], "I",
                 [("Laplacian_r_odd", al), ("Scale", 1.0)]),
            Term("u2", [("Cot", al)], "Laplacian_θ_r_r", z),
            Term("p", [("D_p_r", be)], "I")],
        1: [Term("u2", [("Cot", al)], "Laplacian_θ_θ", z),
            Term("u2", [("Laplacian_θ_r", al), ("Scale", 1.0)], "I",
                 [("Laplacian_θ_odd", al), ("Scale", 1.0)]),
            Term("u1", [("Cot", 2 * al)], "D", [("Laplacian_inter_odd", 2 * al)]),
            Term("p", [("I", be)], "D")],
        2: [Term("u3", [("Cot", al)], "Laplacian_ϕ_θ"),
            Term("u3", [("Laplacian_ϕ_r", al), ("Scale", 1.0)], "I")],
    }


def gradient_terms(bdry_index, scale):
    """Index (i, j) of A_ij -> terms of the tan-weighted gradient (source get_gradient)."""
    a = 1.0 / scale
    odd = bdry_index in ODD_SETS
    k1 = [("D11_r_w", -a / 2)] if odd else None
    k0 = [("zero", 0.0)] if odd else None
    return {
        (0, 0): [Term("u1", [("D11_r_w", a)], "I")],
        (0, 1): [Term("u2", [("D21_θ_w", a)], "I")],
        (0, 2): [Term("u3", [("D31_ϕ_w", a)], "I")],
        (1, 0): [Term("u1", [("D12_r_w", a)], "D", k1), Term("u2", [("D12_θ_w", -a)], "I", k0)],
        (1, 1): [Term("u1", [("D22_r_w", a)], "I", k1), Term("u2", [("D22_θ_w", a)], "D", k0)],
        (1, 2): [Term("u3", [("D32_ϕ_w", a)], "D")],
        (2, 0): [Term("u3", [("D13_ϕ_w", -a)], "I")],
        (2, 1): [Term("u3", [("D23_ϕ_w", -a)], "Cot")],
        (2, 2): [Term("u1", [("D33_r_w", a)], "I", k1), Term("u2", [("D33_θ_w", a)], "Cot", k0)],
    }


def identity_terms(weight="Tan"):
    return {0: [Term("u1", [(weight, 1.0)], "I")], 1: [Term("u2", [(weight, 1.0)], "I")],
            2: [Term("u3", [(weight, 1.0)], "I")]}


def value_terms():
    return {0: [Term("u1", [("I", 1.0)], "I")], 1: [Term("u2", [("I", 1.0)], "I")],
            2: [Term("u3", [("I", 1.0)], "I")]}


class Evaluator:
    """Cached radial and angular tables for one boundary set on fixed nodes."""

    def __init__(self, bdry_index, M, L, beta, theta, dd=False):
        self.bdry_index = bdry_index
        self.M, self.L = M, L
        self.beta, self.theta = beta, theta
        self.dd = dd
        self._rad = {}
        self._ang = {}
        self.acount = angular_counts(bdry_index, L)
        self.rcount = {"u1": M, "u2": M + 1, "u3": M, "p": M}

    def radial(self, comp, keys, first=False):
        rad = BOUNDARY_SETS[self.bdry_index][comp][0]
        bd = (rad[0] if first else rad[1]) if not isinstance(rad, str) else rad
        tag = (comp, tuple(keys), bd)
        if tag not in self._rad:
            N = self.rcount[comp]
            tab = None
            for key, c in keys:
                t = trig_table(N, self.beta, key, bd, self.dd) * c
                tab = t if tab is None else tab + t
            self._rad[tag] = tab
        return self._rad[tag]

    def angular(self, comp, key):
        """Matrix (coefficient angular index x nodes) including the Legendre conversion."""
        tag = (comp, key)
        if tag not in self._ang:
            bd = BOUNDARY_SETS[self.bdry_index][comp][1]
            T = trig_table(self.acount[comp], self.theta, key, bd, self.dd).T
            C = conv_for(comp, self.bdry_index, self.L, self.dd)
            if C is not None:
                T = dd_matmul(C, T) if self.dd else C @ T
            self._ang[tag] = T
        return self._ang[tag]

    def has_first(self, comp):
        return not isinstance(BOUNDARY_SETS[self.bdry_index][comp][0], str)

    def apply_radial(self, term, C):
        mul = dd_matmul if self.dd else np.matmul
        X = mul(self.radial(term.comp, term.radial), C)
        if self.has_first(term.comp):
            keys = term.first if term.first is not None else term.radial
            X[:, 0] = mul(self.radial(term.comp, keys, first=True), C[:, :1])[:, 0]
        return X

    def evaluate(self, field, terms):
        """Sum of the terms applied to the field's coefficients, on the node grid."""
        mul = dd_matmul if self.dd else np.matmul
        out = None
        for t in terms:
            X = self.apply_radial(t, field.coefficient(t.comp))
            v = mul(X, self.angular(t.comp, t.angular))
            out = v if out is None else out + v
        return out

    def evaluate_all(self, field, termdict):
        return {k: self.evaluate(field, v) for k, v in termdict.items()}


def convection(A_vals, grad_B):
    """(A . grad) B with A values (unweighted) and the tan-weighted gradient grad_B[(i, j)]."""
    return [A_vals[0] * grad_B[(0, j)] + A_vals[1] * grad_B[(1, j)] + A_vals[2] * grad_B[(2, j)]
            for j in range(3)]


class LinearizedOperator:
    """Source lfs(phi) = Ubar.grad phi + phi.grad Ubar - lin(phi) on fixed nodes, with Ubar
    values and gradient precomputed."""

    def __init__(self, profile, bdry_index, M, L, beta, theta, dd=False):
        self.ev = Evaluator(bdry_index, M, L, beta, theta, dd)
        prof = Evaluator(profile.bdry_index, profile.M, profile.L, beta, theta, dd)
        self.U = prof.evaluate_all(profile, value_terms())
        self.gradU = prof.evaluate_all(profile, gradient_terms(profile.bdry_index, profile.scale))
        self.scale = profile.scale
        self.bdry_index = bdry_index
        self.lin = linear_terms(bdry_index, profile.scale)
        self.grad = gradient_terms(bdry_index, profile.scale)
        self.vals = value_terms()

    def apply(self, field):
        lin = self.ev.evaluate_all(field, self.lin)
        g = self.ev.evaluate_all(field, self.grad)
        v = self.ev.evaluate_all(field, self.vals)
        c1 = convection(self.U, g)
        c2 = convection(v, self.gradU)
        return [c1[j] + c2[j] - lin[j] for j in range(3)]

    def identity(self, field, weight="Tan"):
        return [self.ev.evaluate(field, t) for t in identity_terms(weight).values()]


def stationary_residual(profile, beta, theta, dd=False):
    """Source stationary residual Ubar.grad Ubar - lin(Ubar) (weighted)."""
    ev = Evaluator(profile.bdry_index, profile.M, profile.L, beta, theta, dd)
    U = ev.evaluate_all(profile, value_terms())
    g = ev.evaluate_all(profile, gradient_terms(profile.bdry_index, profile.scale))
    lin = ev.evaluate_all(profile, linear_terms(profile.bdry_index, profile.scale))
    c = convection(U, g)
    return [c[j] - lin[j] for j in range(3)]
