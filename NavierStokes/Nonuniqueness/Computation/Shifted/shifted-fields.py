#!/usr/bin/env python3
"""The odd finite-rank fields of the eigenvalue bracket (float64, untrusted).

For a spectral shift mu the 25 odd fields solve (lfs + mu) phi_j = -Q psi_j in the least-squares
sense of `Spectral/lsq_solver.py`, lfs the coercive linearization at the frozen candidate, Q psi_j
the compensated ball eigenfunctions (`FiniteRank/ball_input.py`, frame `lean`), on the
set-4 Galerkin space --space M L (M = 299 keeps the top radial row of the stored 300 x 150 arrays
zero). The shift enters the operator as mu times `identity_terms("Tan")`. The stage also reports
the untrusted determinant-route quantities at that shift: the crude residual delta and
amplification t_G of `FiniteRank/finite-rank-fields.py` (L2 Grams over c) and the sign of
det(1 + Lambda). Nothing here is a bound; the Lean certificates check the stored fields.

Usage: shifted-fields.py --data DATA --eigen EIG --profile REFINED --mu MU --space 299 150 --out OUT
"""
import argparse, json, math, sys, time, importlib.util
from pathlib import Path
import numpy as np

REPO = Path(__file__).resolve().parent.parent
for d in ("FiniteRank", "Spectral", "Closure"):
    sys.path.insert(0, str(REPO / d))
import ball_input
import operators as ops
import lsq_solver
from ball_modes import BallModes
from energy_space import EnergySpace
from quadrature import exact_rule, gauss_beta
from spectral_basis import Nodes, SpectralField, load_field

SCALE = 22.0
QUAD = SCALE ** 2
BETA_BALL = float(np.arctan(32.0 / 22.0))

def shifted_linear_terms(mu):
    base = ops.linear_terms
    def lt(bdry, scale):
        out = base(bdry, scale)
        comps = ("u1", "u2", "u3")
        return {o: ts + [ops.Term(comps[o], [("Tan", -mu)], "I")] for o, ts in out.items()}
    return lt

def sqrtm_psd(A):
    w, V = np.linalg.eigh((A + A.T) / 2)
    return V @ np.diag(np.sqrt(np.clip(w, 0, None))) @ V.T

def lmax(A):
    return float(np.linalg.eigvalsh((A + A.T) / 2)[-1])

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", required=True)
    ap.add_argument("--eigen", required=True)
    ap.add_argument("--profile", required=True)
    ap.add_argument("--mu", type=float, required=True)
    ap.add_argument("--space", type=int, nargs=2, default=[200, 100])
    ap.add_argument("--solve-grid", type=int, nargs=3, default=[500, 350, 450])
    ap.add_argument("--eval-grid", type=int, nargs=3, default=[700, 500, 612])
    ap.add_argument("--maxiter", type=int, default=300)
    ap.add_argument("--rtol", type=float, default=1e-9)
    ap.add_argument("--merge-low", type=int, default=8)
    ap.add_argument("--c", type=float, default=0.493)
    ap.add_argument("--out", required=True)
    ap.add_argument("--x0")
    a = ap.parse_args()
    ball_input.use_frame("lean")
    ball_input.use_eigen(a.eigen)
    up = load_field(a.profile, 2)
    bm = BallModes(a.data)
    lam = bm.eigval["odd"].astype(float)
    m = len(lam)
    bd = 4
    t0 = time.time()
    n1, n2, N1 = a.solve_grid
    beta, wb = gauss_beta([(0.0, BETA_BALL, n1), (BETA_BALL, np.pi / 2, n2)])
    _, _, th, wt = exact_rule(4, N1)
    F = bm.rhs("odd", Nodes(x=beta.x[:n1]), th)
    f = [np.zeros((m, len(beta), len(th))) for _ in range(3)]
    for c in range(3):
        f[c][:, :n1, :] = np.moveaxis(F[c], 2, 0)
    del F
    lsq_solver.linear_terms = shifted_linear_terms(a.mu)
    M, L = a.space
    S = lsq_solver.GalerkinLSQ(up, bd, M, L, beta, wb, th, wt, SCALE, log=print)
    S.build_preconditioner(merge_low=a.merge_low)
    x0 = None
    if a.x0:
        z = np.load(a.x0)
        x0 = S.from_fields([SpectralField(z[f"u1_{j}"], z[f"u2_{j}"], z[f"u3_{j}"], z[f"p_{j}"], bd, SCALE) for j in range(m)])
    def monitor(it, x, rel):
        if it % 20 == 0:
            print(f"  it {it}: {np.max(rel):.3e} ({time.time() - t0:.0f} s)", flush=True)
    x, hist = S.solve_cg(f, x0=x0, maxiter=a.maxiter, rtol=a.rtol, monitor=monitor)
    arrays = {}
    fields = []
    for j in range(m):
        u1, u2, u3, p = S.to_field_arrays(x, j)
        fields.append(SpectralField(u1, u2, u3, p, bd, SCALE))
        for name, arr in (("u1", u1), ("u2", u2), ("u3", u3), ("p", p)):
            arrays[f"{name}_{j}"] = arr
    np.savez(f"{a.out}/fields-mu{a.mu:.5f}-{M}x{L}.npz", **arrays)
    solve_s = time.time() - t0
    del S
    # evaluation
    n1, n2, N1 = a.eval_grid
    beta, wb = gauss_beta([(0.0, BETA_BALL, n1), (BETA_BALL, np.pi / 2, n2)])
    _, _, th, wt = exact_rule(4, N1)
    W = SCALE * np.outer(wb, wt)
    Fin = bm.rhs("odd", Nodes(x=beta.x[:n1]), th)
    Fq = [np.zeros((m, len(beta), len(th))) for _ in range(3)]
    for k in range(3):
        Fq[k][:, :n1, :] = np.moveaxis(Fin[k], 2, 0)
    del Fin
    op = ops.LinearizedOperator(up, bd, M, L, beta, th)
    E = [np.empty_like(Fq[k]) for k in range(3)]
    V = [np.empty_like(Fq[k]) for k in range(3)]
    for j, phi in enumerate(fields):
        e = op.apply(phi)
        v = op.identity(phi)
        for k in range(3):
            E[k][j] = e[k] + a.mu * v[k] + Fq[k][j]
            V[k][j] = v[k]
    gram = lambda A, B: sum(np.einsum("aik,bik->ab", A[k] * W, B[k], optimize=True) for k in range(3))
    Gq = gram(Fq, Fq); Ge = gram(E, E); Lam_code = gram(Fq, V); Gv = gram(V, V)
    es = EnergySpace(bd, M, L, beta, wb, th, wt, a.c, SCALE, log=print)
    xphi = es.from_fields(fields)
    ax = es.apply(xphi)
    Ggr = sum(np.einsum("aik,bik->ab", ax[o] * es.W, ax[o], optimize=True) for o in range(9))
    Gm = sum(np.einsum("aik,bik->ab", ax[o] * es.W, ax[o], optimize=True) for o in range(9, 12)) / a.c
    del ax
    c = a.c
    D = np.diag(lam ** -0.5)
    Hp = D @ (QUAD * (Ggr + c * Gm)) @ D
    Lam = -D @ (QUAD * Lam_code) @ D
    Hr_l2 = D @ (QUAD * Ge) @ D / c
    HF_l2 = D @ (QUAD * Gq) @ D / c
    half_l2 = sqrtm_psd(HF_l2)
    delta_crude = math.sqrt(max(lmax(half_l2 @ Hr_l2 @ half_l2), 0.0))
    tG_crude = 1 + math.sqrt(max(lmax(half_l2 @ Hp @ half_l2), 0.0))
    sign, logdet = np.linalg.slogdet(np.eye(m) + Lam)
    rel = (np.sqrt(np.diag(Ge)) / np.sqrt(np.diag(Gq))).tolist()
    res = {"mu": a.mu, "space": [M, L], "iterations": len(hist), "solve_seconds": round(solve_s),
           "delta_crude": delta_crude, "tG_crude": tG_crude, "det_sign": int(sign),
           "log_abs_det": float(logdet), "max_rel_residual": max(rel),
           "norm_Phi_sq": lmax(Hp), "norm_l_sq_l2": lmax(HF_l2),
           "eig_1_plus_Lambda": sorted([complex(z) for z in np.linalg.eigvals(np.eye(m) + Lam)], key=abs)[:4].__repr__(),
           "Gv_L2_norms": np.sqrt(np.diag(QUAD*Gv)).tolist()}
    print(json.dumps(res, indent=1))
    Path(f"{a.out}/explore-mu{a.mu:.5f}-{M}x{L}.json").write_text(json.dumps(res, indent=1))
    np.savez(f"{a.out}/grams-mu{a.mu:.5f}-{M}x{L}.npz", Gq=Gq, Ge=Ge, Lam_code=Lam_code, Ggr=Ggr, Gm=Gm, lam=lam, Gv=Gv)

if __name__ == "__main__":
    main()
