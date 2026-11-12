#!/usr/bin/env python3
"""Validation of the spectral solver for the linearized self-similar operator.

Stages (each writes <out>/<stage>.json):
  profile          stationary residual eps_U by the uniform and quarter exact rules
  eigen            eigenpair residual ||E_v|| / ||v|| by the quarter rule and by Gauss-Legendre
  published-even   residuals, Gram quantities and norms of the 19 published even fields
  published-odd    the same for the 24 published odd fields (source constraint terms)
  solve-even       least-squares solves L_Ubar phi = -Q psi_j, even sector (batch k of n)
  solve-odd        the same on the odd sector at mu = 0
  evaluate-even    residuals of saved solves (--x0, comma-separated npz files)
  evaluate-odd     the same on the odd sector
  diagnose-even    for saved solves: residuals on refined Gauss grids, residual energy by
                   radius, the stored Q near the origin, the distance to the published fields
                   and, with --check-blocks, the preconditioner blocks against the normal matrix
  diagnose-odd     the same on the odd sector, without the comparison with published fields
  report           collect the stage results into a Markdown table
All inputs are the source repository's data files at commit 615ee6f3; every file a stage reads
is compared with its sha256 in source-data.json.
"""

import argparse
import hashlib
import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import mpmath  # noqa: E402
import numpy as np  # noqa: E402

from ball_modes import BallModes  # noqa: E402
from lsq_solver import GalerkinLSQ  # noqa: E402
from operators import LinearizedOperator, identity_terms, stationary_residual, \
    Evaluator  # noqa: E402
from quadrature import exact_rule, gauss_beta, quarter_rule, weighted_inner, weighted_sq, \
    weighted_sq_dd  # noqa: E402
from spectral_basis import Nodes, SpectralField, load_field  # noqa: E402

SOURCE = json.loads((Path(__file__).resolve().parent / "source-data.json").read_text())
SHA256 = SOURCE["source_sha256"]
MAIN_INPUTS = ("UP.mat", "up_eig.mat", "eig.mat", "bessel_zeros.mat", "approx_Q.mat")
PHI_FILES = {"even": [f"phi_even/UP_phi_{j}.mat" for j in range(19)],
             "odd": [f"phi_odd/up_phi_{j}.mat" for j in range(24)]}
SCALE = 22.0
BETA_BALL = float(np.arctan(32.0 / 22.0))
EUCLID = float(np.sqrt(4 * np.pi) * SCALE)   # Euclidean L2(R^3) norm / code-convention norm


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def load_profile(a):
    """The stationary candidate: the source's UP.mat unless --profile names another file in the
    same layout (boundary set 2, scale 22)."""
    return load_field(a.profile or f"{a.data}/UP.mat", 2)


def inputs(a):
    out = check_inputs(a.data)
    if a.profile:
        out["profile"] = {"file": Path(a.profile).name, "sha256": sha(a.profile)}
    return out


def check_inputs(data, names=MAIN_INPUTS):
    """sha256 of the named files of the data directory, each compared with its pinned digest."""
    out = {}
    for name in names:
        h = sha(f"{data}/{name}")
        if h != SHA256[name]:
            raise ValueError(f"{name} is not the pinned source file")
        out[name] = h
    return out


def dd_value(x):
    with mpmath.workdps(40):
        return mpmath.mpf(float(x.hi)) + mpmath.mpf(float(x.lo))


def stage_profile(a):
    up = load_profile(a)
    res = {"inputs": inputs(a)}
    for N0, N1 in ((606, 612), (640, 640)):
        t = time.time()
        b, wb, th, wt = exact_rule(N0, N1, dd=True)
        q = dd_value(weighted_sq_dd(stationary_residual(up, b, th, dd=True), wb, wt))
        with mpmath.workdps(40):
            code = mpmath.sqrt(SCALE * q)
        res[f"dd_{N0 + 1}x{N1 + 1}"] = {"eps_U_code": mpmath.nstr(code, 25),
                                         "eps_U_euclidean": mpmath.nstr(code * EUCLID, 20),
                                         "seconds": round(time.time() - t, 1)}
        b, wb, th, wt = exact_rule(N0, N1)
        q64 = weighted_sq(stationary_residual(up, b, th), wb, wt)
        res[f"binary64_{N0 + 1}x{N1 + 1}"] = {"eps_U_code": float(np.sqrt(SCALE * q64))}
    _, _, thd, wtd = exact_rule(4, 612, dd=True)
    for P in a.quarter:
        t = time.time()
        b, wb = quarter_rule(P, dd=True)
        q = dd_value(weighted_sq_dd(stationary_residual(up, b, thd, dd=True), wb, wtd))
        with mpmath.workdps(40):
            res[f"quarter_dd_{P}x613"] = {"eps_U_code": mpmath.nstr(mpmath.sqrt(SCALE * q), 25),
                                          "seconds": round(time.time() - t, 1)}
    res["notebook_interval"] = [6.40737e-7, 6.40861e-7]
    return res


def stage_eigen(a):
    """On the odd sector the first angular column uses the radial family cos((2n-1) beta)
    while the others use sin(2n beta), so the squared residual mixes both beta-parities and the
    uniform rule on [0, pi/2] is not exact; Gauss-Legendre in beta converges instead."""
    up = load_profile(a)
    v = load_field(f"{a.data}/up_eig.mat", 1)
    lam = v.multiplier
    res = {"inputs": inputs(a), "lambda": lam}
    for N0, N1 in ((606, 612), (640, 640)):
        t = time.time()
        b, wb, th, wt = exact_rule(N0, N1, dd=True)
        op = LinearizedOperator(up, 1, v.M, v.L, b, th, dd=True)
        lfs = op.apply(v)
        Iv = op.identity(v)
        err = [lfs[c] - Iv[c] * lam for c in range(3)]
        e2 = dd_value(weighted_sq_dd(err, wb, wt))
        n2 = dd_value(weighted_sq_dd(Iv, wb, wt))
        with mpmath.workdps(40):
            res[f"uniform_dd_{N0 + 1}x{N1 + 1}"] = {
                "relative_residual": mpmath.nstr(mpmath.sqrt(e2 / n2), 20),
                "norm_v_code": mpmath.nstr(mpmath.sqrt(SCALE * n2), 20),
                "seconds": round(time.time() - t, 1)}
    _, _, thd, wtd = exact_rule(4, 612, dd=True)
    for P in a.quarter:
        t = time.time()
        b, wb = quarter_rule(P, dd=True)
        op = LinearizedOperator(up, 1, v.M, v.L, b, thd, dd=True)
        lfs = op.apply(v)
        Iv = op.identity(v)
        err = [lfs[c] - Iv[c] * lam for c in range(3)]
        e2 = dd_value(weighted_sq_dd(err, wb, wtd))
        n2 = dd_value(weighted_sq_dd(Iv, wb, wtd))
        with mpmath.workdps(40):
            res[f"quarter_dd_{P}x613"] = {
                "relative_residual": mpmath.nstr(mpmath.sqrt(e2 / n2), 20),
                "norm_v_code": mpmath.nstr(mpmath.sqrt(SCALE * n2), 20),
                "seconds": round(time.time() - t, 1)}
    for n in (1300, 1700):
        _, _, th, wt = exact_rule(4, 612)
        b, wb = gauss_beta([(0.0, np.pi / 2, n)])
        op = LinearizedOperator(up, 1, v.M, v.L, b, th)
        lfs = op.apply(v)
        Iv = op.identity(v)
        err = [lfs[c] - Iv[c] * lam for c in range(3)]
        e2 = weighted_sq(err, wb, wt)
        n2 = weighted_sq(Iv, wb, wt)
        res[f"gauss_{n}"] = {"relative_residual": float(np.sqrt(e2 / n2)),
                             "norm_v_code": float(np.sqrt(SCALE * n2))}
    res["notebook_interval"] = [1.65374e-5, 1.86929e-5]
    return res


def grids(n1, n2, N1):
    _, _, th, wt = exact_rule(4, N1)
    b1, w1 = gauss_beta([(0.0, BETA_BALL, n1)])
    b2, w2 = gauss_beta([(BETA_BALL, np.pi / 2, n2)])
    return b1, w1, b2, w2, th, wt


def residual_grams(up, fields, group, bm, n1, n2, N1, constraint=None, indices=None):
    """Residual Gram GR and right-hand-side Gram GQ (code convention) of fields solving
    lfs(phi_j) = -Q psi_j; constraint = (lambda_bar, v) adds the source's odd-sector terms
    -lambda_bar I(phi_j) - mu_j I(v)."""
    bdry = fields[0].bdry_index
    b1, w1, b2, w2, th, wt = grids(n1, n2, N1)
    idx = list(range(len(fields))) if indices is None else list(indices)
    F = [f[:, :, idx] for f in bm.rhs(group, b1, th)]
    lam = bm.eigval[group][idx]
    m = len(fields)
    GQ = SCALE * sum(np.einsum("i,j,ijm,ijn->mn", w1, wt, f, f) for f in F) / np.outer(lam, lam)
    errs = []
    for b, w, inner in ((b1, w1, True), (b2, w2, False)):
        op = LinearizedOperator(up, bdry, fields[0].M, fields[0].L, b, th)
        Iv = op.identity(constraint[1]) if constraint else None
        part = []
        for j, phi in enumerate(fields):
            e = op.apply(phi)
            if constraint:
                Ip = op.identity(phi)
                e = [e[c] - Ip[c] * constraint[0] - Iv[c] * phi.multiplier for c in range(3)]
            if inner:
                e = [e[c] + F[c][:, :, j] for c in range(3)]
            part.append(e)
        errs.append((part, w))
    GR = np.zeros((m, m))
    for i in range(m):
        for j in range(i, m):
            GR[i, j] = GR[j, i] = SCALE * sum(weighted_inner(p[i], p[j], w, wt) for p, w in errs)
    rhs_norm = np.sqrt(np.diag(GQ)) * lam
    return GR, GQ, rhs_norm


def field_norms(fields, N0=700, N1=400):
    b, wb, th, wt = exact_rule(N0, N1)
    ev = Evaluator(fields[0].bdry_index, fields[0].M, fields[0].L, b, th)
    return np.array([SCALE * weighted_sq(ev.evaluate_all(f, identity_terms()).values(), wb, wt)
                     for f in fields])


def summarize(GR, GQ, rhs_norm, norms_sq):
    res_norm = np.sqrt(np.diag(GR))
    return {"sqrt_GQ_GR": float(np.sqrt(max(np.sum(GQ * GR), 0.0))),
            "frobenius_GQ": float(np.linalg.norm(GQ)),
            "sqrt_sum_phi_sq": float(np.sqrt(np.sum(norms_sq))),
            "residual_norms_code": res_norm.tolist(),
            "relative_residuals": (res_norm / rhs_norm).tolist(),
            "max_relative_residual": float(np.max(res_norm / rhs_norm)),
            "rhs_norms_code": rhs_norm.tolist()}


def stage_published(a, group):
    up = load_profile(a)
    bm = BallModes(a.data)
    names = PHI_FILES[group]
    digests = check_inputs(a.data, names)
    fields = [load_field(f"{a.data}/{name}", 3 if group == "even" else 1) for name in names]
    constraint = None
    if group == "odd":
        v = load_field(f"{a.data}/up_eig.mat", 1)
        constraint = (v.multiplier, v)
    res = {"inputs": inputs(a), "fields": digests,
           "stored_vs_overwritten_polar": float(max(np.max(np.abs(f.u2 - f.stored_u2))
                                                    for f in fields))}
    norms_sq = field_norms(fields)
    for n1, n2 in ((700, 500), (1000, 700)):
        GR, GQ, rn = residual_grams(up, fields, group, bm, n1, n2, 612, constraint)
        res[f"gauss_{n1}+{n2}"] = summarize(GR, GQ, rn, norms_sq)
    res["notebook"] = ({"sqrt_GQ_GR": [0.0, 0.00118812], "sqrt_GQ_GQ": [0.0241888, 0.0243409],
                        "sqrt_sum_phi_sq": [0.359116, 0.359171]} if group == "even" else
                       {"sqrt_GQ_GR": [0.0, 0.0039055], "sqrt_GQ_GQ": [0.0259178, 0.0281468],
                        "sqrt_sum_phi_sq": [1.01343, 1.01343]})
    return res


def evaluate_fields(up, fields, group, bm, sel):
    full = {}
    norms_sq = field_norms(fields)
    for n1, n2 in ((700, 500), (1000, 700)):
        GR, GQ, rn = residual_grams(up, fields, group, bm, n1, n2, 612, indices=sel)
        full[f"gauss_{n1}+{n2}"] = summarize(GR, GQ, rn, norms_sq)
    return full


def stage_evaluate(a, group):
    """Re-evaluate a saved solve (--x0) for the batch's indices."""
    up = load_profile(a)
    bm = BallModes(a.data)
    bdry = 3 if group == "even" else a.odd_set
    m = len(bm.eigval[group])
    k, n = a.batch
    sel = [j for j in range(m) if j % n == k]
    z = load_solutions(a.x0)
    fields = [SpectralField(z[f"u1_{j}"], z[f"u2_{j}"], z[f"u3_{j}"], z[f"p_{j}"], bdry, SCALE)
              for j in sel]
    files = a.x0.split(",")
    return {"inputs": inputs(a), "indices": sel,
            "solutions": {Path(f).name: sha(f) for f in files},
            "evaluation": evaluate_fields(up, fields, group, bm, sel)}


RADII = (0.5, 16.0, 32.0)


def refined_residuals(up, fields, group, bm, sel, n2=500):
    """Relative residuals on Gauss grids with 700, 1400 and 2800 nodes inside the ball; they
    agree when the residual is square integrable and grow when it is not."""
    out = {}
    for n1 in (700, 1400, 2800):
        GR, _, rn = residual_grams(up, fields, group, bm, n1, n2, 612, indices=sel)
        out[f"gauss_{n1}+{n2}"] = (np.sqrt(np.diag(GR)) / rn).tolist()
    return out


def energy_by_radius(up, fields, group, bm, sel, nodes=400):
    """Fraction of the residual energy of each field in r < 0.5, 0.5 <= r < 16, 16 <= r < 32
    and r >= 32 (Gauss nodes on each band)."""
    _, _, th, wt = exact_rule(4, 612)
    edges = [0.0] + [float(np.arctan(r / SCALE)) for r in RADII] + [np.pi / 2]
    b, wb = gauss_beta([(lo, hi, nodes) for lo, hi in zip(edges[:-1], edges[1:])])
    inside = b.x <= BETA_BALL
    F = bm.rhs(group, Nodes(x=b.x[inside]), th)
    op = LinearizedOperator(up, fields[0].bdry_index, fields[0].M, fields[0].L, b, th)
    out = []
    for j, phi in zip(sel, fields):
        e = op.apply(phi)
        for c in range(3):
            e[c][inside] += F[c][:, :, j]
        dens = wb * sum((e[c] * e[c]) @ wt for c in range(3))
        out.append([float(dens[(b.x >= lo) & (b.x < hi)].sum() / dens.sum())
                    for lo, hi in zip(edges[:-1], edges[1:])])
    return {"radii": list(RADII), "fractions": out}


def q_near_origin(bm, rhos=(1e-3, 1e-6)):
    """Ranges over the polar angle of the Cartesian components of the stored Q at small rho in
    the meridional plane, and the spread of Q_xz relative to Q_zz (the jump of Q e_z)."""
    theta = Nodes(x=np.linspace(0.0, np.pi / 2, 91))
    s, c = np.sin(theta.x), np.cos(theta.x)
    out = {}
    for rho in rhos:
        Q = {k: v[0] for k, v in bm.q_values(np.array([rho]), theta).items()}
        rr, rt, tt = Q["A11"], Q["A12"], Q["A22"]
        comps = {"zz": rr * c * c - 2 * rt * s * c + tt * s * s,
                 "xx": rr * s * s + 2 * rt * s * c + tt * c * c,
                 "xz": (rr - tt) * s * c + rt * (c * c - s * s),
                 "yz": Q["A13"] * c - Q["A23"] * s,
                 "phiphi": Q["A33"]}
        row = {k: [float(v.min()), float(v.max())] for k, v in comps.items()}
        row["xz_spread_over_zz"] = float(np.ptp(comps["xz"]) / np.mean(comps["zz"]))
        out[f"rho={rho:g}"] = row
    return out


def block_check(up, bdry, a, columns=3, seed=5):
    """Columns of the preconditioner blocks against the same columns of the normal matrix,
    restricted to the block's unknowns, on the solve grid."""
    _, _, th, wt = exact_rule(4, a.N1)
    beta, wb = gauss_beta([(0.0, BETA_BALL, a.n1), (BETA_BALL, np.pi / 2, a.n2)])
    S = GalerkinLSQ(up, bdry, 300, 150, beta, wb, th, wt, SCALE, log=lambda msg: None)
    S.build_preconditioner(merge_low=a.merge_low, keep_blocks=True)
    rng = np.random.default_rng(seed)
    out = {}
    for gi in sorted({0, 1, 5, len(S.offs) - 1}):
        items = sorted(S.offs[gi].items(), key=lambda kv: kv[1][0])
        worst = 0.0
        for _ in range(columns):
            (_, fam), (start, j) = items[rng.integers(len(items))]
            row = int(rng.integers(S.M))
            x = S.zeros(1)
            x[fam][row, j, 0] = 1.0
            Nx = S.normal(x)
            col = np.concatenate([Nx[f][:, jj, 0] for (_, f), (_, jj) in items])
            err = np.max(np.abs(col - S.blocks[gi][:, start + row])) / np.max(np.abs(col))
            worst = max(worst, float(err))
        out[f"block_{gi}"] = {"degrees": sorted({d for (d, _) in S.offs[gi]}),
                              "max_relative_column_mismatch": worst}
    return out


def stage_diagnose(a, group):
    up = load_profile(a)
    bm = BallModes(a.data)
    bdry = 3 if group == "even" else a.odd_set
    m = len(bm.eigval[group])
    k, n = a.batch
    sel = [j for j in range(m) if j % n == k]
    z = load_solutions(a.x0)
    fields = [SpectralField(z[f"u1_{j}"], z[f"u2_{j}"], z[f"u3_{j}"], z[f"p_{j}"], bdry, SCALE)
              for j in sel]
    res = {"inputs": inputs(a), "indices": sel, "boundary_set": bdry,
           "solutions": {Path(f).name: sha(f) for f in a.x0.split(",")},
           "relative_residuals_refined": refined_residuals(up, fields, group, bm, sel),
           "residual_energy_by_radius": energy_by_radius(up, fields, group, bm, sel),
           "q_near_origin": q_near_origin(bm)}
    if group == "even":
        names = [PHI_FILES["even"][j] for j in sel]
        res["published"] = check_inputs(a.data, names)
        pub = [load_field(f"{a.data}/{name}", 3) for name in names]
        diff = [SpectralField(f.u1 - g.u1, f.u2 - g.u2, f.u3 - g.u3, f.p - g.p, 3, SCALE)
                for f, g in zip(fields, pub)]
        res["relative_distance_to_published"] = np.sqrt(field_norms(diff)
                                                        / field_norms(pub)).tolist()
    if a.check_blocks:
        res["blocks"] = block_check(up, bdry, a)
    return res


def load_solutions(spec):
    """Merge the arrays of one or more solve results (comma-separated npz files)."""
    out = {}
    for f in spec.split(","):
        with np.load(f) as z:
            out.update({k: z[k] for k in z.files})
    return out


def resized(field, M, L):
    """The field with M radial and L angular coefficients (truncated or padded with zeros)."""
    def fit(A):
        out = np.zeros((M, L))
        m, l = min(M, A.shape[0]), min(L, A.shape[1])
        out[:m, :l] = A[:m, :l]
        return out
    u1 = fit(field.u1)
    return SpectralField(u1, np.zeros((M + 1, L)), fit(field.u3), fit(field.p),
                         field.bdry_index, field.scale)


def stage_solve(a, group):
    up = load_profile(a)
    bm = BallModes(a.data)
    bdry = 3 if group == "even" else a.odd_set
    m = len(bm.eigval[group])
    k, n = a.batch
    sel = a.indices if a.indices else [j for j in range(m) if j % n == k]
    b1, w1, b2, w2, th, wt = grids(a.n1, a.n2, a.N1)
    beta, wb = gauss_beta([(0.0, BETA_BALL, a.n1), (BETA_BALL, np.pi / 2, a.n2)])
    F = bm.rhs(group, b1, th)
    f = [np.zeros((len(sel), len(beta), len(th))) for _ in range(3)]
    for c in range(3):
        for i, j in enumerate(sel):
            f[c][i, :a.n1, :] = F[c][:, :, j]
    log = []

    def say(msg):
        print(msg, flush=True)
        log.append(msg)

    M, L = a.space
    S = GalerkinLSQ(up, bdry, M, L, beta, wb, th, wt, SCALE, log=say)
    S.build_preconditioner(merge_low=a.merge_low)
    t0 = time.time()

    def monitor(it, x, rel):
        if it % 10 == 0:
            say(f"  it {it}: max relative preconditioned residual {np.max(rel):.3e} "
                f"({time.time() - t0:.0f} s)")

    x0 = None
    if a.x0:
        z = load_solutions(a.x0)
        x0 = S.from_fields([resized(SpectralField(z[f"u1_{j}"], z[f"u2_{j}"], z[f"u3_{j}"],
                                                  z[f"p_{j}"], bdry, SCALE), M, L) for j in sel])
        say(f"  start from {a.x0}: residual norms {np.sqrt(S.residual_sq(x0, f))}")
    if a.method == "cg":
        deflation = None
        if a.deflate and group == "odd" and bdry == 1:
            v = load_field(f"{a.data}/up_eig.mat", 1)
            deflation = [S.from_fields([v])]
            say("  deflation by the stored eigenfunction")
        x, hist = S.solve_cg(f, x0=x0, maxiter=a.maxiter, rtol=a.rtol, monitor=monitor,
                             deflation=deflation)
    else:
        x, hist = S.solve_gmres(f, x0=x0, maxiter=a.maxiter, rtol=a.rtol, monitor=monitor)
    seconds = time.time() - t0
    fields = []
    arrays = {}
    for i, j in enumerate(sel):
        u1, u2, u3, p = S.to_field_arrays(x, i)
        fields.append(SpectralField(u1, u2, u3, p, bdry, SCALE))
        for name, arr in (("u1", u1), ("u2", u2), ("u3", u3), ("p", p)):
            arrays[f"{name}_{j}"] = arr
    tag = f"solve-{group}-{k}of{n}{a.tag}"
    np.savez(f"{a.out}/{tag}.npz", **arrays)
    full = evaluate_fields(up, fields, group, bm, sel)
    return {"inputs": inputs(a), "indices": sel, "method": a.method,
            "merge_low": a.merge_low, "deflate": a.deflate, "boundary_set": bdry,
            "solve_grid": [a.n1, a.n2, a.N1 + 1], "space": [M, L], "iterations": int(len(hist)),
            "seconds": round(seconds, 1), "history_max": [float(np.max(h)) for h in hist],
            "evaluation": full, "log": log,
            "solution_sha256": sha(f"{a.out}/{tag}.npz")}


def stage_report(a):
    """Markdown summary of the stage results found in the output directory."""
    out = Path(a.out)
    lines = []
    def load(name):
        f = out / f"{name}.json"
        return json.loads(f.read_text()) if f.exists() else None
    pr = load("profile")
    if pr:
        lines.append("| eps_U (source units) | exact rule | value |")
        lines.append("|---|---|---|")
        for k, v in pr.items():
            if isinstance(v, dict) and "eps_U_code" in v:
                kind, grid = k.rsplit("_", 1)
                lines.append(f"| {kind} | {grid} | {v['eps_U_code']} |")
    ei = load("eigen")
    if ei:
        lines.append("")
        lines.append("| eigenpair residual | rule | relative residual |")
        lines.append("|---|---|---|")
        for k, v in ei.items():
            if isinstance(v, dict) and "relative_residual" in v:
                lines.append(f"| E_v | {k} | {v['relative_residual']} |")
    for g in ("even", "odd"):
        pu = load(f"published-{g}")
        rows = [("published", pu)] if pu else []
        for f in sorted(out.glob(f"solve-{g}-*.json")) + sorted(out.glob(f"evaluate-{g}-*.json")):
            rows.append((f.stem, json.loads(f.read_text())))
        if not rows:
            continue
        lines.append("")
        lines.append(f"| {g} fields | grid | sqrt<GQ,GR> | max relative residual |")
        lines.append("|---|---|---|---|")
        for name, d in rows:
            src = d if name == "published" else d["evaluation"]
            for k, v in src.items():
                if k.startswith("gauss"):
                    lines.append(f"| {name} | {k} | {v['sqrt_GQ_GR']:.6e} | "
                                 f"{v['max_relative_residual']:.3e} |")
    return {"markdown": "\n".join(lines)}


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--data", required=True, help="source repository data directory")
    ap.add_argument("--out", required=True, help="directory for stage results")
    ap.add_argument("--profile", help="stationary candidate file (default: DATA/UP.mat)")
    ap.add_argument("--stage", required=True,
                    choices=["profile", "eigen", "published-even", "published-odd",
                             "solve-even", "solve-odd", "evaluate-even", "evaluate-odd",
                             "diagnose-even", "diagnose-odd", "report"])
    ap.add_argument("--batch", type=int, nargs=2, default=(0, 1), metavar=("K", "N"))
    ap.add_argument("--method", choices=["cg", "gmres"], default="cg")
    ap.add_argument("--maxiter", type=int, default=160)
    ap.add_argument("--rtol", type=float, default=1e-8)
    ap.add_argument("--n1", type=int, default=500, help="Gauss nodes in beta inside the ball")
    ap.add_argument("--n2", type=int, default=350, help="Gauss nodes in beta outside the ball")
    ap.add_argument("--N1", type=int, default=450, help="intervals of the theta rule")
    ap.add_argument("--x0", help="npz of a previous solve to start from")
    ap.add_argument("--indices", type=int, nargs="*",
                    help="solve: field indices (instead of the batch K of N)")
    ap.add_argument("--space", type=int, nargs=2, default=[300, 150], metavar=("M", "L"),
                    help="solve: Galerkin space of M radial and L angular modes")
    ap.add_argument("--quarter", type=int, nargs="*", default=[4848, 5200],
                    help="node counts of the full-period quarter rule")
    ap.add_argument("--odd-set", type=int, choices=[1, 4], default=1,
                    help="odd-sector boundary set: 1 (source layout) or 4 (smooth at the origin)")
    ap.add_argument("--deflate", action="store_true",
                    help="odd sector: deflate the stored eigenfunction in the conjugate gradients")
    ap.add_argument("--merge-low", type=int, default=1,
                    help="number of lowest angular degrees merged into one preconditioner block")
    ap.add_argument("--check-blocks", action="store_true",
                    help="diagnose: compare the preconditioner blocks with the normal matrix")
    ap.add_argument("--tag", default="", help="suffix of the result name")
    a = ap.parse_args()
    Path(a.out).mkdir(parents=True, exist_ok=True)
    t = time.time()
    if a.stage == "profile":
        res = stage_profile(a)
    elif a.stage == "eigen":
        res = stage_eigen(a)
    elif a.stage == "report":
        res = stage_report(a)
        print(res["markdown"])
        return
    elif a.stage.startswith("evaluate"):
        res = stage_evaluate(a, a.stage.split("-")[1])
    elif a.stage.startswith("diagnose"):
        res = stage_diagnose(a, a.stage.split("-")[1])
    elif a.stage.startswith("published"):
        res = stage_published(a, a.stage.split("-")[1])
    else:
        res = stage_solve(a, a.stage.split("-")[1])
    res["stage_seconds"] = round(time.time() - t, 1)
    name = a.stage if not a.stage.startswith(("solve", "evaluate", "diagnose")) else \
        f"{a.stage}-{a.batch[0]}of{a.batch[1]}{a.tag}"
    Path(f"{a.out}/{name}.json").write_text(json.dumps(res, indent=1))
    print(json.dumps({k: v for k, v in res.items() if k not in ("log", "history_max")},
                     indent=1)[:4000])


if __name__ == "__main__":
    main()
