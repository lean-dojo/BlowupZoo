#!/usr/bin/env python3
"""Refinement of the Hou-Wang-Yang stationary candidate by Gauss-Newton least squares.

The stationary residual of a candidate Ubar (boundary set 2, scale 22) is
E(Ubar) = Ubar.grad Ubar - lin(Ubar, Pbar) in the code-weighted form of the Spectral folder, and
E(Ubar + d) = E(Ubar) + L_Ubar d + d.grad d with the linearized operator L_Ubar of the solver.
One Newton step minimises ||E(Ubar) + L_Ubar d||_code over the exactly divergence-free
coefficient space of set 2 with M radial and L angular modes (u1, u3 and the pressure p free,
u2 the polar overwrite of u1), with the residual integrated by the uniform exact rule. Because
the squared residual of a set-2 candidate is a cosine series in 2 beta and 2 theta of degrees at
most 2 (4M + 10) and 2 (4L + 10), the rule with N0 = 2M + 6 intervals in beta and
N1 = max(4L + 12, 612) intervals in theta integrates it exactly, so the discrete objective is
the continuous code norm. The new candidate is Ubar + d, recomputed with the polar overwrite;
its residual is evaluated in full (including the quadratic term).

Stages (each writes OUT/<stage><tag>.json; long stages checkpoint and resume):
  newton        one Newton step from --base (UP.mat or an npz candidate) at --M x --L; the
                conjugate-gradient iterate is saved every --checkpoint-every iterations to
                OUT/newton<tag>-checkpoint.npz and --resume continues from it
  evaluate      eps_U of --candidate in binary64 on two exact rules, with --dd also in
                double-double, with --quarter P also by the double-double quarter rule; residual
                energy by radius and by beta frequency, the change of the far-field values,
                coefficient tails, distance to the published candidate
  compensation  lambda_min of Q + sym grad Ubar on the replica meshes inside and outside
                r = 32 (the published compensation Q of approx_Q.mat)
  eigen         residual of the published eigenpair (up_eig.mat, lambda_bar) around --candidate
  even-check    least-squares solves of two even finite-rank fields around --candidate with the
                solver of the Spectral folder (300 x 150, set 3)
  moments       coefficient moments sum |c_ml| (2m+1)^a (2l+2)^b, a + b <= 3, of --candidate and
                of UP.mat, which bound derivatives of the reconstructed fields
  pressure-fit  upper bounds for the Leray-projected residual of --candidate by an extra
                pressure in the radial family cos(2k beta)
  two-parity    joint least-squares floor of set 2 together with a layout of the other radial
                parity at beta = pi/2 (a diagnostic; that layout has no Lean counterpart)
  export        binary64 words of --candidate (hex) and provenance.json in --words-dir
A candidate is UP.mat, an npz file written by the newton stage, or a folder of exported words.
Everything is floating point and untrusted.
"""

import argparse
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import numpy as np  # noqa: E402

import candidate_io as cio  # noqa: E402
from lsq_solver import GalerkinLSQ  # noqa: E402
from operators import Evaluator, LinearizedOperator, Term, stationary_residual  # noqa: E402
from quadrature import exact_rule, gauss_beta, weighted_sq, weighted_sq_dd  # noqa: E402
from spectral_basis import Nodes, load_field  # noqa: E402

SOURCE = json.loads((cio.SPECTRAL / "source-data.json").read_text())
SHA256 = SOURCE["source_sha256"]
SCALE = 22.0
EUCLID = float(np.sqrt(4 * np.pi) * SCALE)       # Euclidean L2(R^3) norm / code norm
BETA_BALL = float(np.arctan(32.0 / SCALE))


def check(data, name):
    h = cio.sha256_file(f"{data}/{name}")
    if h != SHA256[name]:
        raise ValueError(f"{name} is not the pinned source file")
    return h


def describe(path, data):
    path = str(path)
    if Path(path).resolve() == Path(f"{data}/UP.mat").resolve():
        return {"file": "UP.mat", "sha256": check(data, "UP.mat")}
    if Path(path).is_dir():
        return {"folder": Path(path).resolve().name,
                "provenance_sha256": cio.sha256_file(Path(path) / "provenance.json")}
    return {"file": Path(path).name, "sha256": cio.sha256_file(path)}


def exact_grid(M, L):
    return 2 * M + 6, max(4 * L + 12, 612)


def eps_code(R, wb, wt):
    return float(np.sqrt(SCALE * weighted_sq(R, wb, wt)))


def write(out, name, rec):
    p = Path(out) / f"{name}.json"
    tmp = p.with_name(p.name + ".tmp")
    tmp.write_text(json.dumps(rec, indent=2) + "\n")
    tmp.replace(p)
    print(f"wrote {p}", flush=True)


# ----------------------------------------------------------------------------- newton

def stage_newton(a):
    t0 = time.time()
    base = cio.load_candidate(a.base)
    M, L = a.M, a.L
    up = cio.padded(base, M, L)
    N0, N1 = exact_grid(M, L)
    b, wb, th, wt = exact_rule(N0, N1)
    E = stationary_residual(up, b, th)
    e0 = eps_code(E, wb, wt)
    log = []

    def say(msg):
        print(msg, flush=True)
        log.append(msg)

    say(f"base {Path(a.base).name}: {base.M} x {base.L} padded to {M} x {L}; exact rule "
        f"{N0 + 1} x {N1 + 1}; eps_U code {e0:.10e}")
    S = GalerkinLSQ(up, 2, M, L, b, wb, th, wt, SCALE, log=say)
    S.build_preconditioner()
    f = [e[None] for e in E]
    ck = Path(a.out) / f"newton{a.tag}-checkpoint.npz"
    x0, done, hist0, obj = None, 0, [], []
    if a.resume and ck.exists():
        with np.load(ck) as z:
            x0 = {k: z[k] for k in ("u1", "u3", "p")}
            done = int(z["iterations"])
            hist0 = list(z["history"])
            obj = [tuple(r) for r in z["objective"]]
        say(f"resumed from {ck.name} after {done} iterations")
    remaining = max(a.maxiter - done, 0)
    state = {"it": done}

    def save(x, it, hist):
        cio.atomic_savez(ck, u1=x["u1"], u3=x["u3"], p=x["p"], iterations=np.array(it),
                         history=np.array(hist), objective=np.array(obj).reshape(-1, 2))

    hist_run = []

    def monitor(it, x, rel):
        k = done + it + 1
        state["it"] = k
        hist_run.append(float(np.max(rel)))
        if k % a.report_every == 0:
            val = float(np.sqrt(S.residual_sq(x, f))[0])
            obj.append((k, val))
            say(f"  it {k}: preconditioned normal residual {np.max(rel):.3e}, "
                f"objective eps_U code {val:.10e} ({time.time() - t0:.0f} s)")
        if k % a.checkpoint_every == 0:
            save(x, k, hist0 + hist_run)

    if remaining:
        x, _ = S.solve_cg(f, x0=x0, maxiter=remaining, rtol=a.rtol, monitor=monitor)
    else:
        x = x0 if x0 is not None else S.zeros(1)
    save(x, state["it"], hist0 + hist_run)
    d1, _, d3, dp = S.to_field_arrays(x, 0)
    new = cio.with_step(up, d1, d3, dp)
    cand = Path(a.out) / f"candidate{a.tag}.npz"
    cio.save_candidate(cand, new)
    E2 = stationary_residual(new, b, th)
    e1 = eps_code(E2, wb, wt)
    lin = float(np.sqrt(S.residual_sq(x, f))[0])
    say(f"new candidate {cand.name}: eps_U code {e1:.10e} (linearized objective {lin:.10e})")
    sgn = (-1.0) ** np.arange(M)
    rec = {"base": describe(a.base, a.data), "M": M, "L": L, "grid": [N0 + 1, N1 + 1],
           "iterations": state["it"], "rtol": a.rtol,
           "eps_U_code_base": e0, "eps_U_code_new": e1,
           "eps_U_euclidean_new": e1 * EUCLID, "linearized_objective": lin,
           "objective_history": [list(r) for r in obj],
           "step_max": {"u1": float(np.abs(d1).max()), "u3": float(np.abs(d3).max()),
                        "p": float(np.abs(dp).max())},
           "far_field_change_max": {"u1": float(np.abs(sgn @ d1).max()),
                                    "u3": float(np.abs(sgn @ d3).max())},
           "candidate": {"file": cand.name, "sha256": cio.sha256_file(cand)},
           "seconds": round(time.time() - t0, 1), "log": log}
    write(a.out, f"newton{a.tag}", rec)


# ----------------------------------------------------------------------------- evaluate

def dd_eps(field, N0, N1):
    import mpmath
    b, wb, th, wt = exact_rule(N0, N1, dd=True)
    q = weighted_sq_dd(stationary_residual(field, b, th, dd=True), wb, wt)
    with mpmath.workdps(40):
        v = mpmath.sqrt(SCALE * (mpmath.mpf(float(q.hi)) + mpmath.mpf(float(q.lo))))
        return mpmath.nstr(v, 20), mpmath.nstr(v * EUCLID, 16)


def tails(A, step):
    rows = np.abs(A).max(axis=1)
    cols = np.abs(A).max(axis=0)
    return {"max": float(np.abs(A).max()),
            "radial_row_max": {str(m): float(rows[m]) for m in range(0, len(rows), step)},
            "last_radial_row_max": float(rows[-1]),
            "last_angular_column_max": float(cols[-1])}


def value_and_gradient(field, beta, theta):
    from operators import gradient_terms, value_terms
    ev = Evaluator(2, field.M, field.L, beta, theta)
    return (ev.evaluate_all(field, value_terms()),
            ev.evaluate_all(field, gradient_terms(2, field.scale)))


def stage_evaluate(a):
    t0 = time.time()
    cand = cio.load_candidate(a.candidate)
    pub = load_field(f"{a.data}/UP.mat", 2)
    M, L = cand.M, cand.L
    N0, N1 = exact_grid(M, L)
    rec = {"candidate": describe(a.candidate, a.data), "M": M, "L": L,
           "published_sha256": check(a.data, "UP.mat")}
    b, wb, th, wt = exact_rule(N0, N1)
    R = stationary_residual(cand, b, th)
    e = eps_code(R, wb, wt)
    rec[f"binary64_{N0 + 1}x{N1 + 1}"] = {"eps_U_code": e, "eps_U_euclidean": e * EUCLID}
    b2, wb2, th2, wt2 = exact_rule(N0 + 40, N1 + 28)
    e2 = eps_code(stationary_residual(cand, b2, th2), wb2, wt2)
    rec[f"binary64_{N0 + 41}x{N1 + 29}"] = {"eps_U_code": e2, "eps_U_euclidean": e2 * EUCLID}
    if a.dd:
        for n0, n1 in ((N0, N1), (N0 + 40, N1 + 28)):
            t = time.time()
            c, eu = dd_eps(cand, n0, n1)
            rec[f"dd_{n0 + 1}x{n1 + 1}"] = {"eps_U_code": c, "eps_U_euclidean": eu,
                                             "seconds": round(time.time() - t, 1)}
    for P in a.quarter:
        # the quarter rule needs no parity assumption; exact for degrees below P / 2 in beta
        import mpmath
        from quadrature import quarter_rule
        t = time.time()
        bq, wbq = quarter_rule(P, dd=True)
        _, _, tq, wtq = exact_rule(4, N1, dd=True)
        q = weighted_sq_dd(stationary_residual(cand, bq, tq, dd=True), wbq, wtq)
        with mpmath.workdps(40):
            v = mpmath.sqrt(SCALE * (mpmath.mpf(float(q.hi)) + mpmath.mpf(float(q.lo))))
            rec[f"quarter_dd_{P}x{N1 + 1}"] = {"eps_U_code": mpmath.nstr(v, 20),
                                               "seconds": round(time.time() - t, 1)}
    # published value on its own exact rule, the ratio and the energy ratio
    pb, pwb, pth, pwt = exact_rule(606, 612)
    e_pub = eps_code(stationary_residual(pub, pb, pth), pwb, pwt)
    rec["published_eps_U_code_binary64"] = e_pub
    rec["norm_ratio_published_over_candidate"] = e_pub / e
    rec["energy_ratio_published_over_candidate"] = (e_pub / e) ** 2
    # compactified residual energy of the Lean definition: full sphere = 4 pi x quadrant, so
    # energy = (Euclidean norm)^2 / scale^3
    rec["compactified_residual_energy"] = (e * EUCLID) ** 2 / SCALE ** 3
    rec["published_compactified_residual_energy"] = (e_pub * EUCLID) ** 2 / SCALE ** 3
    # residual energy by radius
    r = SCALE * np.tan(b.x)
    dens = sum((Rc ** 2) @ wt for Rc in R) * wb
    edges = [0, 1, 4, 8, 16, 24, 32, 64, 200, 1000, 5000, np.inf]
    rec["residual_energy_fraction_by_radius"] = [
        {"r_range": [lo, hi if np.isfinite(hi) else "inf"],
         "fraction": float(dens[(r >= lo) & (r < hi)].sum() / dens.sum())}
        for lo, hi in zip(edges[:-1], edges[1:])]
    # beta-frequency content of the residual (full-period nodes, no aliasing)
    P = 4 * ((4 * M + 12) // 2 + 1)
    bf = Nodes(num=2 * np.arange(P), den=P)
    _, _, tq, wq = exact_rule(4, N1)
    Rf = stationary_residual(cand, bf, tq)
    pw = sum((np.abs(np.fft.rfft(Rc, axis=0) / P) ** 2) @ wq for Rc in Rf)
    bands = [0, 100, 200, 400, 600, 800, 1000, 1200, 1400, 1600, 2000, len(pw)]
    rec["residual_energy_fraction_by_beta_frequency"] = [
        {"band": [lo, hi], "fraction": float(pw[lo:hi].sum() / pw.sum())}
        for lo, hi in zip(bands[:-1], bands[1:]) if lo < len(pw)]
    # change against the published candidate
    padp = cio.padded(pub, M, L)
    sgn = (-1.0) ** np.arange(M)
    rec["coefficient_change_max"] = {k: float(np.abs(getattr(cand, k) - getattr(padp, k)).max())
                                     for k in ("u1", "u2", "u3", "p")}
    rec["far_field_value_change_max"] = {
        "u1": float(np.abs(sgn @ (cand.u1 - padp.u1)).max()),
        "u3": float(np.abs(sgn @ (cand.u3 - padp.u3)).max()),
        "u1_published_max": float(np.abs(sgn @ padp.u1).max())}
    bg = Nodes(x=np.linspace(0.0, np.pi / 2, 3001))
    tg = Nodes(x=np.linspace(0.0, np.pi / 2, 1501))
    Vc, Gc = value_and_gradient(cand, bg, tg)
    Vp, Gp = value_and_gradient(padp, bg, tg)
    # value_terms give the stored U / cos(beta), so the physical velocity is cos(beta) times
    # them; gradient_terms give the physical gradient times tan(beta)
    cb = np.cos(bg.x)[:, None]
    tw = np.tan(bg.x)[:, None]
    with np.errstate(divide="ignore", invalid="ignore"):
        dv = max(float(np.nanmax(np.abs((Vc[i] - Vp[i]) * cb))) for i in range(3))
        inner = bg.x > 1e-9
        dg = max(float(np.nanmax(np.abs((Gc[k] - Gp[k])[inner] / tw[inner]))) for k in Gc)
        gmax = max(float(np.nanmax(np.abs(Gp[k][inner] / tw[inner]))) for k in Gp)
    rec["physical_change_sup_mesh"] = {"velocity": dv, "gradient_entries": dg,
                                       "published_gradient_entries_sup": gmax,
                                       "mesh": [3001, 1501]}
    rec["tails"] = {k: tails(getattr(cand, k), max(M // 16, 1)) for k in ("u1", "u3", "p")}
    rec["seconds"] = round(time.time() - t0, 1)
    write(a.out, f"evaluate{a.tag}", rec)


# ----------------------------------------------------------------------------- compensation

STRAIN = {
    "A11": [("u1", "D11_r_sym", "I")],
    "A12": [("u1", "D12_r_sym", "D"), ("u2", "D12_θ_sym", "I")],
    "A13": [("u3", "D13_ϕ_sym", "I")],
    "A22": [("u1", "D22_r_sym", "I"), ("u2", "D22_θ_sym", "D")],
    "A23": [("u3", "D23_ϕ_sym", "D23_ϕ_θ_sym")],
    "A33": [("u1", "D33_r_sym", "I"), ("u2", "D33_θ_sym", "Cot")],
}


def strain(field, beta, theta):
    """Spherical components of sym grad U (physical), as in the source's get_sym_gradient."""
    ev = Evaluator(2, field.M, field.L, beta, theta)
    s = 1.0 / field.scale
    return {k: ev.evaluate(field, [Term(c, [(rk, s)], tk) for c, rk, tk in terms])
            for k, terms in STRAIN.items()}


def lambda_min_compensated(field, bm, lo, hi, nb, nt, with_q):
    beta = Nodes(x=lo + np.arange(nb + 1) * ((hi - lo) / nb))
    theta = Nodes(x=np.arange(nt + 1) * (np.pi / 2 / nt))
    S = strain(field, beta, theta)
    if with_q:
        Qv = bm.q_values(np.tan(beta.x) * field.scale / 32.0, theta)
        S = {k: S[k] + Qv[k] for k in S}
    Mx = np.stack([np.stack([S["A11"], S["A12"], S["A13"]], -1),
                   np.stack([S["A12"], S["A22"], S["A23"]], -1),
                   np.stack([S["A13"], S["A23"], S["A33"]], -1)], -2)
    w = np.linalg.eigvalsh(Mx)[..., 0]
    i = np.unravel_index(np.argmin(w), w.shape)
    eta = 0.199
    return {"lambda_min": float(w[i]), "beta": float(beta.x[i[0]]),
            "r": float(field.scale * np.tan(beta.x[i[0]])), "theta": float(theta.x[i[1]]),
            "margin_to_eta1": float(w[i] + eta),
            "fraction_margin_below_1e-3": float(np.mean(w + eta < 1e-3)),
            "fraction_margin_below_5e-3": float(np.mean(w + eta < 5e-3)),
            "mesh": [nb + 1, nt + 1]}, w


def stage_compensation(a):
    from ball_modes import BallModes
    t0 = time.time()
    check(a.data, "approx_Q.mat")
    check(a.data, "eig.mat")
    check(a.data, "bessel_zeros.mat")
    bm = BallModes(a.data)
    cand = cio.load_candidate(a.candidate)
    pub = load_field(f"{a.data}/UP.mat", 2)
    rec = {"candidate": describe(a.candidate, a.data), "eta1": 0.199,
           "meaning": ("lambda_min of Q + sym grad Ubar on the mesh inside r <= 32 and of sym grad "
                       "Ubar outside (Q vanishes there); the compensation inequality needs "
                       "lambda_min >= -eta1 with a mesh budget")}
    nb, nt = a.mesh
    for part, (lo, hi, wq) in (("inside", (0.0, BETA_BALL, True)),
                               ("outside", (BETA_BALL, np.pi / 2, False))):
        rc, wc = lambda_min_compensated(cand, bm, lo, hi, nb, nt, wq)
        rp, wp = lambda_min_compensated(pub, bm, lo, hi, nb, nt, wq)
        rec[part] = {"candidate": rc, "published": rp,
                     "max_pointwise_change": float(np.abs(wc - wp).max())}
    rec["seconds"] = round(time.time() - t0, 1)
    write(a.out, f"compensation{a.tag}", rec)


# ----------------------------------------------------------------------------- eigen

def stage_eigen(a):
    t0 = time.time()
    check(a.data, "up_eig.mat")
    cand = cio.load_candidate(a.candidate)
    pub = load_field(f"{a.data}/UP.mat", 2)
    v = load_field(f"{a.data}/up_eig.mat", 1)
    lam = v.multiplier
    _, _, th, wt = exact_rule(4, 612)
    rec = {"candidate": describe(a.candidate, a.data), "lambda_bar": lam}
    for n in a.gauss:
        b, wb = gauss_beta([(0.0, np.pi / 2, n)])
        for name, prof in (("candidate", cand), ("published", pub)):
            op = LinearizedOperator(prof, 1, v.M, v.L, b, th)
            lfs = op.apply(v)
            Iv = op.identity(v)
            err = [lfs[c] - Iv[c] * lam for c in range(3)]
            rec[f"gauss_{n}_{name}"] = float(np.sqrt(weighted_sq(err, wb, wt) /
                                                     weighted_sq(Iv, wb, wt)))
    rec["seconds"] = round(time.time() - t0, 1)
    write(a.out, f"eigen{a.tag}", rec)


# ----------------------------------------------------------------------------- even-check

def stage_even_check(a):
    from ball_modes import BallModes
    t0 = time.time()
    for name in ("eig.mat", "bessel_zeros.mat", "approx_Q.mat"):
        check(a.data, name)
    cand = cio.load_candidate(a.candidate)
    bm = BallModes(a.data)
    sel = list(a.fields)
    _, _, th, wt = exact_rule(4, 450)
    b1, w1 = gauss_beta([(0.0, BETA_BALL, 500)])
    beta, wb = gauss_beta([(0.0, BETA_BALL, 500), (BETA_BALL, np.pi / 2, 350)])
    F = bm.rhs("even", b1, th)
    f = [np.zeros((len(sel), len(beta), len(th))) for _ in range(3)]
    for c in range(3):
        for i, j in enumerate(sel):
            f[c][i, :500, :] = F[c][:, :, j]
    log = []

    def say(msg):
        print(msg, flush=True)
        log.append(msg)

    rec = {"candidate": describe(a.candidate, a.data), "fields": sel,
           "grid": {"beta_gauss": [500, 350], "theta_intervals": 450}, "solves": {}}
    profiles = [("candidate", cand)]
    if not a.skip_published:
        profiles.append(("published", load_field(f"{a.data}/UP.mat", 2)))
    for name, prof in profiles:
        S = GalerkinLSQ(prof, 3, 300, 150, beta, wb, th, wt, SCALE, log=say)
        S.build_preconditioner()
        x, hist = S.solve_cg(f, maxiter=a.maxiter, rtol=a.rtol)
        res = np.sqrt(S.residual_sq(x, f))
        rhs = np.sqrt([sum(np.sum(S.W * f[c][i] ** 2) for c in range(3))
                       for i in range(len(sel))])
        rec["solves"][name] = {"iterations": len(hist),
                               "relative_residuals": [float(v) for v in res / rhs]}
        say(f"{name}: relative residuals {rec['solves'][name]['relative_residuals']}")
    rec.update({"seconds": round(time.time() - t0, 1), "log": log})
    write(a.out, f"even-check{a.tag}", rec)


# ----------------------------------------------------------------------------- moments

def stage_moments(a):
    """Moments sum_ml |c_ml| (2m+1)^a (2l+2)^b (a + b <= 3) of every array of --candidate and of
    the published arrays; (2m+1) and (2l+2) bound the radial and angular frequencies of the
    families of set 2, so these sums bound the derivatives of the reconstructed fields."""
    cand = cio.load_candidate(a.candidate)
    pub = load_field(f"{a.data}/UP.mat", 2)
    orders = [(i, j) for i in range(4) for j in range(4) if i + j <= 3]
    m0 = pub.M
    rec = {"candidate": describe(a.candidate, a.data), "M": cand.M, "L": cand.L,
           "published_M": m0, "orders": [list(o) for o in orders], "arrays": {}}
    for k in ("u1", "u2", "u3", "p"):
        C, P = np.abs(getattr(cand, k)), np.abs(getattr(pub, k))
        out = {}
        for i, j in orders:
            wc = np.outer((2 * np.arange(C.shape[0]) + 1.0) ** i,
                          (2 * np.arange(C.shape[1]) + 2.0) ** j)
            wp = np.outer((2 * np.arange(P.shape[0]) + 1.0) ** i,
                          (2 * np.arange(P.shape[1]) + 2.0) ** j)
            vc, vp = float(np.sum(C * wc)), float(np.sum(P * wp))
            tail = float(np.sum((C * wc)[m0:]))
            out[f"{i},{j}"] = {"candidate": vc, "published": vp,
                               "relative_change": vc / vp - 1.0,
                               "rows_from_published_M_fraction": tail / vc}
        rec["arrays"][k] = out
        worst = max(abs(v["relative_change"]) for v in out.values())
        print(f"{k}: largest relative change of a moment {worst:.3e}", flush=True)
    write(a.out, f"moments{a.tag}", rec)


# ----------------------------------------------------------------------------- pressure-fit

def stage_pressure_fit(a):
    """Upper bounds for the norm of the Leray projection of the residual: the stored pressure
    is kept and an extra pressure q = cos(beta) sum_kl c_kl cos(2 k beta) cos(2 l theta)
    (radial family "11", even about beta = pi/2 like the far-field multipoles r^-3 P_2,
    r^-5 P_4, ...; the stored pressure has the family cos((2k+1) beta)) is fitted by
    least squares, |P E| <= |E - grad q|. The meridional residual and the gradient are
    integrated by the binary64 quarter rule of size --quarter (exact for
    beta-degrees below P / 2, whatever the parity) and the exact theta rule."""
    from quadrature import quarter_rule
    from spectral_basis import trig_table
    t0 = time.time()
    cand = cio.load_candidate(a.candidate)
    M, L = cand.M, cand.L
    N0, N1 = exact_grid(M, L)
    P = a.quarter[0] if a.quarter else 4 * ((4 * M + 12) // 2 + 1) * 2
    bq, wbq = quarter_rule(P)
    _, _, th, wt = exact_rule(4, N1)
    R = stationary_residual(cand, bq, th)
    W = SCALE * np.outer(wbq, wt)
    swirl = float(np.sum(W * R[2] ** 2))
    merid = float(np.sum(W * (R[0] ** 2 + R[1] ** 2)))
    rec = {"candidate": describe(a.candidate, a.data), "M": M, "L": L, "quarter_rule": P,
           "eps_U_code": float(np.sqrt(swirl + merid)), "swirl_part_code": float(np.sqrt(swirl)),
           "meridional_part_code": float(np.sqrt(merid)), "fits": []}
    be = 1.0 / SCALE
    WB, WT = wbq[:, None], wt[:, None]
    for kq, lq in a.qbasis:
        R1 = be * trig_table(kq, bq, "D_p_r", "11")
        R2 = be * trig_table(kq, bq, "I", "11")
        T1 = trig_table(lq, th, "I", "11")
        T2 = trig_table(lq, th, "D", "11")
        A1, B1 = R1.T @ (WB * R1), T1.T @ (WT * T1)
        A2, B2 = R2.T @ (WB * R2), T2.T @ (WT * T2)
        from scipy.linalg import eigh as geigh
        al, Ua = geigh(A1, A2 + 1e-14 * np.trace(A2) / len(A2) * np.eye(len(A2)))
        bt, Vb = geigh(B2, B1)
        C = R1.T @ (WB * R[0] * WT.T) @ T1 + R2.T @ (WB * R[1] * WT.T) @ T2
        X = Ua @ ((Ua.T @ C @ Vb) / (al[:, None] + bt[None, :])) @ Vb.T
        g0, g1 = R1 @ X @ T1.T, R2 @ X @ T2.T
        rest = float(np.sum(W * ((R[0] - g0) ** 2 + (R[1] - g1) ** 2)))
        rec["fits"].append({"basis": [kq, lq], "meridional_after_fit_code": float(np.sqrt(rest)),
                            "leray_upper_code": float(np.sqrt(swirl + rest)),
                            "leray_upper_euclidean": float(np.sqrt(swirl + rest)) * EUCLID,
                            "max_coefficient": float(np.abs(X).max()),
                            "seconds": round(time.time() - t0, 1)})
        print(rec["fits"][-1], flush=True)
    write(a.out, f"pressure-fit{a.tag}", rec)


# ----------------------------------------------------------------------------- two-parity

# A layout whose radial families have the other parity at beta = pi/2 than those of set 2:
# velocity sin(2n beta) as in boundary set 3 (odd about pi/2) and pressure cos(2(n-1) beta)
# (even about pi/2). It is not a layout of the source and has no Lean reconstruction.
OTHER_PARITY_SET = 6


def stage_two_parity(a):
    """Joint least squares over the set-2 corrections (M x L) and corrections in the layout
    OTHER_PARITY_SET (--M2 x L), around --base, on the binary64 quarter
    rule (the two parities make the uniform rule inexact). Preconditioned conjugate gradients
    on the joint normal equations, with the block preconditioners of the two spaces; the
    iterate is saved every --checkpoint-every iterations and --resume restarts from it."""
    import spectral_basis
    from lsq_solver import FAMILIES
    from quadrature import quarter_rule
    spectral_basis.BOUNDARY_SETS.setdefault(
        OTHER_PARITY_SET, {"u1": ("00", "11"), "u2": ("00", "00"), "u3": ("00", "01"),
                           "p": ("11", "11")})
    t0 = time.time()
    base = cio.padded(cio.load_candidate(a.base), a.M, a.L)
    P = a.quarter[0] if a.quarter else 4 * ((4 * max(a.M, a.M2) + 12) // 2 + 1) * 2
    bq, wbq = quarter_rule(P)
    _, _, th, wt = exact_rule(4, exact_grid(a.M, a.L)[1])
    R = stationary_residual(base, bq, th)
    W = SCALE * np.outer(wbq, wt)
    f = [r[None] for r in R]
    e0 = float(np.sqrt(sum(np.sum(W * r * r) for r in R)))
    log = []

    def say(msg):
        print(msg, flush=True)
        log.append(msg)

    say(f"base {base.M} x {base.L}, quarter rule {P}, eps_U code {e0:.10e}")
    S = [GalerkinLSQ(base, 2, a.M, a.L, bq, wbq, th, wt, SCALE, log=say),
         GalerkinLSQ(base, OTHER_PARITY_SET, a.M2, a.L, bq, wbq, th, wt, SCALE, log=say)]
    for s_ in S:
        s_.build_preconditioner()

    def apply(xs):
        ys = [s_.apply(x) for s_, x in zip(S, xs)]
        return [ys[0][c] + ys[1][c] for c in range(3)]

    def normal(xs):
        Y = apply(xs)
        return [s_.adjoint(Y) for s_ in S]

    def dot(u, v):
        return float(sum(GalerkinLSQ._dot(x, y)[0] for x, y in zip(u, v)))

    def axpy(al, x, y):
        return [{k: yy[k] + al * xx[k] for k in FAMILIES} for xx, yy in zip(x, y)]

    def objective(xs):
        Y = apply(xs)
        return float(np.sqrt(sum(np.sum(W * (Y[c][0] + f[c][0]) ** 2) for c in range(3))))

    ck = Path(a.out) / f"two-parity{a.tag}-checkpoint.npz"
    xs, done, hist = [s_.zeros(1) for s_ in S], 0, []
    if a.resume and ck.exists():
        with np.load(ck) as zf:
            xs = [{k: zf[f"x{i}_{k}"] for k in FAMILIES} for i in range(2)]
            done = int(zf["iterations"])
            hist = [tuple(h) for h in zf["objective"]]
        say(f"resumed from {ck.name} after {done} iterations")

    def save(it):
        arrays = {f"x{i}_{k}": xs[i][k] for i in range(2) for k in FAMILIES}
        cio.atomic_savez(ck, iterations=np.array(it), objective=np.array(hist).reshape(-1, 2),
                         **arrays)

    # conjugate gradients restart from the stored iterate: r = b - N x
    b0 = [s_.adjoint([-fc for fc in f]) for s_ in S]
    r = [{k: bb[k] - nn[k] for k in FAMILIES} for bb, nn in zip(b0, normal(xs))]
    z = [s_.precondition(x) for s_, x in zip(S, r)]
    pdir = z
    rz = dot(r, z)
    for it in range(done + 1, a.maxiter + 1):
        Ap = normal(pdir)
        al = rz / dot(pdir, Ap)
        xs = axpy(al, pdir, xs)
        r = axpy(-al, Ap, r)
        z = [s_.precondition(x) for s_, x in zip(S, r)]
        rzn = dot(r, z)
        pdir = axpy(rzn / rz, pdir, z)
        rz = rzn
        if it % a.report_every == 0:
            hist.append((it, objective(xs)))
            say(f"  it {it}: objective {hist[-1][1]:.10e} ({time.time() - t0:.0f} s)")
        if it % a.checkpoint_every == 0:
            save(it)
    save(max(done, a.maxiter))
    rec = {"base": describe(a.base, a.data), "set2": [a.M, a.L],
           "other_parity": [a.M2, a.L], "quarter_rule": P, "eps_U_code_base": e0,
           "objective_history": [list(h) for h in hist], "iterations": a.maxiter,
           "seconds": round(time.time() - t0, 1), "log": log}
    write(a.out, f"two-parity{a.tag}", rec)


# ----------------------------------------------------------------------------- export

def stage_export(a):
    cand = cio.load_candidate(a.candidate)
    words = Path(a.words_dir or HERE / "Data")
    ev = json.loads(Path(a.evaluation).read_text()) if a.evaluation else None
    prov = {"derivedFrom": {"repository": SOURCE["repository"], "commit": SOURCE["commit"],
                            "file": "UP.mat", "sha256": check(a.data, "UP.mat")},
            "method": ("one Gauss-Newton least-squares step of refine-profile.py (stage newton) "
                       "from UP.mat padded to the shape below"),
            "layout": ("boundary set 2 of the source: u1 sin((2m+1) beta) x P_(2l+2) Legendre "
                       "family, u2 the polar overwrite of u1 (M + 1 rows), u3 sin((2m+1) beta) x "
                       "sin((2l+1) theta), p cos((2m+1) beta) x cos(2l theta); beta = "
                       "atan(r / scale)"),
            "trust": "Literal coefficient inputs only; no residual or stability bound"}
    if ev is not None:
        dd = [v for k, v in ev.items() if k.startswith("dd_")]
        prov["float64Evaluation"] = {
            "note": "untrusted floating-point values of refine-profile.py --stage evaluate",
            "eps_U_code_double_double": dd[0]["eps_U_code"] if dd else None,
            "eps_U_euclidean": dd[0]["eps_U_euclidean"] if dd else None,
            "compactified_residual_energy": ev["compactified_residual_energy"],
            "published_compactified_residual_energy": ev["published_compactified_residual_energy"],
            "energy_ratio_published_over_candidate": ev["energy_ratio_published_over_candidate"]}
    rec = cio.export_words(cand, words, prov)
    back = {k: cio.read_words(words / f"{k}.hex", getattr(cand, k).shape) for k in cio.ARRAYS}
    same = all(np.array_equal(back[k], getattr(cand, k)) for k in cio.ARRAYS)
    if not same:
        raise RuntimeError("hex round trip changed a word")
    # the encoder against the digests that Profile/Data records for the published UP.mat
    import hashlib
    pub = load_field(f"{a.data}/UP.mat", 2, overwrite=False)
    ref = json.loads((HERE.parent.parent / "Profile" / "Data" / "provenance.json").read_text())
    encoder = {k: {"hex": hashlib.sha256(cio.hex_words(getattr(pub, "stored_u2" if k == "u2"
                                                                  else k)).encode()).hexdigest()
                   == ref["arrays"][k]["hexSHA256"],
                   "rational": cio.rational_digest(getattr(pub, "stored_u2" if k == "u2" else k))
                   == ref["arrays"][k]["rationalSHA256"]} for k in cio.ARRAYS}
    if not all(v["hex"] and v["rational"] for v in encoder.values()):
        raise RuntimeError("the encoder does not reproduce the digests of Profile/Data")
    try:
        shown = str(words.resolve().relative_to(HERE))
    except ValueError:
        shown = words.name
    write(a.out, f"export{a.tag}", {"words_dir": shown, "round_trip_identical": same,
                                    "encoder_reproduces_published_digests": encoder,
                                    "provenance": rec})


# ----------------------------------------------------------------------------- main

STAGES = {"newton": stage_newton, "evaluate": stage_evaluate,
          "compensation": stage_compensation, "eigen": stage_eigen,
          "even-check": stage_even_check, "moments": stage_moments,
          "pressure-fit": stage_pressure_fit,
          "two-parity": stage_two_parity,
          "export": stage_export}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--data", required=True, help="source repository data directory")
    ap.add_argument("--out", required=True, help="directory for stage results")
    ap.add_argument("--stage", required=True, choices=sorted(STAGES))
    ap.add_argument("--base", help="candidate to refine (default DATA/UP.mat)")
    ap.add_argument("--candidate", help="candidate npz to evaluate or export")
    ap.add_argument("--M", type=int, default=1200, help="radial modes of the refined candidate")
    ap.add_argument("--L", type=int, default=150, help="angular modes of the refined candidate")
    ap.add_argument("--M2", type=int, default=300, help="radial modes of the other-parity layout")
    ap.add_argument("--maxiter", type=int, default=80)
    ap.add_argument("--rtol", type=float, default=1e-9)
    ap.add_argument("--checkpoint-every", type=int, default=10)
    ap.add_argument("--report-every", type=int, default=10)
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--dd", action="store_true", help="also evaluate eps_U in double-double")
    ap.add_argument("--quarter", type=int, nargs="*", default=[],
                    help="sizes P of double-double quarter rules in the evaluate stage")
    ap.add_argument("--words-dir", help="output folder of the export stage")
    ap.add_argument("--evaluation", help="evaluate-stage JSON recorded by the export stage")
    ap.add_argument("--mesh", type=int, nargs=2, default=(3000, 1500),
                    help="mesh intervals in beta and theta of the compensation stage")
    ap.add_argument("--gauss", type=int, nargs="*", default=[2400, 3000],
                    help="Gauss-Legendre nodes in beta of the eigen stage")
    ap.add_argument("--qbasis", type=int, nargs=2, action="append", default=None,
                    help="radial and angular sizes of the extra pressure (pressure-fit)")
    ap.add_argument("--fields", type=int, nargs="*", default=[0, 18],
                    help="even finite-rank fields of the even-check stage")
    ap.add_argument("--skip-published", action="store_true",
                    help="even-check: do not repeat the solves around UP.mat")
    ap.add_argument("--tag", default="", help="suffix of the result names")
    a = ap.parse_args()
    a.base = a.base or f"{a.data}/UP.mat"
    a.qbasis = a.qbasis or [[200, 150], [400, 150]]
    Path(a.out).mkdir(parents=True, exist_ok=True)
    STAGES[a.stage](a)


if __name__ == "__main__":
    main()
