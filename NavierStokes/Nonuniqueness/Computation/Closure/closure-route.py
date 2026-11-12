#!/usr/bin/env python3
"""Closure scalars and route decision for the Hou-Wang-Yang formalization (untrusted float64 inputs).

Reads the outputs of the scripts listed below, converts every quantity to Euclidean
volume on R^3 (the ball eigenvectors of eig.mat are normalized in the quadrant
convention, Euclidean / (4 pi), so all finite-rank fields are divided by sqrt(4 pi)),
chooses rational targets with margins, and checks in exact rational arithmetic the budget

    eps + (sqrt(g) A + g I) r0^2 <= a r0,   a r0^2 <= 4 b r1^2

of NavierStokes.exists_solenoidal_transport_correction_of_finiteRank, with
a = 1/4 - 199/1000 - M2 - K7 and b = 1 - M1.  The capture constants K5, K6, eps4 are
those of the shifted compensation Q_d = Q + delta_Q 1_{B32} I, which is positive
semidefinite, and enter the bound for the published Q

    <Q f, f> - sum_j <f, Q psi_j>^2 / lambda_j
        <= M1 |grad f|^2 + (eta2 M1 + eps3 p0 / (1 - eps3)) |f|^2,
    M1 = K5 + K6 / (1 - eps4^2).

This follows from HWY Lemma 3 applied to Q_d.  For g in span(psi_j),
<Q_d f, g>^2 / <Q_d g, g> <= <Q f, g>^2 / <Q g, g> + delta_Q <f, g>^2 / |g|^2, so the
Q_d-projection of f onto span(psi_j) is at most the published quadratic divided by
(1 - eps3) plus delta_Q |Pi f|^2, with Pi the L2(B32) projection onto span(psi_j);
this excess cancels against <Q f, f> = <Q_d f, f> - delta_Q |f|^2_{L2(B32)}.  The angle
bound |f_sm|_E^2 <= |f^E|_E^2 / (1 - eps4^2) is the sharp form of (B.3).  K7 and eps4 are operator
(product-norm) forms.

Run order, with DATA the data folder of the source repository and R = results/
(each run is under 5 minutes at 2 BLAS threads):

    validate-fields.py DATA R/validate-fields.json
    phi-residual-gram.py DATA R/phi-residual-conv.json --plus-only --grid 900 500 640 \\
        --grid 1400 800 800 --grid 2200 1100 900          (also writes R/G_q_even.npy)
    phi-residual-structure.py DATA R/phi-residual-structure.json
    projected-residual.py DATA R/G_q_even.npy R/projected-residual.json --grid 900 500 640 \\
        --grid 1400 800 800 --grid 2200 1100 900 --pressure 300 150 --pressure 600 300 \\
        --solenoidal 300 150 --solenoidal 600 300
    ball-capture.py DATA even R/ball-capture-even.json
    ball-capture.py DATA odd R/ball-capture-odd.json
    compensation-qmin.py DATA/approx_Q.mat R/compensation-qmin.json
    pointwise-bounds.py DATA R/G_q_even.npy R/pointwise-bounds.json
    odd-phi-gram.py DATA R/odd-phi-gram.json              (also writes R/G_q_odd.npy)
    rhs-spectrum.py DATA R/rhs-spectrum.json
    eigenfunction-capture.py DATA R/eigenfunction-capture.json
    closure-route.py DATA R route.json

The radii are rounded for the exact a and b and then raised in their last decimal place until
the decimal lower values of a and b used in Lean pass both inequalities as well (`radii`). The
residual bound eps is that of the published candidate (1/20000 against the validate-fields value)
unless --eps gives the Euclidean residual norm of another candidate and its rational bound; only
eps, the radii and the determinant-route quantities depend on it.

Usage: closure-route.py DATA_DIR OUT_DIR ROUTE_JSON [--eps EPS_FLOAT:EPS_RATIONAL]
"""

import argparse
import json
import math
import sys
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import closure_fields as cf  # noqa: E402

SQRT4PI = math.sqrt(4 * math.pi)


def up(x, digits=4):
    """Smallest decimal rational with `digits` significant digits that is >= x."""
    if x <= 0:
        return Fr(0)
    e = math.floor(math.log10(x)) - digits + 1
    q = Fr(10) ** e if e >= 0 else Fr(1, 10 ** (-e))
    return q * math.ceil(Fr(x) / q)


def down(x, digits=4):
    e = math.floor(math.log10(x)) - digits + 1
    q = Fr(10) ** e if e >= 0 else Fr(1, 10 ** (-e))
    return q * math.floor(Fr(x) / q)


def sqrt_up(q, digits=6):
    s = up(math.sqrt(float(q)), digits)
    while s * s < q:
        s += Fr(1, 10 ** digits)
    return s


def txt(q):
    return f"{q.numerator}/{q.denominator}"


def last_place(r):
    """One unit in the fourth significant digit of r."""
    return Fr(10) ** (math.floor(math.log10(float(r))) - 3)


def radii(a, b, a_dec, b_dec, eps, M3):
    """r0 and r1 for hbudget eps + M3 r0^2 <= a r0 and hgradient a r0^2 <= 4 b r1^2: rounded to
    three digits for the exact a, b, then raised in the last decimal place until the decimal lower
    values a_dec, b_dec pass both inequalities as well."""
    r0f = (float(a) - math.sqrt(float(a * a - 4 * eps * M3))) / (2 * float(M3))
    r0 = up(r0f * 1.002, 3)
    while not (eps + M3 * r0 ** 2 <= a * r0):
        r0 += r0 / 1000
    while not (eps + M3 * r0 ** 2 <= a_dec * r0):
        r0 += last_place(r0)
    r1 = up(float(r0) * math.sqrt(float(a) / (4 * float(b))) * 1.001, 3)
    while not (a * r0 ** 2 <= 4 * b * r1 ** 2):
        r1 += r1 / 1000
    while not (a_dec * r0 ** 2 <= 4 * b_dec * r1 ** 2):
        r1 += last_place(r1)
    return r0, r1


def l1_bounds(fld):
    """Coefficient bounds: sup |phi| and sup |d phi| per component from |coefficients|."""
    bf = np.linspace(0, np.pi / 2, 4001)
    a = 1.0 / fld.scale

    def term(comp, rkey, tkey, scale):
        br, bt = fld.bdry[comp]
        nr, nt = fld.nmodes(comp)
        C = fld.coef[comp] @ fld.conv[comp] if comp in fld.conv else fld.coef[comp]
        sr = np.abs(cf.trig(nr, bf, rkey, br)).max(0)
        st = np.abs(cf.trig(nt, bf, tkey, bt)).max(0)
        return abs(scale) * float(sr @ np.abs(C) @ st)

    grad = {
        "A11": [("u1", "D11_r", "I", a)], "A12": [("u2", "D21_θ", "I", a)],
        "A13": [("u3", "D31_ϕ", "I", a)],
        "A21": [("u1", "D12_r", "D", a), ("u2", "D12_θ", "I", -a)],
        "A22": [("u1", "D22_r", "I", a), ("u2", "D22_θ", "D", a)],
        "A23": [("u3", "D32_ϕ", "D", a)], "A31": [("u3", "D13_ϕ", "I", -a)],
        "A32": [("u3", "D23_ϕ", "Cot", -a)],
        "A33": [("u1", "D33_r", "I", a), ("u2", "D33_θ", "Cot", a)],
    }
    g = {k: sum(term(*t) for t in v) for k, v in grad.items()}
    val = [term(c, "Cos", "I", 1.0) for c in ("u1", "u2", "u3")]
    return float(np.sqrt(sum(x * x for x in g.values()))), float(np.sqrt(sum(x * x for x in val)))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("data", type=Path)
    ap.add_argument("results", type=Path)
    ap.add_argument("route", type=Path)
    ap.add_argument("--eps", metavar="EPS_FLOAT:EPS_RATIONAL",
                    help="Euclidean residual norm of the candidate (float64) and its rational bound")
    args = ap.parse_args()
    data, od, route_path = args.data, args.results, args.route
    J = lambda name: json.loads((od / name).read_text())  # noqa: E731
    val = J("validate-fields.json")
    res = J("phi-residual-conv.json")
    struct = J("phi-residual-structure.json")
    proj = J("projected-residual.json")
    be, bo = J("ball-capture-even.json"), J("ball-capture-odd.json")
    qmin = J("compensation-qmin.json")
    pw = J("pointwise-bounds.json")
    odd = J("odd-phi-gram.json")
    spec = J("rhs-spectrum.json")
    efc = J("eigenfunction-capture.json")
    fine = res["grids"][-1]["plus_rhs"]
    mats = res["grids"][-1]["plus_rhs_matrices"]
    lam_e, _ = cf.load_eig(str(data / "eig.mat"))["even"]
    lam_o, _ = cf.load_eig(str(data / "eig.mat"))["odd"]
    Gq_e = np.load(od / "G_q_even.npy")
    Gq_o = np.load(od / "G_q_odd.npy")

    # ------------------------------------------------------------- shared rational choices
    eta1 = Fr(199, 1000)
    eta2 = Fr(1, 200)
    lamQ = Fr(9, 2)
    deltaQ = Fr(1, 5000)
    K5 = (lamQ + deltaQ) / (eta2 + Fr(100 ** 2, 32 ** 2))
    eps3 = Fr(1, 10 ** 8)

    def shift_rec(b, d):
        return min(b["shifts"], key=lambda r: abs(r["delta"] - d))

    se, so = shift_rec(be, float(deltaQ)), shift_rec(bo, float(deltaQ))
    K6e, K6o = up(se["K6_exact"] + 3e-4), up(so["K6_exact"] + 3e-4)
    # eps4 in operator form, and in the vector form of HWY Lemma 2 as an alternative
    eps4e, eps4o = up(se["eps4_op"] * 1.05, 3), up(so["eps4_op"] * 1.05, 3)
    eps4e_vec, eps4o_vec = up(se["eps4_vec"] * 1.05, 3), up(so["eps4_vec"] * 1.05, 3)
    p0e = up(float(lam_e.max()) * np.linalg.eigvalsh(Gq_e)[-1] * 1.01, 3)
    p0o = up(float(lam_o.max()) * np.linalg.eigvalsh(Gq_o)[-1] * 1.01, 3)

    def capture(K6, eps4, p0):
        M1 = K5 + K6 / (1 - eps4 ** 2)
        return M1, eta2 * M1 + eps3 / (1 - eps3) * p0

    M1e, M2e = capture(K6e, eps4e, p0e)
    M1o, M2o = capture(K6o, eps4o, p0o)
    M1e_vec, M2e_vec = capture(K6e, eps4e_vec, p0e)
    M1o_vec, _ = capture(K6o, eps4o_vec, p0o)

    # ------------------------------------------------------------- profile closure inputs
    if args.eps:
        eps_text, eps_q = args.eps.split(":")
        eps_float, eps = float(eps_text), Fr(eps_q)
    else:
        eps_float, eps = val["profile_residual_euclidean"], Fr(1, 20000)
    assert float(eps) > eps_float
    g = up(np.linalg.eigvalsh(Gq_e)[-1] * 1.001, 3)
    sg = sqrt_up(g)
    bern = 0.97  # mesh sup / true sup for trigonometric degrees (604, 302) on the 3001 x 1501 mesh
    A_float = pw["A_op_quadrant"] / SQRT4PI / bern
    A = up(A_float * 1.05, 3)
    # componentwise form sqrt(sum_j sum_ki |D_j,ki|_inf^2), the bound of norm_l2MatrixTransport_le
    A_comp_float = pw["A_source_form_quadrant"] / SQRT4PI / bern
    A_comp = up(A_comp_float * 1.05, 3)
    I_float = fine["interaction_sqrt_sum_quadrant"] / SQRT4PI
    I = up(I_float * 1.05, 3)
    M3 = sg * A + g * I
    M3_comp = sg * A_comp + g * I
    K7_pub = fine["K7_operator_quadrant"]
    K7_target = Fr(1, 250)

    def closure(K7, M3_=M3):
        a = Fr(1, 4) - eta1 - M2e - K7
        b = 1 - M1e
        rec = {"a": a, "b": b}
        if a <= 0 or a * a < 4 * eps * M3_:
            rec["feasible"] = False
            return rec
        r0, r1 = radii(a, b, down(float(a), 4), down(float(b), 3), eps, M3_)
        rec.update({"feasible": True, "r0": r0, "r1": r1,
                    "hbudget_slack": a * r0 - eps - M3_ * r0 ** 2,
                    "hgradient_slack": 4 * b * r1 ** 2 - a * r0 ** 2,
                    "closure_ratio_a2_over_4epsM3": float(a * a / (4 * eps * M3_))})
        return rec

    def passes(a, b, M3_, r0, r1):
        return eps + M3_ * r0 ** 2 <= a * r0 and a * r0 ** 2 <= 4 * b * r1 ** 2

    pub = closure(Fr(K7_pub))
    tgt = closure(K7_target)
    r0, r1 = tgt["r0"], tgt["r1"]
    # decimal lower values of a and b for the Lean statement, rechecked exactly
    a_dec, b_dec = down(float(tgt["a"]), 4), down(float(tgt["b"]), 3)
    assert a_dec <= tgt["a"] and b_dec <= tgt["b"]
    dec_ok = passes(a_dec, b_dec, M3, r0, r1)
    # the same decimals with the vector form of eps4
    a_vec, b_vec = Fr(1, 4) - eta1 - M2e_vec - K7_target, 1 - M1e_vec
    vec_ok = dec_ok and a_dec <= a_vec and b_dec <= b_vec
    # componentwise A (the bound of norm_l2MatrixTransport_le)
    comp = closure(K7_target, M3_comp)
    comp_ok = comp["feasible"] and passes(a_dec, b_dec, M3_comp, comp["r0"], comp["r1"])
    A_max_at_r0 = ((a_dec * r0 - eps) / r0 ** 2 - g * I) / sg
    Gr_q = cf.QUADRANT_FROM_CODE * np.array(mats["G_r"])
    Gq_grid = cf.QUADRANT_FROM_CODE * np.array(mats["G_rhs"])
    rel_res = [float(x) for x in np.sqrt(np.diag(Gr_q)) / (np.sqrt(np.diag(Gq_grid)) * lam_e)]
    K7_max = float(Fr(1, 4) - eta1 - M2e) - math.sqrt(4 * float(eps) * float(M3))
    # the scalar form sqrt(g lambda_max(G_r)) of the residual bound
    K7_scalar_pub = math.sqrt(float(g) * float(np.linalg.eigvalsh(Gr_q)[-1]))
    gr_target = K7_target ** 2 / g
    gr_max = K7_max ** 2 / float(g)

    # ------------------------------------------------------------- Leray-projected residual
    pfin = proj["grids"][-1]
    lower = max(r["K7_lower"] for r in pfin["solenoidal_projections"])
    upper = min(r["K7_upper"] for r in pfin["pressure_fits"])
    largest_basis = max((r["basis"] for r in pfin["solenoidal_projections"]), key=lambda b: b[0] * b[1])
    leray = {
        "meaning": ("|Pi_W r| <= |P r| <= |r - grad p| for solenoidal subspaces W and pressures p; the "
                    "swirl part of P r is that of r"),
        "grid": pfin["grid"],
        "K7_lower_by_solenoidal_basis": {f"{r['basis'][0]} x {r['basis'][1]}": r["K7_lower"]
                                         for r in pfin["solenoidal_projections"]},
        "K7_upper_by_pressure_basis": {f"{r['basis'][0]} x {r['basis'][1]}": r["K7_upper"]
                                       for r in pfin["pressure_fits"]},
        "K7_bracket": [lower, upper],
        "grid_convergence": [{"grid": gr["grid"],
                              "bracket": [max(r["K7_lower"] for r in gr["solenoidal_projections"]),
                                          min(r["K7_upper"] for r in gr["pressure_fits"])]}
                             for gr in proj["grids"]],
        "orthogonality_to_pressure_gradients": {
            "solenoidal_projections_max": max(r["gradient_content_max"]
                                              for gr in proj["grids"] for r in gr["solenoidal_projections"]),
            "published_phi_max": max(gr["phi_gradient_content_max"] for gr in proj["grids"])},
    }

    # ------------------------------------------------------------- loose (coefficient) bounds
    phis = [cf.load_phi_even(str(data / f"phi_even/UP_phi_{j}.mat")) for j in range(19)]
    l1 = [l1_bounds(f) for f in phis]
    A_l1 = float(np.sqrt(sum(x[0] ** 2 for x in l1))) / SQRT4PI
    val_l1 = float(np.sqrt(sum(x[1] ** 2 for x in l1))) / SQRT4PI
    A_max_loose = (float(tgt["a"]) ** 2 / (4 * float(eps)) - float(g * I)) / float(sg)

    # ------------------------------------------------------------- determinant route
    one_m_theta = 1 - M1o
    a_o = Fr(1, 4) - eta1 - M2o
    c = down(float(a_o / one_m_theta), 3)
    assert one_m_theta * c <= a_o
    GUinf = up(pw["GU_inf_quadrant"] / SQRT4PI / bern * 1.05, 3)
    GUgrad = up(pw["GU_grad_frobenius_quadrant"] / SQRT4PI / bern * 1.05, 3)
    GUinf_loose = up(pw["loose_GU_inf"] / SQRT4PI / bern * 1.05, 3)
    GUgrad_loose = up(pw["loose_GU_grad"] / SQRT4PI / bern * 1.05, 3)
    cf_ = float(c)
    kappa_c = 0.25 ** 0.25 * 0.75 ** 0.75 * cf_ ** -0.25   # sup of |u|^(1/2)|grad u|^(3/2) / |u|_E^2
    talenti = (2 ** (2 / 3) / (3 ** 0.5 * math.pi ** (2 / 3))) ** 1.5

    def eps_det(CL, gi, gg):
        u1 = (math.sqrt(CL) * float(r0) ** 0.25 * float(r1) ** 0.75 * math.sqrt(CL * kappa_c)
              + CL * kappa_c * float(r1))
        u2 = float(gi) * float(r0) / math.sqrt(cf_) + float(gg) * float(r0) / cf_
        return u1 + u2, u1, u2

    # L4 constants C_L of |u|_4^2 <= C_L |u|^(1/2) |grad u|^(3/2).  The default is the constant proved
    # in Lean (NavierStokes.l4_ladyzhenskaya_gradient: 27 |u|_4^8 <= |u|^2 |grad u|^6, so C_L = 3^(-3/4),
    # with the c-weighted vector form Stationary.norm_l4CLM_apply_sq_le_weighted); the constant 2 of the
    # plan statement l4_ladyzhenskaya and Talenti's constant are kept for comparison.
    CL_L4 = "Ladyzhenskaya constant 3^(-3/4) <= 4387/10000 (27 |u|_4^8 <= |u|^2 |grad u|^6)"
    CL_PLAN = "plan constant 2 (|u|_4^4 <= 4 |u| |grad u|^3)"
    CL_TALENTI = "Talenti constant K_s^(3/2) = 0.2793"
    assert Fr(4387, 10000) ** 4 * 27 >= 1          # 3^(-3/4) <= 4387/10000
    det = {}
    for name, CL in ((CL_L4, float(Fr(4387, 10000))), (CL_PLAN, 2.0), (CL_TALENTI, talenti)):
        for lab, gi, gg in (("tight pointwise maps", GUinf, GUgrad),
                            ("loose pointwise maps", GUinf_loose, GUgrad_loose)):
            e, e1, e2 = eps_det(CL, gi, gg)
            eq = up(e * 1.01, 3)
            det[f"{name}; {lab}"] = {
                "eps": txt(eq), "eps_float": e, "eps_U1_part": e1, "eps_U2_part": e2,
                "kappa_prime": float(one_m_theta - eq),
                "tG_max_for_delta_0": float(one_m_theta / eq),
                "tG_max_for_delta_0.01": float((one_m_theta - Fr(1, 100)) / eq)}
    det_main = det[f"{CL_L4}; tight pointwise maps"]

    # ------------------------------------------------------------- eigenpair route of Proposition 2
    lam_bar = -0.11314203274385946
    sv = math.sqrt(4 * math.pi) * cf.SCALE      # |v|_Euclidean / |v|_source for the stored eigenfunction
    gradv_inf, v_inf = 3.39973 / sv, 2.51136 / sv
    U2_l2 = fine["finite_rank_map_norm"] * float(r0)
    eps5 = (float(r0) + U2_l2) * gradv_inf + float(r1) * v_inf + float(GUgrad) * float(r0)
    M0 = 6.38757 + eps5
    M5 = 0.25 - float(eta1) - lam_bar - float(M2o)
    M3v = M0 * (1 + odd["map_norm_Gv"]) ** 2
    prop2 = {"eps_v_float": 1.65374e-5, "eps5": eps5,
             "radii": "r0, r1 of the refreshed even fields",
             "M0": M0, "M5_upper": M5,
             "M3v": M3v, "threshold_eps_v_plus_eps5": M5 ** 2 / (4 * M3v),
             "threshold_if_Gv_were_0": M5 ** 2 / (4 * M0)}

    # ------------------------------------------------------------- shift options table
    def opts(b):
        rows = []
        plans = {round(p["delta_Q"], 7): p for p in qmin["mesh_plans"]}
        base = b["shifts"][0]["K5"] + b["shifts"][0]["K6_exact"] / (1 - b["shifts"][0]["eps4_op"] ** 2)
        for r in b["shifts"]:
            d = r["delta"]
            m1_sharp = r["K5"] + r["K6_exact"] / (1 - r["eps4_op"] ** 2)
            m1_paper = r["K5"] + r["K6_exact"] / (1 - r["eps4_op"]) ** 2
            rows.append({"delta_Q": d, "K6": r["K6_exact"], "eps4": r["eps4_op"], "eps4_vector_form": r["eps4_vec"],
                         "M1_sharp_form": m1_sharp, "M1_paper_form": m1_paper,
                         "b_sharp": 1 - m1_sharp, "b_paper": 1 - m1_paper,
                         "a_loss": float(eta2) * (m1_sharp - base),
                         "qmin_mesh_vertices_float": plans.get(round(d, 7), {}).get("vertices")})
        return rows

    def m1_loss(b, r, paper=False):
        den = (1 - r["eps4_op"]) ** 2 if paper else 1 - r["eps4_op"] ** 2
        return r["K5"] + r["K6_exact"] / den - (b["shifts"][0]["K5"] + b["shifts"][0]["K6_exact"])

    cross = ("none: the Q_d-projection exceeds the published quadratic divided by (1 - eps3) by at most "
             "delta_Q |Pi f|^2, which cancels against <Q f, f> = <Q_d f, f> - delta_Q |f|^2_{L2(B32)}")
    route = {
        "package": "closure route",
        "source": {"repository": "HouGroup2026/3d-navier-stokes-nonuniqueness", "commit": cf.SOURCE_COMMIT},
        "measure": ("Euclidean volume on R^3 (Lean's volume) throughout. The ball eigenvectors of eig.mat "
                    "are E-normalized in the quadrant convention (Euclidean / (4 pi)); every finite-rank field "
                    "is divided by sqrt(4 pi), which leaves g, K7, |G^U|, |G^v|, lambda_j, K5, K6, eps3, eps4 "
                    "unchanged and divides A, I, sup norms and pointwise map norms by sqrt(4 pi). The source "
                    "pairing is Euclidean / (4 pi 22^2)."),
        "status": "float64 study, untrusted; every value below is a target for a certificate package",
        "i_profile_closure": {
            "statement": "NavierStokes.exists_solenoidal_transport_correction_of_finiteRank, hbudget and hgradient",
            "common": {"eps": txt(eps), "eps_float": eps_float,
                       **({"eps_source": "--eps"} if args.eps else {}),
                       "g": txt(g), "sqrt_g_upper": txt(sg),
                       "A": txt(A), "A_float": A_float, "I": txt(I), "I_float": I_float,
                       "M3": txt(M3), "M1": txt(M1e), "M1_float": float(M1e), "M2": txt(M2e),
                       "M2_float": float(M2e), "K5": txt(K5), "K6": txt(K6e), "eps4": txt(eps4e),
                       "eps4_form": "operator (see v_labels.eps4)",
                       "eps3": txt(eps3), "p0": txt(p0e), "delta_Q": txt(deltaQ)},
            "published_phi": {"K7_operator": K7_pub,
                              "K7_operator_residual": "unprojected, with the stored pressures",
                              "K7_trace": fine["K7_trace_quadrant"],
                              "K7_scalar_form_sqrt_g_lambda_max_G_r": K7_scalar_pub,
                              "a": float(pub["a"]), "b": float(pub["b"]), "feasible": pub["feasible"],
                              "relative_residuals": rel_res,
                              "K7_after_optimal_pressure_full_basis": struct["K7_op_after_pressure_fit"],
                              "K7_swirl_lower_bound": struct["K7_op_swirl_lower_bound"],
                              "K7_leray_projected": leray,
                              "residual_trace_by_radius": struct["residual_trace_by_radius"]},
            "refreshed_phi_target": {"K7": txt(K7_target), "K7_form": "operator (see v_labels.K7)",
                                     "K7_max_for_closure": K7_max,
                                     "a": txt(tgt["a"]), "a_float": float(tgt["a"]),
                                     "b": txt(tgt["b"]), "b_float": float(tgt["b"]),
                                     "r0": txt(tgt["r0"]), "r0_float": float(tgt["r0"]),
                                     "r1": txt(tgt["r1"]), "r1_float": float(tgt["r1"]),
                                     "a_decimal_lower": txt(a_dec), "b_decimal_lower": txt(b_dec),
                                     "decimal_values_pass_hbudget_and_hgradient": bool(dec_ok),
                                     "decimal_values_hold_with_vector_form_eps4": bool(vec_ok),
                                     "a_with_vector_form_eps4": float(a_vec),
                                     "b_with_vector_form_eps4": float(b_vec),
                                     "hbudget_slack": float(tgt["hbudget_slack"]),
                                     "hgradient_slack": float(tgt["hgradient_slack"]),
                                     "closure_ratio_a2_over_4epsM3": tgt["closure_ratio_a2_over_4epsM3"],
                                     "lambda_max_G_r_in_scalar_form_for_target": float(gr_target),
                                     "lambda_max_G_r_in_scalar_form_for_closure": gr_max,
                                     "basis_floor_relative": {
                                         "angular_tail_beyond_150_modes_max":
                                             max(spec["angular_tail_fraction_beyond_150_modes"]),
                                         "radial_tail_beyond_300_modes_max":
                                             max(spec["radial_tail_fraction_beyond_300_modes"])}},
            "componentwise_A_fallback": {
                "A": txt(A_comp), "A_float": A_comp_float, "M3": txt(M3_comp),
                "r0": txt(comp["r0"]), "r1": txt(comp["r1"]),
                "decimal_values_pass_hbudget_and_hgradient": bool(comp_ok),
                "A_max_at_target_r0": float(A_max_at_r0),
                "meaning": ("A from norm_l2MatrixTransport_le, sqrt(sum_j sum_ki |D_j,ki|_inf^2); with it the "
                            "radii grow to r0, r1 here and the decimal a, b still pass")},
        },
        "ii_shifted_compensation": {
            "lambda_min_Q": qmin["refined_min_lambda_min"], "argmin_rho_theta": qmin["mesh_argmin"],
            "negative_set_rho_range": qmin["negative_set_rho_range"],
            "lambda_min_distribution": qmin["lambda_min_distribution"],
            "delta_Q": txt(deltaQ),
            "cell_error_budget": float(deltaQ) + qmin["refined_min_lambda_min"],
            "second_derivative_global": qmin["second_derivative_global"],
            "even": {"K5": txt(K5), "K6": txt(K6e), "K6_float": se["K6_exact"], "eps4": txt(eps4e),
                     "eps4_float": se["eps4_op"], "eps4_vector_form": txt(eps4e_vec),
                     "eps4_vector_form_float": se["eps4_vec"],
                     "eps3": txt(eps3), "eps3_float": be["eps3_unshifted"], "cross_term": cross,
                     "M1": txt(M1e), "M2": txt(M2e), "K6_unshifted": be["shifts"][0]["K6_exact"],
                     "pencil_eigenvalues_19_20": be["pencil_top"][18:20]},
            "odd": {"K5": txt(K5), "K6": txt(K6o), "K6_float": so["K6_exact"], "eps4": txt(eps4o),
                    "eps4_float": so["eps4_op"], "eps4_vector_form": txt(eps4o_vec),
                    "eps4_vector_form_float": so["eps4_vec"],
                    "eps3": txt(eps3), "eps3_float": bo["eps3_unshifted"], "cross_term": cross,
                    "M1": txt(M1o), "M2": txt(M2o), "K6_unshifted": bo["shifts"][0]["K6_exact"],
                    "pencil_eigenvalues_24_25": bo["pencil_top"][23:25]},
            "margin_loss_from_shift": {
                "a": float(eta2) * m1_loss(be, se),
                "a_odd": float(eta2) * m1_loss(bo, so),
                "b_even": m1_loss(be, se), "b_odd": m1_loss(bo, so),
                "b_even_with_paper_denominator": m1_loss(be, se, paper=True)},
            "options_even": opts(be), "options_odd": opts(bo),
        },
        "iii_finite_rank_maps": {
            "GU_L2_to_L2": fine["finite_rank_map_norm"], "GU_loose_sqrt_g_gphi":
                math.sqrt(np.linalg.eigvalsh(Gq_e)[-1] * fine["G_phi_lmax_quadrant"]),
            "Gv_L2_to_L2": odd["map_norm_Gv"], "Gv_loose_sqrt_g_gphi": odd["loose_sqrt_gq_gphi"],
            "U2_L2": "|U2| <= GU |U1|",
            "GU_inf": txt(GUinf), "GU_inf_float": pw["GU_inf_quadrant"] / SQRT4PI,
            "GU_grad_frobenius": txt(GUgrad), "GU_grad_float": pw["GU_grad_frobenius_quadrant"] / SQRT4PI,
            "GU_inf_loose": txt(GUinf_loose), "GU_grad_loose": txt(GUgrad_loose),
            "sup_grad_phi_op_quadrant": pw["sup_grad_op"],
        },
        "iv_determinant_route": {
            "one_minus_theta": txt(one_m_theta), "one_minus_theta_float": float(one_m_theta),
            "one_minus_theta_with_vector_form_eps4": float(1 - M1o_vec),
            "c": txt(c), "a_odd": float(a_o),
            "r0": txt(r0), "r1": txt(r1),
            "eps_options": det,
            "delta_and_tG": "not computable without the odd mu = 0 solves of FiniteRank/finite-rank-fields.py",
            "eigenpair_route": prop2,
        },
        "loose_bounds": {"A_l1_coefficient_bound": A_l1, "A_max_admissible": A_max_loose,
                         "sup_phi_l1_coefficient_bound": val_l1},
    }
    tG_heur = efc["tG_heuristic_abs_1_plus_P0_over_lambda"]
    route["iv_determinant_route"]["tG_heuristic_lower_estimate"] = {
        "value": tG_heur, "captured_fraction_of_published_eigenfunction": efc["captured_fraction"],
        "P0_over_norm_sq": efc["captured_P0_over_v2"], "Qvv_over_norm_sq": efc["Qvv_over_v2"],
        "meaning": ("I + Phi l is about L^{-1}(L + l*l); on the eigenfunction of L with eigenvalue "
                    "lambda = -0.1131 it scales that direction by about 1 + |l v|^2 / lambda, so t_G is "
                    "at least about this value (non-normality and the off-diagonal components are ignored)")}
    route["v_labels"] = {
        "eps": {"label": "tight",
                "method": "exact tensor rule 607 x 613 on the trigonometric residual (residual_energy)",
                "slack": "closure ratio a^2/(4 eps M3) = %.2f" % tgt["closure_ratio_a2_over_4epsM3"]},
        "eta1": {"label": "tight", "method": "two-level mesh with 3x3 Sylvester vertices (fluid_compensation)",
                 "slack": "float margin 0.0089 (float64 minima -0.1901 inside B32, -0.1724 outside)"},
        "lambda_Q": {"label": "tight", "method": "vertex mesh (Profile.CompensationMaximum)",
                     "slack": "4.5 - 4.4695 = 0.0305"},
        "delta_Q": {"label": "tight",
                    "method": "same vertex pipeline as Profile.CompensationMaximum, cell error <= %.3g" %
                    (float(deltaQ) + qmin["refined_min_lambda_min"]),
                    "slack": "lambda_min(Q) >= %.6g" % qmin["refined_min_lambda_min"]},
        "K5": {"label": "exact", "method": "Bessel-zero completeness at alpha = 100 "
                        "(PDE.Fluid.Stokes.Ball.TailBound, Ball.RootEnclosures)"},
        "K6, eps3, p0": {"label": "exact", "method": "finite matrices on the 1257 / 1260 ball modes "
                         "(Ball.EvenCaptureCertificate, Ball.OddCaptureCertificate), LDL^T with margin 3e-4 on K6"},
        "eps4": {"label": "exact",
                 "form": ("operator form sqrt(lambda_max(G_E^(-1/2) Lambda^-1 R^T B^-1 R Lambda^-1 G_E^(-1/2))) "
                          "for the residuals R = A_delta C - B C Lambda of the shifted pencil"),
                 "method": ("Ball.EvenCaptureCertificate and Ball.OddCaptureCertificate state it as the Loewner "
                            "bound "
                            "Lambda^-1 R^T B^-1 R Lambda^-1 <= eps4^2 G_E and certify it by an LDL^T of the "
                            "19 x 19 (24 x 24) difference "
                            "(CAS.Numerics.ldltCheck); the angle bound of Lemma 2 follows from it for every "
                            "coefficient vector"),
                 "vector_form": ("the vector form |G_E^(-1/2) Lambda^-1 (|r_j|_E)_j| is %.5f (even) and %.5f "
                                 "(odd) at "
                                 "delta_Q = %s, above the operator targets; a certificate in that form needs %s and "
                                 "%s, with which b = %.6f still exceeds %s and 1 - theta = %.6f") % (
                     se["eps4_vec"], so["eps4_vec"], txt(deltaQ), txt(eps4e_vec), txt(eps4o_vec), float(b_vec),
                     txt(b_dec), float(1 - M1o_vec))},
        "g": {"label": "exact", "method": "19 x 19 Gram of Q psi_j / lambda_j by ball quadrature"},
        "K7": {"label": "tight",
               "form": ("operator (product-norm) form sqrt(lambda_max(G_q^(1/2) G_r G_q^(1/2))) of the map "
                        "f -> sum_j <f, q_j> r_j, with G_r the 19 x 19 residual Gram"),
               "method": ("exact rules on the refreshed residuals (even_residual_gram); even_residual_gram "
                          "certifies the entries of G_r and PDE.Analysis.Matrix.productNorm_le applies "
                          "with the certified G_q. A scalar bound "
                          "lambda_max(G_r) <= gr gives only K7 <= sqrt(g gr), which is %.4f on the published "
                          "residuals (%.1f times the operator form); in that form the even fields need "
                          "lambda_max(G_r) <= %.3g for the target and %.3g for closure") % (
                   K7_scalar_pub, K7_scalar_pub / K7_pub, float(gr_target), gr_max),
               "slack": "needs K7 <= %.4f; target 0.004" % K7_max},
        "A": {"label": "tight", "form": "A^2 >= sum_j (ess sup_x |grad phi_j(x)|_op)^2",
              "method": ("mesh sup of |grad phi_j| in operator norm with cell error, then "
                         "ContinuousLinearMap.norm_l2MatrixTransport_le_of_ae_sum_sq_le, which bounds "
                         "|l2MatrixTransport D| by M when sum_k (sum_i D_ki(x) v_i)^2 <= M^2 |v|^2 for almost "
                         "every x"),
              "componentwise_fallback": (
                  "norm_l2MatrixTransport_le gives sqrt(sum_ki |D_ki|_inf^2), at least the sup of the pointwise "
                  "Frobenius norm (%.4f) and %.4f here; hbudget at r0 = %s allows A <= %.4f, so this form needs "
                  "A = %s with r0 = %s and r1 = %s, which pass hbudget and hgradient") % (
                  pw["A_frobenius_quadrant"] / SQRT4PI, pw["A_source_form_quadrant"] / SQRT4PI, txt(r0),
                  float(A_max_at_r0), txt(A_comp), txt(comp["r0"]), txt(comp["r1"])),
              "reason": "coefficient (l1) bound %.1f against admissible %.2f" % (A_l1, A_max_loose)},
        "I": {"label": "tight", "method": "exact tensor rule on the products phi_i . grad phi_j",
              "reason": "the Hoelder bound sqrt(tr G_phi) A = %.2f exceeds the admissible %.2f" % (
                  math.sqrt(fine["G_phi_trace_quadrant"]) * float(A),
                  (float(tgt["a"]) ** 2 / (4 * float(eps)) - float(sg * A)) / float(g))},
        "GU": {"label": "exact", "method": "19 x 19 product norm lambda_max(G_q^(1/2) G_phi G_q^(1/2)) "
                         "(PDE.Analysis.Matrix.productNorm_le)"},
        "GU_inf, GU_grad": {"label": "tight recommended",
                            "reason": "loose values (sqrt(g) times the l2 sum of sup norms) are admissible "
                                      "only if t_G <= %.1f (Ladyzhenskaya constant 3^(-3/4)) or %.1f "
                                      "(Talenti constant)"
                                      % (det[f"{CL_L4}; loose pointwise maps"]["tG_max_for_delta_0"],
                                         det[f"{CL_TALENTI}; loose pointwise maps"]["tG_max_for_delta_0"])},
        "one_minus_theta, c": {"label": "exact", "method": "odd capture constants (Ball.OddCapture)"},
    }
    route["vi_verdict"] = {
        "route": "A",
        "candidate": "published U-bar, Q, psi-bar, lambda-bar (eig.mat) and Bessel data",
        "conditions": [
            "the 19 even fields are solved again on route A by FiniteRank/finite-rank-fields.py, to "
            "K7 <= 0.004 (the 300 x 150 basis represents Q psi_j to 7e-5) against the closure bound %.4f; the "
            "stored fields phi^U have relative residuals 0.5-1.2 percent, K7 = %.4f in operator form for the "
            "residual with the stored pressures and %.4f with the best pressure in the 300 x 150 basis, and "
            "the Leray-projected residual has K7 in [%.7f, %.7f] (solenoidal projection and pressure fit in "
            "%d x %d bases)" % (
                K7_max, K7_pub, struct["K7_op_after_pressure_fit"], lower, upper, largest_basis[0],
                largest_basis[1]),
            "Profile/FiniteRank/StoredEvenFields holds the even fields solved on route A",
            "K7 and eps4 are operator (product-norm) forms: even_residual_gram certifies the entries of G_r, "
            "Ball.EvenCaptureCertificate and Ball.OddCaptureCertificate certify Loewner bounds, all through "
            "CAS.Numerics.ldltCheck; the vector-form eps4 targets %s and %s also keep "
            "b >= %s" % (txt(eps4e_vec), txt(eps4o_vec), txt(b_dec)),
            "A = %s uses the pointwise operator norm of grad phi_j through "
            "norm_l2MatrixTransport_le_of_ae_sum_sq_le; with the componentwise bound of "
            "norm_l2MatrixTransport_le, A = %s and r0 = %s, r1 = %s" % (
                txt(A), txt(A_comp), txt(comp["r0"]), txt(comp["r1"])),
            "the determinant route closes if t_G <= %.1f (Ladyzhenskaya constant 3^(-3/4), tight pointwise maps) "
            "and the "
            "residual delta of the odd solves is small; the heuristic lower estimate of t_G is %.1f" % (
                det_main["tG_max_for_delta_0"], tG_heur),
            "the refined candidate (RefinedProfile) is needed only if the odd solves of "
            "FiniteRank/finite-rank-fields.py find t_G above about %.0f; Talenti's constant "
            "would raise the threshold only to about %.0f, so no Talenti package is needed" % (
                det_main["tG_max_for_delta_0.01"],
                det[f"{CL_TALENTI}; tight pointwise maps"]["tG_max_for_delta_0.01"]),
        ],
    }
    route["recommendation_shifted_capture"] = (
        "State the shifted corollary with the published compensation on the left: if Q_d = Q + delta 1_{B32} I "
        "is positive semidefinite, K5, K6 and eps4 are the capture constants of Q_d (K6 on the Q_d-orthogonal "
        "complement of span(psi_j), eps4 the operator-form angle bound of the pencil (A + delta M, B), that is "
        "Lambda^-1 R^T B^-1 R Lambda^-1 <= eps4^2 G_E) and G_Q >= (1 - eps3) Lambda, then "
        "<Q f, f> - sum_j <f, Q psi_j>^2 / lambda_j <= M1 |grad f|^2 + (eta2 M1 + eps3 p0 / (1 - eps3)) |f|^2 "
        "with M1 = K5 + K6 / (1 - eps4^2). No cross-term certificate and no delta term are needed: for g in "
        "span(psi_j), <Q_d f, g>^2 / <Q_d g, g> <= <Q f, g>^2 / <Q g, g> + delta <f, g>^2 / |g|^2, so the "
        "Q_d-projection norm is at most the published quadratic divided by (1 - eps3) plus delta |Pi f|^2, and "
        "delta |Pi f|^2 <= delta |f|^2_{L2(B32)} cancels against <Q f, f> = <Q_d f, f> - delta |f|^2_{L2(B32)}. "
        "The denominator is (1 - eps4^2), by the bound |f^E|^2 >= (1 - eps4^2)|f_sm|^2 for a "
        "decomposition along two subspaces at angle with cosine eps4.")
    route["published_constants"] = {
        "measure_factors": ("the source pairing (22 times the quadrant integral in (beta, theta)) is the "
                            "Euclidean pairing divided by 4 pi 22^2; eig.mat uses 32^3 times unit-ball "
                            "integrals, the Euclidean pairing divided by 4 pi; so Grams that pair the ball "
                            "eigenvectors with (beta, theta) integrals change by 484 = 22^2 and norms by 22"),
        "GQ2_frobenius": {"eigenproblem_measure": float(np.linalg.norm(Gq_e)),
                          "source_measure": float(np.linalg.norm(Gq_e)) / cf.QUADRANT_FROM_CODE,
                          "notebook_interval": [0.0241888, 0.0243409], "paper": 0.025},
        "K7_trace": {"eigenproblem_measure": fine["K7_trace_quadrant"],
                     "source_measure": fine["notebook_K7_from_trace"],
                     "notebook_interval": [0.0, 0.00118812], "paper_bound": 0.0012},
        "sqrt_sum_phi_sq": {"eigenproblem_measure": math.sqrt(fine["G_phi_trace_quadrant"]),
                            "source_measure": res["phi_norm_code_notebook_reading"], "paper": 0.36},
    }
    route["sign_convention"] = ("the stored phi^U satisfy L phi = -(Q psi) + err in the coercive sign "
                                "L = -1/2 - x.grad/2 - Laplacian + U.grad + .grad U + grad pressure; the stored "
                                "field is -phi-bar_j for the finite-rank field phi-bar_j of the profile correction, "
                                "and the residual Gram does not depend on this sign")
    route_path.write_text(json.dumps(route, indent=1, default=str))
    print(json.dumps({"published": {k: (float(v) if isinstance(v, Fr) else v) for k, v in pub.items()},
                      "target": {k: (float(v) if isinstance(v, Fr) else v) for k, v in tgt.items()},
                      "componentwise": {k: (float(v) if isinstance(v, Fr) else v) for k, v in comp.items()},
                      "K7_max": K7_max, "M1e": float(M1e), "M2e": float(M2e), "M1o": float(M1o),
                      "M3": float(M3), "A": float(A), "I": float(I), "g": float(g),
                      "A_l1": A_l1, "A_max_loose": A_max_loose, "c": float(c),
                      "one_minus_theta": float(one_m_theta), "leray_bracket": [lower, upper],
                      "decimals": [txt(a_dec), txt(b_dec), dec_ok, vec_ok, comp_ok]}, indent=1))
    for k, v in det.items():
        print(k, v)
    print(prop2)


if __name__ == "__main__":
    main()
