#!/usr/bin/env python3
"""Freeze the Hou-Wang-Yang candidate and every numerical certificate parameter.

The frozen candidate is the refined candidate with 1200 radial and 150 angular modes (the words of
RefinedProfile/Data, decoded by Profile/RefinedData), the ball eigenpairs are those of
BallEigenpairs/results/eig-besselbasis.mat (19 even and 25 odd captured modes) and the closure
constants are those of BallEigenpairs/closure/route-refined.json, written by closure-route.py
through closure-rerun.py on the closure chain of these eigenpairs with the residual bound of the
refined candidate (--eps). This script

1. checks the pinned source files (Spectral/source-data.json), the published candidate words
   (hex and rational digests, and every word bit for bit against UP.mat) and the refined
   candidate words (hex and rational digests of RefinedProfile/Data/provenance.json);
2. recomputes, in exact rational arithmetic, every derived constant of the route file from its
   inputs (K5, M1, M2, M3, 1 - theta, the decimal a and b, the radii, eps_det) and checks hbudget,
   hgradient, the odd capture weight c and the determinant window;
3. records the frozen interface values (the ones a certificate package proves and another
   consumes), the method parameters (quadrature sizes, meshes, tables, margins) and the closure of
   the published candidate with the same eigenpairs (inactive) in frozen.json;
4. checks that every rational of the Lean module Profile/FrozenParameters.lean equals the value
   recorded here under the same name.

The angle bounds eps4 are frozen at the norm form |w| / sqrt(lambda_min(G_E))
(results/eps4-forms.json of the closure chain), which bounds the Loewner form as well, so M1, M2,
1 - theta and c hold for either certificate form. The L4 constant of the determinant route is the
constant C_L = 3^(-3/4) of l4_ladyzhenskaya_gradient, used through its rational upper bound
4387/10000 as in closure-route.py.
The determinant window is frozen at delta <= 1/100 and t_G <= 1200, above the float64 values of
the odd solves on the frozen candidate (RefinedProfile/results/route-targets.json).

On the tracked data the checks cover the 48 pinned source files, the 180,150 published words (bit
for bit against UP.mat), the 720,150 refined words and the 41 rationals of FrozenParameters. The
published candidate with the same eigenpairs (eps_U = 1/20000) would give the t_G limit 54.3 at
delta = 1/100, far below the t_G of the odd solves, which is why the certificates use the refined
candidate. route-refined.json comes from the closure chain (stages overlay and
solve-even of BallEigenpairs/closure-rerun.py in WORK) and the route stage, run from
NavierStokes/Nonuniqueness/Computation as

    python3 -I BallEigenpairs/closure-rerun.py --data DATA --work WORK \\
        --out BallEigenpairs/closure --stage route --eps 1.276793506099686e-6:7/5000000 \\
        --candidate "refined U-bar (1200 x 150, Computation/RefinedProfile/Data)" \\
        --route route-refined.json

Usage:
    freeze-parameters.py --data DATA [--write] [--rerun RERUN_DIR]

DATA is the data folder of the source repository. Without --write the script recomputes
frozen.json and exits 1 if it differs from the committed file. --rerun compares a rerun of the
closure chain (results/ and route-refined.json written by closure-rerun.py) with the committed
files, ignoring time_s fields.
"""

import argparse
import ast
import hashlib
import json
import math
import re
import sys
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np
from scipy.io import loadmat

HERE = Path(__file__).resolve().parent
# outputs of the closure chain (closure-rerun.py --stage chain, in closure-route.py's run
# order, with eps4-forms.py; compensation-qmin.json is copied from BallEigenpairs/closure/results)
CHAIN_OUTPUTS = ("validate-fields.json", "phi-residual-conv.json", "phi-residual-structure.json",
                 "projected-residual.json", "ball-capture-even.json", "ball-capture-odd.json",
                 "compensation-qmin.json", "pointwise-bounds.json", "odd-phi-gram.json",
                 "rhs-spectrum.json", "eigenfunction-capture.json", "eps4-forms.json",
                 "G_q_even.npy", "G_q_odd.npy")
# rational upper bound of the L4 constant 3^(-3/4) of l4_ladyzhenskaya_gradient (27 C^4 >= 1), as in
# closure-route.py
CL_L4 = Fr(4387, 10000)
sys.path.insert(0, str(HERE))
import closure_fields as cf  # noqa: E402

HWY = HERE.parents[1]
ROOT = HWY.parents[1]
REL = lambda p: str(Path(p).resolve().relative_to(ROOT))  # noqa: E731
LEAN_MODULE = HWY / "Profile/FrozenParameters.lean"
LEAN_NAMESPACE = "NavierStokes.Nonuniqueness.Frozen"
FROZEN = HERE / "frozen.json"
EIGENPAIRS = HWY / "Computation/BallEigenpairs"
ROUTE = EIGENPAIRS / "closure/route-refined.json"
PUBLISHED_ROUTE = EIGENPAIRS / "closure/route.json"
RESULTS = EIGENPAIRS / "closure/results"
EIG = EIGENPAIRS / "results/eig-besselbasis.mat"
REFINED = HWY / "Computation/RefinedProfile"
# frozen candidate: modes, scale and the counts of captured ball modes
M, L, SCALE = 1200, 150, 22
CAPTURED_EVEN, CAPTURED_ODD = 19, 25
# determinant window: delta <= 1/100 and t_G <= 1200
DELTA_MAX, TG_MAX = Fr(1, 100), Fr(1200)
# the residual target keeps at least 20 percent energy margin over the measured residual
ENERGY_MARGIN_MIN = 1.2

# Compensation minima (refine-profile.py --stage compensation, 3001 x 1501 mesh in (beta, theta)):
# lambda_min of Q + sym grad U inside r <= 32 and of sym grad U outside, for both candidates.
COMPENSATION = REFINED / "results/compensation-1200x150.json"


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def txt(q):
    q = Fr(q)
    return f"{q.numerator}/{q.denominator}"


def up(x, digits=3):
    """Smallest decimal rational with `digits` significant digits that is >= x (closure-route.py)."""
    if x <= 0:
        return Fr(0)
    e = math.floor(math.log10(x)) - digits + 1
    q = Fr(10) ** e if e >= 0 else Fr(1, 10 ** (-e))
    return q * math.ceil(Fr(x) / q)


def decode_word(word):
    exponent = (word >> 52) & 2047
    fraction = word & ((1 << 52) - 1)
    if exponent == 2047:
        raise ValueError("nonfinite word")
    if exponent == 0:
        magnitude = Fr(fraction, 1 << 1074)
    elif exponent >= 1075:
        magnitude = Fr(((1 << 52) + fraction) << (exponent - 1075))
    else:
        magnitude = Fr((1 << 52) + fraction, 1 << (1075 - exponent))
    return -magnitude if (word >> 63) & 1 else magnitude


def strip_time(obj):
    if isinstance(obj, dict):
        return {k: strip_time(v) for k, v in obj.items() if k != "time_s"}
    if isinstance(obj, list):
        return [strip_time(v) for v in obj]
    return obj


# ---------------------------------------------------------------- sources and words

def check_sources(data):
    pinned = json.loads((HWY / "Computation/Spectral/source-data.json").read_text())["source_sha256"]
    bad = [name for name, h in pinned.items() if sha256(data / name) != h]
    if bad:
        raise SystemExit(f"pinned source files differ: {bad}")
    main = ("UP.mat", "approx_Q.mat", "eig.mat", "bessel_zeros.mat", "up_eig.mat")
    return {"repository": "https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness",
            "commit": cf.SOURCE_COMMIT,
            "sha256": {name: pinned[name] for name in main},
            "phi_files_checked": sum(1 for n in pinned if n.startswith("phi_")),
            "pinned_list": REL(HWY / "Computation/Spectral/source-data.json")}


def rational_digest(words):
    digest = hashlib.sha256()
    for w in words:
        q = decode_word(w)
        digest.update(f"{q.numerator}/{q.denominator}\n".encode())
    return digest.hexdigest()


def check_published_words(data):
    prov_path = HWY / "Profile/Data/provenance.json"
    prov = json.loads(prov_path.read_text())
    if prov["sourceSHA256"] != sha256(data / "UP.mat"):
        raise SystemExit("UP.mat is not the pinned source")
    mat = loadmat(data / "UP.mat")
    if float(mat["scl_fac"][0, 0]) != 22:
        raise SystemExit("unexpected scale")
    files = []
    for name, rec in prov["arrays"].items():
        path = HWY / f"Profile/Data/{name}.hex"
        text = path.read_text()
        if len(text) % 16 or len(text) // 16 != rec["words"]:
            raise SystemExit(f"{name}: word count")
        if sha256(path) != rec["hexSHA256"]:
            raise SystemExit(f"{name}: hex digest")
        words = [int(text[16 * k:16 * k + 16], 16) for k in range(rec["words"])]
        source = np.ascontiguousarray(np.asarray(mat[name], dtype="<f8"))
        if list(source.shape) != rec["shape"]:
            raise SystemExit(f"{name}: shape")
        if not np.array_equal(source.reshape(-1).view("<u8"), np.array(words, dtype=np.uint64)):
            raise SystemExit(f"{name}: words differ from UP.mat")
        if rational_digest(words) != rec["rationalSHA256"]:
            raise SystemExit(f"{name}: rational digest")
        files.append({"array": name, "file": REL(path), "shape": rec["shape"], "words": rec["words"],
                      "hexSHA256": rec["hexSHA256"], "rationalSHA256": rec["rationalSHA256"],
                      "checked": "hex and rational digests; every word equals the UP.mat entry"})
    return files, REL(prov_path)


def check_refined_words(data):
    """The refined words: shapes, finiteness and the hex and rational digests of their provenance,
    which records the published source they were computed from."""
    prov_path = REFINED / "Data/provenance.json"
    prov = json.loads(prov_path.read_text())
    if prov["derivedFrom"]["sha256"] != sha256(data / "UP.mat") or prov["scale"] != SCALE:
        raise SystemExit("refined provenance: source or scale")
    shapes = {"u1": [M, L], "u2": [M + 1, L], "u3": [M, L], "p": [M, L]}
    files = []
    for name, rec in prov["arrays"].items():
        path = REFINED / f"Data/{name}.hex"
        text = path.read_text()
        if rec["shape"] != shapes[name] or len(text) != 16 * rec["words"] or \
                rec["words"] != rec["shape"][0] * rec["shape"][1]:
            raise SystemExit(f"refined {name}: shape or word count")
        if sha256(path) != rec["hexSHA256"]:
            raise SystemExit(f"refined {name}: hex digest")
        words = [int(text[16 * k:16 * k + 16], 16) for k in range(rec["words"])]
        if rational_digest(words) != rec["rationalSHA256"]:
            raise SystemExit(f"refined {name}: rational digest")
        files.append({"array": name, "file": REL(path), "shape": rec["shape"], "words": rec["words"],
                      "hexSHA256": rec["hexSHA256"], "rationalSHA256": rec["rationalSHA256"],
                      "checked": "hex and rational digests; every word finite"})
    return files, REL(prov_path), prov


def data_digests(folder, pattern):
    return {REL(p): sha256(p) for p in sorted(folder.glob(pattern))}


# ---------------------------------------------------------------- parameters

def eps_det_parts(r0, r1, c, gui, gug):
    """U1 and U2 shares of the determinant-route eps (closure-route.py's eps_det, C_L = 4387/10000)."""
    CL = float(CL_L4)
    kap = 0.25 ** 0.25 * 0.75 ** 0.75 * float(c) ** -0.25
    u1 = math.sqrt(CL) * float(r0) ** 0.25 * float(r1) ** 0.75 * math.sqrt(CL * kap) + CL * kap * float(r1)
    u2 = float(gui) * float(r0) / math.sqrt(float(c)) + float(gug) * float(r0) / float(c)
    return u1, u2


def parameters(refined_prov):
    route = json.loads(ROUTE.read_text())
    com = route["i_profile_closure"]["common"]
    tgt = route["i_profile_closure"]["refreshed_phi_target"]
    shift = route["ii_shifted_compensation"]
    det = route["iv_determinant_route"]
    maps = route["iii_finite_rank_maps"]
    F = lambda s: Fr(s)  # noqa: E731

    eta1, eta2, lamQ = Fr(199, 1000), Fr(1, 200), Fr(9, 2)
    ball_radius, cut = Fr(32), Fr(100)
    deltaQ = F(com["delta_Q"])
    k5 = (lamQ + deltaQ) / (eta2 + cut ** 2 / ball_radius ** 2)
    assert k5 == F(com["K5"]) == F(shift["even"]["K5"]) == F(shift["odd"]["K5"])
    eps3 = F(com["eps3"])
    k6e, k6o = F(shift["even"]["K6"]), F(shift["odd"]["K6"])
    e4e_op, e4o_op = F(shift["even"]["eps4"]), F(shift["odd"]["eps4"])
    e4e, e4o = F(shift["even"]["eps4_vector_form"]), F(shift["odd"]["eps4_vector_form"])
    p0e = F(com["p0"])
    # p0 of the odd sector, by closure-route.py's rule; checked through the route file's M2 (odd)
    eig = cf.load_eig(str(EIG))
    lam_e, lam_o = eig["even"][0], eig["odd"][0]
    assert (len(lam_e), len(lam_o)) == (CAPTURED_EVEN, CAPTURED_ODD)
    assert route["rerun"]["odd_count"] == CAPTURED_ODD
    Gq_e, Gq_o = np.load(RESULTS / "G_q_even.npy"), np.load(RESULTS / "G_q_odd.npy")
    gq_e, gq_o = float(np.linalg.eigvalsh(Gq_e)[-1]), float(np.linalg.eigvalsh(Gq_o)[-1])
    p0o = up(float(lam_o.max()) * gq_o * 1.01, 3)
    # odd Gram target by the rule of g (closure-route.py), and decimal upper bounds of the largest
    # eigenvalues (exact binary64 values); p0 >= mu_max g in both sectors
    g_odd = up(gq_o * 1.001, 3)
    mu_e, mu_o = Fr(float(lam_e.max())), Fr(float(lam_o.max()))
    mu_e_up, mu_o_up = up(float(lam_e.max()), 5), up(float(lam_o.max()), 5)
    assert mu_e <= mu_e_up and mu_o <= mu_o_up
    # eps4 forms at delta_Q (eps4-forms.py)
    e4f = json.loads((RESULTS / "eps4-forms.json").read_text())
    assert e4f["delta_Q"] == float(F(com["delta_Q"]))
    for par in ("even", "odd"):
        assert abs(e4f[par]["loewner"] - shift[par]["eps4_float"]) < 1e-12

    def capture(k6, e4, p0):
        m1 = k5 + k6 / (1 - e4 ** 2)
        return m1, eta2 * m1 + eps3 * p0 / (1 - eps3)

    # the route file's own values (operator-form eps4) are reproduced exactly
    m1e_op, m2e_op = capture(k6e, e4e_op, p0e)
    m1o_op, m2o_op = capture(k6o, e4o_op, p0o)
    assert (m1e_op, m2e_op) == (F(com["M1"]), F(com["M2"]))
    assert (m1o_op, m2o_op) == (F(shift["odd"]["M1"]), F(shift["odd"]["M2"]))
    assert 1 - m1o_op == F(det["one_minus_theta"])
    # frozen values: eps4 at the norm-form bounds, valid for both forms
    assert e4e_op <= e4e and e4o_op <= e4o
    assert up(e4f["even"]["norm_form"] * 1.05, 3) == e4e and up(e4f["odd"]["norm_form"] * 1.05, 3) == e4o
    m1e, m2e = capture(k6e, e4e, p0e)
    m1o, m2o = capture(k6o, e4o, p0o)

    # residual bound of the refined candidate: the route file's eps is the --eps of closure-rerun.py
    eps = F(com["eps"])
    eps_measured = float(refined_prov["float64Evaluation"]["eps_U_euclidean"])
    assert com.get("eps_source") == "--eps" and com["eps_float"] == eps_measured
    energy_margin = float(eps) ** 2 / eps_measured ** 2
    g, sg = F(com["g"]), F(com["sqrt_g_upper"])
    A, I = F(com["A"]), F(com["I"])
    m3 = sg * A + g * I
    assert m3 == F(com["M3"]) and g <= sg ** 2
    k7 = F(tgt["K7"])
    a, b = F(tgt["a_decimal_lower"]), F(tgt["b_decimal_lower"])
    r0, r1 = F(tgt["r0"]), F(tgt["r1"])
    a_exact, b_exact = Fr(1, 4) - eta1 - m2e - k7, 1 - m1e
    checks = {
        "a <= 1/4 - eta1 - M2 - K7 (even)": a <= a_exact,
        "b <= 1 - M1 (even)": b <= b_exact,
        "g <= sqrt_g^2": g <= sg ** 2,
        "hbudget: eps + (sqrt_g A + g I) r0^2 <= a r0": eps + m3 * r0 ** 2 <= a * r0,
        "hgradient: a r0^2 <= 4 b r1^2": a * r0 ** 2 <= 4 * b * r1 ** 2,
        "eps4^2 < 1 (even, odd)": e4e ** 2 < 1 and e4o ** 2 < 1,
        "0 <= eps3 < 1": 0 <= eps3 < 1,
        "p0 >= mu_max g (even, exact mu_max)": mu_e * g <= p0e,
        "p0 >= mu_max g (odd, exact mu_max)": mu_o * g_odd <= p0o,
        "p0 >= mu_max g (even, decimal mu_max)": mu_e_up * g <= p0e,
        "p0 >= mu_max g (odd, decimal mu_max)": mu_o_up * g_odd <= p0o,
        "g_odd >= lambda_max(G_q odd) (float)": float(g_odd) >= gq_o,
        "eps_U^2 >= 1.2 |E^U|^2 (float, measured residual of the refined candidate)":
            energy_margin >= ENERGY_MARGIN_MIN,
    }
    one_m_theta = 1 - m1o
    a_odd = Fr(1, 4) - eta1 - m2o
    c = F(det["c"])
    eps_det = F(det["eps_options"][next(k for k in det["eps_options"]
                                        if k.startswith("Ladyzhenskaya constant") and "tight" in k)]["eps"])
    checks["(1 - theta) c <= 1/4 - eta1 - M2 (odd)"] = one_m_theta * c <= a_odd
    delta_max, tG_max = DELTA_MAX, TG_MAX
    beta_margin = one_m_theta - delta_max - eps_det * tG_max
    checks[f"1 - theta - {txt(delta_max)} - eps_det * {tG_max} > 0"] = beta_margin > 0
    # float64 t_G (crude L2 dual bound) and delta of the odd solves (RefinedProfile route targets)
    odd_solves = next(o for o in json.loads((REFINED / "results/route-targets.json").read_text())
                      ["inputs"]["odd_captures"] if o["odd_modes"] == CAPTURED_ODD)
    assert Fr(odd_solves["c"]) == c and abs(float(odd_solves["one_minus_theta"]) - float(one_m_theta)) < 1e-15
    tg_float, delta_float = odd_solves["tG_upper"], odd_solves["delta"]
    beta_float = float(one_m_theta) - delta_float - float(eps_det) * tg_float
    checks["t_G <= tG_max and delta <= delta_max for the odd solves (float)"] = \
        tg_float <= tG_max and delta_float <= delta_max
    if not all(checks.values()):
        raise SystemExit(f"exact checks failed: {[k for k, v in checks.items() if not v]}")
    energy = eps ** 2 / SCALE ** 3
    # the hbudget slack at the frozen a and r0 is one pool shared by eps_U, K7 (through a), A and I
    # (through M3); each ceiling below holds with the other values at their frozen targets
    slack = a * r0 - eps - m3 * r0 ** 2
    a_min = (eps + m3 * r0 ** 2) / r0
    m3_max = (a * r0 - eps) / r0 ** 2
    pool = {"hbudget_slack": float(slack),
            "epsU_max": float(a * r0 - m3 * r0 ** 2),
            "M3_max": float(m3_max), "A_max": float((m3_max - g * I) / sg),
            "I_max": float((m3_max - sg * A) / g),
            "a_min_at_frozen_radii": float(a_min),
            "a_max_from_hgradient": float(4 * b * r1 ** 2 / r0 ** 2),
            "meaning": ("hbudget eps + M3 r0^2 <= a r0 at the frozen a and r0 leaves one slack shared by "
                        "eps_U, K7 (through a), A and I (through M3); each maximum holds with the other "
                        "values at their frozen targets")}
    k7_at_radii, k7_with_a = float(Fr(1, 4) - eta1 - m2e - a_min), float(k7 + a_exact - a)
    k7_ceilings = {"at_frozen_radii": k7_at_radii,
                   "with_frozen_a": k7_with_a,
                   "with_reoptimised_radii": tgt["K7_max_for_closure"],
                   "meaning": ("K7 <= %.5f at the frozen radii (a lowered to a_min); with the frozen decimal "
                               "a, K7 <= %.7f; %.4f only with re-optimised radii") % (
                       k7_at_radii, k7_with_a, tgt["K7_max_for_closure"])}

    # eps_det from r0, r1, c and the pointwise maps (closure-route.py's formula, float64)
    gui, gug = F(maps["GU_inf"]), F(maps["GU_grad_frobenius"])
    u1, u2 = eps_det_parts(r0, r1, c, gui, gug)
    assert up((u1 + u2) * 1.01, 3) == eps_det

    # finite-rank targets not given as rationals in route.json, by closure-route.py's rule
    S4 = math.sqrt(4 * math.pi)
    fine = json.loads((RESULTS / "phi-residual-conv.json").read_text())["grids"][-1]["plus_rhs"]
    pw = json.loads((RESULTS / "pointwise-bounds.json").read_text())
    GU = up(maps["GU_L2_to_L2"] * 1.05, 3)
    G_phi = up(fine["G_phi_lmax_quadrant"] / (4 * math.pi) * 1.05, 3)
    BU = up(pw["sqrt_sum_sup_value_sq"] / S4 / 0.97 * 1.05, 3)
    gr_scalar = k7 ** 2 / g

    def val(lean, q, symbol, meaning, consumers, **extra):
        rec = {"value": txt(q), "float": float(q), "symbol": symbol, "meaning": meaning,
               "consumers": consumers}
        if lean:
            rec["lean"] = f"{LEAN_NAMESPACE}.{lean}"
        rec.update(extra)
        return rec

    inter = {
        "residual": {
            "epsU": val("epsU", eps, "eps_U",
                        "bound of the Euclidean L2 norm of the stationary residual of the frozen candidate",
                        ["residual_energy", "Correction"], float_value=com["eps_float"],
                        margin=float(eps) / com["eps_float"] - 1, energy_margin=energy_margin),
            "residualEnergyBound": val("residualEnergyBound", energy, "eps_U^2 / 22^3",
                                       "target of frozenCandidate.compactifiedResidualEnergy "
                                       "(22^3 times it is the squared Euclidean norm)", ["residual_energy"],
                                       float_value=com["eps_float"] ** 2 / SCALE ** 3,
                                       float_compactified_energy=refined_prov["float64Evaluation"][
                                           "compactified_residual_energy"]),
        },
        "compensation": {
            "eta1": val("eta1", eta1, "eta_1",
                        "fluid compensation: Q + sym grad U >= -eta1 I (inside r <= 32; outside Q = 0)",
                        ["fluid_compensation", "Correction", "Ball.OddCapture"]),
            "lambdaQ": val("lambdaQ", lamQ, "lambda_Q", "lambda_max(Q) <= lambdaQ everywhere",
                           ["Profile.CompensationMaximum", "Ball.EvenCapture", "Ball.OddCapture"]),
            "deltaQ": val("deltaQ", deltaQ, "delta_Q",
                          "lambda_min(Q) >= -deltaQ everywhere; Q_delta = Q + deltaQ 1_{B32} I is PSD",
                          ["Profile.CompensationMinimum", "even_capture", "odd_capture", "Ball.EvenCapture",
                           "Ball.OddCapture", "Correction"],
                          float_lambda_min=shift["lambda_min_Q"],
                          float_argmin_rho_theta=shift["argmin_rho_theta"]),
        },
        "ball": {
            "ballRadius": val("ballRadius", ball_radius, "R", "radius of the ball of the modes",
                              ["Ball.Quadrature", "even_capture", "odd_capture", "Ball.EvenCapture",
                               "Ball.OddCapture"]),
            "eta2": val("eta2", eta2, "eta_2",
                        "ball energy norm E(u) = |grad u|^2 + eta2 |u|^2 on B(0,32) (5.12 in unit-ball units)",
                        ["Ball.Quadrature", "PDE.Fluid.Stokes.Ball.TailBound", "even_capture", "odd_capture",
                         "Ball.EvenCapture", "Ball.OddCapture"]),
            "besselCut": val("besselCut", cut, "alpha_cut", "all roots below the cut are captured",
                             ["PDE.Fluid.Stokes.Ball.TailBound", "Ball.RootEnclosures", "Ball.EvenCapture",
                              "Ball.OddCapture"]),
            "k5": val("k5", k5, "K_5", "(lambdaQ + deltaQ) / (eta2 + cut^2 / R^2), tail bound for Q_delta",
                      ["PDE.Fluid.Stokes.Ball.TailBound", "Ball.EvenCapture", "Ball.OddCapture"]),
            "eps3": val("eps3", eps3, "eps_3",
                        "one-sided Gram mismatch G_Q >= (1 - eps3) Lambda for the unshifted Q (both sectors)",
                        ["even_capture", "odd_capture", "Ball.EvenCapture", "Ball.OddCapture"],
                        float_even=shift["even"]["eps3_float"], float_odd=shift["odd"]["eps3_float"],
                        form=("one-sided (hypothesis hgram of finiteRank_capture_le_of_shift_gram), not the "
                              "two-sided norm")),
        },
        "even_capture": {
            "k6Even": val("k6Even", k6e, "K_6 (even)",
                          "K6 B - A_delta + (A_delta C) Lambda^-1 (A_delta C)^T >= 0 on the 1257 modes",
                          ["even_capture", "Ball.EvenCapture"], float_value=shift["even"]["K6_float"]),
            "eps4Even": val("eps4Even", e4e, "eps_4 (even)",
                            "angle bound of the shifted pencil in either form of Lemma 2",
                            ["even_capture", "Ball.EvenCapture"], float_loewner=e4f["even"]["loewner"],
                            float_norm_form=e4f["even"]["norm_form"],
                            float_paper_vector_form=shift["even"]["eps4_vector_form_float"],
                            loewner_target=txt(e4e_op),
                            rule="up(1.05 x norm form |w| / sqrt(lambda_min(G_E)), 3 digits)"),
            "p0Even": val("p0Even", p0e, "p_0 (even)",
                          "projection bound sum_j <f, Q psi_j>^2 / lambda_j <= p0 |f|^2 (p0 >= mu_max g)",
                          ["even_capture", "Ball.EvenCapture"], float_value=float(lam_e.max()) * gq_e),
            "eigenvalueMaxEven": val("eigenvalueMaxEven", mu_e_up, "mu_max (even)",
                                     "upper bound of the largest even eigenvalue",
                                     ["even_capture", "Ball.EvenCapture"], exact_binary64=txt(mu_e)),
            "m1Even": val("m1Even", m1e, "M_1 (even)", "K5 + K6 / (1 - eps4^2)", ["Ball.EvenCapture", "Correction"]),
            "m2Even": val("m2Even", m2e, "M_2 (even)", "eta2 M1 + eps3 p0 / (1 - eps3)", ["Ball.EvenCapture",
                                                                                          "Correction"]),
        },
        "odd_capture": {
            "k6Odd": val("k6Odd", k6o, "K_6 (odd)", "as k6Even on the 1260 odd modes (with e_z)",
                         ["odd_capture", "Ball.OddCapture"], float_value=shift["odd"]["K6_float"]),
            "eps4Odd": val("eps4Odd", e4o, "eps_4 (odd)",
                           "angle bound of the shifted pencil in either form of Lemma 2",
                           ["odd_capture", "Ball.OddCapture"], float_loewner=e4f["odd"]["loewner"],
                           float_norm_form=e4f["odd"]["norm_form"],
                           float_paper_vector_form=shift["odd"]["eps4_vector_form_float"],
                           loewner_target=txt(e4o_op),
                           rule="up(1.05 x norm form |w| / sqrt(lambda_min(G_E)), 3 digits)"),
            "p0Odd": val("p0Odd", p0o, "p_0 (odd)",
                         "as p0Even for the %d odd modes (p0 >= mu_max g_odd)" % CAPTURED_ODD,
                         ["odd_capture", "Ball.OddCapture"], float_value=float(lam_o.max()) * gq_o),
            "gramOdd": val("gramOdd", g_odd, "g (odd)", "Gram of the odd q_j = Q psi_j / lambda_j: lambda_max <= g",
                           ["odd_capture", "Ball.OddCapture"], float_value=gq_o, rule="up(1.001 x float, 3 digits)",
                           max_for_p0=float(p0o / mu_o)),
            "eigenvalueMaxOdd": val("eigenvalueMaxOdd", mu_o_up, "mu_max (odd)",
                                    "upper bound of the largest odd eigenvalue",
                                    ["odd_capture", "Ball.OddCapture"], exact_binary64=txt(mu_o)),
            "m1Odd": val("m1Odd", m1o, "M_1 (odd)", "K5 + K6 / (1 - eps4^2)", ["Ball.OddCapture"]),
            "m2Odd": val("m2Odd", m2o, "M_2 (odd)", "eta2 M1 + eps3 p0 / (1 - eps3)", ["Ball.OddCapture"]),
        },
        "profile_closure": {
            "gram": val("gram", g, "g", "Gram of q_j = Q psi_j / lambda_j: lambda_max <= g",
                        ["even_capture", "Correction"], float_value=gq_e),
            "sqrtGram": val("sqrtGram", sg, "sqrt(g) upper", "sqrt(g) <= sqrtGram", ["Correction"]),
            "operatorNorm": val("operatorNorm", A, "A",
                                "sum_j |l2MatrixTransport (grad phi_j)|^2 <= A^2 (pointwise operator norm)",
                                ["even_operator", "Correction"], float_value=com["A_float"]),
            "interactionNorm": val("interactionNorm", I, "I",
                                   "sum_ij |grad phi_j . phi_i|^2 <= I^2", ["even_interaction", "Correction"],
                                   float_value=com["I_float"]),
            "m3": val("m3", m3, "M_3", "sqrtGram A + g I", ["Correction"]),
            "k7": val("k7", k7, "K_7",
                      "operator form sqrt(lambda_max(G_q^1/2 G_r G_q^1/2)) of the residuals of the "
                      "refreshed even fields", ["FiniteRank/finite-rank-fields.py", "even_residual_gram",
                                                "Correction"],
                      ceilings=k7_ceilings, scalar_form_gr=txt(gr_scalar)),
            "massCoercivity": val("massCoercivity", a, "a", "a <= 1/4 - eta1 - M2 - K7", ["Correction"],
                                  exact=txt(a_exact)),
            "gradientCoercivity": val("gradientCoercivity", b, "b", "b <= 1 - M1", ["Correction"],
                                      exact=txt(b_exact)),
            "r0": val("r0", r0, "r_0", "L2 radius of the profile correction", ["Correction", "ExactProfile",
                                                                               "Eigenvalue.UnstableEigenvalue"]),
            "r1": val("r1", r1, "r_1", "gradient radius of the profile correction",
                      ["Correction", "ExactProfile", "Eigenvalue.UnstableEigenvalue"]),
            "hbudget_slack": float(a * r0 - eps - m3 * r0 ** 2),
            "hgradient_slack": float(4 * b * r1 ** 2 - a * r0 ** 2),
            "hbudget_pool": pool,
        },
        "finite_rank_maps": {
            "mapNorm": val("mapNorm", GU, "G^U", "L2 -> L2 norm of the even finite-rank map (U2 <= G^U r0)",
                           ["exact_split", "ExactProfile"], float_value=maps["GU_L2_to_L2"],
                           rule="up(1.05 x float, 3 digits), set here"),
            "pointwiseMapNorm": val("pointwiseMapNorm", gui, "G^U_inf", "|U2|_inf <= G^U_inf |U1|",
                                    ["exact_split", "ExactProfile", "Eigenvalue.UnstableEigenvalue"],
                                    float_value=maps["GU_inf_float"]),
            "gradientMapNorm": val("gradientMapNorm", gug, "G^U_grad",
                                   "|grad U2|_inf (Frobenius) <= G^U_grad |U1|", ["exact_split",
                                                                                  "ExactProfile",
                                                                                  "Eigenvalue.UnstableEigenvalue"],
                                   float_value=maps["GU_grad_float"]),
            "phiGram": val(None, G_phi, "g_phi", "lambda_max of the Gram of the even phi_j",
                           ["Profile.FiniteRank"], float_value=fine["G_phi_lmax_quadrant"] / (4 * math.pi),
                           rule="up(1.05 x float, 3 digits), set here; not used by a closure inequality"),
            "supNorm": val(None, BU, "B^U", "sum_j (sup |phi_j|)^2 <= B^2", ["Profile.FiniteRank"],
                           float_value=pw["sqrt_sum_sup_value_sq"] / S4 / 0.97,
                           rule="up(1.05 x mesh value / 0.97, 3 digits), set here; not used by a closure "
                                "inequality"),
        },
        "determinant_route": {
            "energyWeight": val("energyWeight", c, "c",
                                "E-norm |grad h|^2 + c |h|^2 of the odd sector; (1 - theta) c <= 1/4 - eta1 - M2",
                                ["Ball.OddCapture", "Determinant", "Eigenvalue.UnstableEigenvalue"]),
            "oddCapture": val("oddCapture", one_m_theta, "1 - theta", "1 - M1 (odd)",
                              ["Ball.OddCapture", "Eigenvalue.UnstableEigenvalue"]),
            "epsDet": val("epsDet", eps_det, "eps",
                          "E -> E* norm of L_star - L_U (profile correction), C_L = 3^(-3/4) <= 4387/10000, "
                          "tight maps",
                          ["Eigenvalue.UnstableEigenvalue"], float_value=u1 + u2),
            "acceptance": {"rule": "beta = (1 - theta) - delta - eps * t_G > 0",
                           "delta_max": txt(delta_max), "tG_max": txt(tG_max),
                           "beta_at_window": txt(beta_margin), "beta_at_window_float": float(beta_margin),
                           "tG_window_delta_0": float(one_m_theta / eps_det),
                           "tG_window_delta_0.01": float((one_m_theta - delta_max) / eps_det),
                           "odd_solves_float": {
                               "tG": tg_float, "delta": delta_float, "beta": beta_float,
                               "tG_room": float(tG_max) / tg_float - 1,
                               "source": REL(REFINED / "results/route-targets.json"),
                               "meaning": ("crude L2 dual bound of t_G and residual delta of the %d odd solves "
                                           "(set 4) in float64; the certified values are slightly larger")
                                          % CAPTURED_ODD},
                           "meaning": ("delta and t_G are outputs of the odd solves on the frozen candidate; the "
                                       "window holds for delta <= %s and t_G <= %s") % (
                               txt(delta_max), tG_max),
                           "consumers": ["FiniteRank/finite-rank-fields.py", "Determinant",
                                         "Eigenvalue.UnstableEigenvalue"]},
        },
    }
    lean_values = {}
    for group in inter.values():
        for rec in group.values():
            if isinstance(rec, dict) and "lean" in rec:
                lean_values[rec["lean"].rsplit(".", 1)[1]] = Fr(rec["value"])
    derived = {"operator_form_eps4_values": {"M1_even": txt(m1e_op), "M2_even": txt(m2e_op),
                                             "M1_odd": txt(m1o_op), "M2_odd": txt(m2o_op),
                                             "one_minus_theta": txt(1 - m1o_op),
                                             "meaning": "the route file's values with the Loewner eps4 targets"},
               "frozen_vs_operator_form": {"b_margin_loss": float(m1e - m1e_op),
                                           "tG_window_delta_0.01_operator_form":
                                               float((1 - m1o_op - delta_max) / eps_det)}}
    comp = route["i_profile_closure"]["componentwise_A_fallback"]
    comp_radii = (F(comp["r0"]), F(comp["r1"])) == (r0, r1)
    alternatives = {
        "componentwise_A": dict(comp, active=False,
                                note=("passes at the frozen radii" if comp_radii else "needs new radii") +
                                "; the frozen A uses norm_l2MatrixTransport_le_of_ae_sum_sq_le"),
        "talenti_constant": {"active": False,
                             "note": "not needed: the constant of l4_ladyzhenskaya_gradient gives the window above"},
    }
    return route, inter, lean_values, checks, derived, alternatives, (a, b, m3, eps_det, one_m_theta, c)


def published_closure(one_m_theta, delta_max):
    """The published candidate with the same eigenpairs and fields (inactive): its residual bound,
    radii and determinant window from BallEigenpairs/closure/route.json."""
    route = json.loads(PUBLISHED_ROUTE.read_text())
    com = route["i_profile_closure"]["common"]
    tgt = route["i_profile_closure"]["refreshed_phi_target"]
    det = route["iv_determinant_route"]["eps_options"]
    eps_det = Fr(det[next(k for k in det if k.startswith("Ladyzhenskaya constant") and "tight" in k)]["eps"])
    eps = Fr(com["eps"])
    return {
        "active": False,
        "candidate": "NavierStokes.SpectralProfile.publishedCandidate (CandidateCoefficients 300 150)",
        "route_file": {"file": REL(PUBLISHED_ROUTE), "sha256": sha256(PUBLISHED_ROUTE)},
        "epsU": txt(eps), "epsU_float": com["eps_float"],
        "residualEnergyBound": txt(eps ** 2 / SCALE ** 3), "energy_float": com["eps_float"] ** 2 / SCALE ** 3,
        "r0": tgt["r0"], "r1": tgt["r1"], "epsDet": txt(eps_det),
        "tG_window_delta_0": float(one_m_theta / eps_det),
        "tG_window_delta_0.01": float((one_m_theta - delta_max) / eps_det),
        "reason": ("the determinant window of this candidate, t_G <= %.1f for delta <= %s, lies far below "
                   "the float64 bound of t_G of the odd solves") % (
            float((one_m_theta - delta_max) / eps_det), txt(delta_max)),
        "residual_energy rule": {"beta_intervals": 606, "theta_intervals": 612, "nodes": [607, 613],
                                 "beta_degree": 1210},
    }


# ---------------------------------------------------------------- method parameters

def methods(route, gr_scalar):
    qmin = json.loads((RESULTS / "compensation-qmin.json").read_text())
    trig = json.loads((HWY / "Profile/Data/Trig/provenance.json").read_text())
    comp = json.loads(COMPENSATION.read_text())
    minima = {side: {who: {k: comp[side][who][k] for k in ("lambda_min", "r", "theta", "margin_to_eta1", "mesh")}
                     for who in ("candidate", "published")} for side in ("inside", "outside")}
    com = route["i_profile_closure"]["common"]
    N = 2 * M + 6
    return {
        "meaning": ("rules and meshes of the certificates; the exact rules are fixed by the degrees, the meshes "
                    "are plans whose binding condition is the stated tolerance"),
        "residual_energy": {"rule": "exact tensor rule: quarterTrapezoidWeight in beta, quarterSinWeight in theta",
                            "beta_intervals": N, "theta_intervals": 612,
                            "nodes": [N + 1, 613],
                            "residualTrig_degrees": [4 * M + 10, 4 * L + 10],
                            "exactness": ("squared residual: cosine series of degree 4M + 10 = %d < 2 * %d in beta "
                                          "and 4L + 10 = %d <= 612 in theta") % (4 * M + 10, N, 4 * L + 10),
                            "tables": ["trigTable %d 62" % N, "trigTable 612 62"], "table_precision_bits": 62,
                            "lean_rule": "NavierStokes.Nonuniqueness.frozen_compactifiedResidualEnergy_eq_nodes",
                            "energy_margin": float(Fr(com["eps"]) ** 2) / com["eps_float"] ** 2 - 1},
        "compensation_maximum": {"cells": [512, 1024], "vertices": [513, 1025],
                                 "radial_cell": "[i/512, (i+1)/512] (unit radius)",
                                 "angular_cell": "(pi/2) [j/1024, (j+1)/1024]",
                                 "table": "trigPi 1024 24, computed during elaboration",
                                 "float_max": qmin["mesh_max_lambda_max"],
                                 "budget": "287/64 + 3/80000 + 1247/80000 = 9/2",
                                 "slack": float(Fr(9, 2)) - qmin["mesh_max_lambda_max"]},
        "compensation_minimum": {"tolerance": ("per block: (tau - 2^22) 2^-24 + 3 * 35/2^28 + Frobenius norm of the "
                                               "cell remainders <= deltaQ"),
                                 "float_cell_error_budget": route["ii_shifted_compensation"]["cell_error_budget"],
                                 "blocks": [64, 64], "block_cells": [32, 32], "grid": "pi/4096",
                                 "vertex_cells_per_block": "2^a x 2^c, a, c <= 5",
                                 "block_table": "Profile/Data/Compensation/minimum-cover.json",
                                 "second_differences": "radial step 2, angular step 1, bounds per block",
                                 "table": "trigPi 2048 28, computed during elaboration",
                                 "value_error": "35/2^28", "vertices": 350840},
        "fluid_compensation": {"mesh_line": "beta* = arctan(32/22) = arctan(16/11)",
                               "slope_table": "trigSlope 11 16 62 n, n <= %d" % (4 * M + 20),
                               "float_minima": minima,
                               "float_minima_source": REL(COMPENSATION),
                               "margin_inside": minima["inside"]["candidate"]["margin_to_eta1"],
                               "margin_outside": minima["outside"]["candidate"]["margin_to_eta1"],
                               "planned_meshes": ("coarse grid about 1600 x 1600 for second-derivative sups, vertex "
                                                  "mesh about 2000 x 2000 with 3x3 Sylvester tests; planned cell "
                                                  "error 1/500 inside r <= 32")},
        "fluid_compensation_gradient": {"gradientTrig_degrees": [2 * M + 4, 2 * L + 4]},
        "ball_quadrature": {"radial_rule": ("Gauss-Legendre, about 900 nodes, remainder from "
                                            "|d^k j_l(alpha r)| <= alpha^k")},
        "root_enclosures": {"cut": 100, "root_enclosure_width_near_cut": "1/100",
                            "explicit_sign_checks": "Y l = 97..99, Z l = 96..99 at alpha = 100; l >= 100 symbolic"},
        "even_capture": {"modes": 1257, "captured": CAPTURED_EVEN, "K6_ldlt_margin": "3/10000",
                         "eps4_form": "Loewner form or norm form |w| / sqrt(lambda_min(G_E))"},
        "odd_capture": {"modes": 1260, "captured": CAPTURED_ODD, "includes": "e_z (zeroMode)",
                        "K6_ldlt_margin": "3/10000"},
        "finite_rank_fields": {"even_fields": CAPTURED_EVEN, "odd_fields": CAPTURED_ODD, "odd_boundary_set": 4,
                               "odd_mu": 0, "K7_target": "1/250",
                               "K7_scalar_alternative": "lambda_max(G_r) <= %s" % txt(gr_scalar),
                               "ball_eigenpairs": REL(EIG)},
        "rounding_rules": {"K6": "up(float + 3e-4, 4 digits)", "eps4": "up(1.05 x float, 3 digits)",
                           "p0": "up(1.01 x float, 3 digits)", "g": "up(1.001 x float, 3 digits)",
                           "A, I, maps": "up(1.05 x float, 3 digits), mesh sups divided by 0.97",
                           "eps_det": "up(1.01 x float, 3 digits)",
                           "r0, r1": ("closure-route.py radii: three digits for the exact a, b, then raised "
                                      "in the last decimal place until the decimal a, b pass")},
        "trig_tables": [{"definition": t["definition"], "file": "Profile/Data/Trig/" + t["file"],
                         "sha256": t["sha256"], "entries": t["entries"]} for t in trig["tables"]],
    }


# ---------------------------------------------------------------- Lean module

ALLOWED = (ast.Expression, ast.BinOp, ast.UnaryOp, ast.Constant, ast.Name, ast.Load, ast.Add, ast.Sub,
           ast.Mult, ast.Div, ast.Pow, ast.USub)


def lean_rationals():
    """Rational definitions `def name : ℚ := expr` of the Lean module, evaluated in order."""
    text = LEAN_MODULE.read_text()
    env = {}
    for m in re.finditer(r"^def (\w+) : ℚ :=\s*\n?((?:.+\n)+?)(?=\n|/--|theorem|def )", text, re.M):
        name, body = m.group(1), " ".join(m.group(2).split())
        tree = ast.parse(body.replace("^", "**"), mode="eval")
        for node in ast.walk(tree):
            if not isinstance(node, ALLOWED):
                raise SystemExit(f"unsupported Lean expression in {name}: {body}")

        def ev(n):
            if isinstance(n, ast.Expression):
                return ev(n.body)
            if isinstance(n, ast.Constant):
                return Fr(n.value)
            if isinstance(n, ast.Name):
                return env[n.id]
            if isinstance(n, ast.UnaryOp):
                return -ev(n.operand)
            x, y = ev(n.left), ev(n.right)
            return {ast.Add: x + y, ast.Sub: x - y, ast.Mult: x * y, ast.Div: x / y,
                    ast.Pow: x ** int(y)}[type(n.op)]
        env[name] = ev(tree)
    return env


# ---------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--data", type=Path, required=True)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--rerun", type=Path)
    args = ap.parse_args()

    sources = check_sources(args.data)
    published_words, published_prov = check_published_words(args.data)
    refined_words, refined_prov_file, refined_prov = check_refined_words(args.data)
    route, inter, lean_values, checks, derived, alternatives, (a, b, m3, eps_det, omt, c) = \
        parameters(refined_prov)
    k7, g = Fr(inter["profile_closure"]["k7"]["value"]), Fr(inter["profile_closure"]["gram"]["value"])
    results = {p.name: hashlib.sha256(json.dumps(strip_time(json.loads(p.read_text())), sort_keys=True)
                                      .encode()).hexdigest() for p in sorted(RESULTS.glob("*.json"))}
    results.update({p.name: sha256(p) for p in sorted(RESULTS.glob("*.npy"))})
    eigdir = HWY / "Ball/Data/Eigenvectors"
    frozen = {
        "package": "frozen parameters",
        "status": ("frozen; values are targets for certificate packages, not certified; float64 inputs "
                   "from the closure route of the refined candidate with the ball eigenpairs of "
                   "eig-besselbasis.mat"),
        "measure": route["measure"],
        "candidate": {
            "lean": ("NavierStokes.Nonuniqueness.frozenCandidate (abbrev for "
                     "NavierStokes.SpectralProfile.refinedCandidate)"),
            "type": f"NavierStokes.SpectralProfile.CandidateCoefficients {M} {L}", "scale": SCALE,
            "lean_data": ["Profile/RefinedData.lean", "Profile/RefinedDataRadial.lean",
                          "Profile/RefinedDataPolar.lean", "Profile/RefinedDataSwirl.lean",
                          "Profile/RefinedDataPressure.lean"],
            "word_files": refined_words, "word_provenance": refined_prov_file,
            "method": refined_prov["method"],
            "lean_parameters": f"{REL(LEAN_MODULE)} (namespace {LEAN_NAMESPACE})"},
        "source_data": {
            "source": sources,
            "published_candidate_words": published_words, "published_word_provenance": published_prov,
            "compensation_words": data_digests(HWY / "Profile/Data/Compensation", "*.hex"),
            "eigenpair_words": data_digests(HWY / "Profile/Data/Eigenpair", "*.hex"),
            "ball_eigenpairs": {
                "file": REL(EIG), "sha256": sha256(EIG),
                "captured": {"even": CAPTURED_EVEN, "odd": CAPTURED_ODD},
                "words": data_digests(eigdir, "*.hex"),
                "meaning": ("eigenpairs on besselBasis 32 (1257 even, 1260 odd modes); "
                            "bessel_zeros.mat pinned above")}},
        "interfaces": inter,
        "exact_checks": checks,
        "derived": derived,
        "alternatives": alternatives,
        "methods": methods(route, k7 ** 2 / g),
        "published_candidate": published_closure(omt, DELTA_MAX),
        "provenance": {
            "route_json": {"file": REL(ROUTE), "sha256": sha256(ROUTE)},
            "results": REL(RESULTS),
            "results_sha256": results,
            "results_note": "json digests are of the sorted-key dump without time_s fields",
            "scripts_sha256": {**{p.name: sha256(p) for p in sorted(HERE.glob("*.py"))
                                  if p.name != Path(__file__).name},
                               **{"BallEigenpairs/" + p.name: sha256(p) for p in sorted(EIGENPAIRS.glob("*.py"))},
                               **{"RefinedProfile/" + p.name: sha256(p) for p in sorted(REFINED.glob("*.py"))}},
            "closure_run_order": "closure-route.py and BallEigenpairs/closure-rerun.py docstrings",
        },
    }
    text = json.dumps(frozen, indent=1) + "\n"

    lean = lean_rationals()
    missing = sorted(set(lean_values) - set(lean))
    extra = sorted(set(lean) - set(lean_values) - {"tGMax", "detResidualMax"})
    wrong = sorted(k for k in lean_values if k in lean and lean[k] != lean_values[k])
    acc = inter["determinant_route"]["acceptance"]
    if lean.get("tGMax") != Fr(acc["tG_max"]) or lean.get("detResidualMax") != Fr(acc["delta_max"]):
        wrong.append("tGMax/detResidualMax")
    if missing or extra or wrong:
        raise SystemExit(f"Lean module disagrees: missing {missing}, extra {extra}, wrong {wrong}")
    print(f"Lean module: {len(lean)} rationals agree with frozen.json")

    status = 0
    if args.rerun:
        diff = []
        for name in CHAIN_OUTPUTS:
            p, q = RESULTS / name, args.rerun / "results" / name
            if name.endswith(".npy"):
                same = np.array_equal(np.load(p), np.load(q))
            else:
                same = strip_time(json.loads(p.read_text())) == strip_time(json.loads(q.read_text()))
            if not same:
                diff.append(name)
        same_route = (args.rerun / ROUTE.name).read_bytes() == ROUTE.read_bytes()
        print(f"rerun: {len(diff)} result files differ {diff}; {ROUTE.name} byte-identical: {same_route}")
        status |= bool(diff) or not same_route
    if args.write:
        FROZEN.write_text(text)
        print(f"wrote {REL(FROZEN)}")
    else:
        same = FROZEN.is_file() and FROZEN.read_text() == text
        print(f"frozen.json {'reproduced' if same else 'DIFFERS'}")
        status |= not same
    sys.exit(status)


if __name__ == "__main__":
    main()
