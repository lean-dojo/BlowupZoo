#!/usr/bin/env python3
"""Final finite-rank fields on the frozen candidate (float64, untrusted).

The fields are least-squares solutions of L phi_j = -Q psi_j, with L the coercive
linearization at the frozen candidate (the source's lfs, `Spectral/operators.py`) and psi_j the
ball eigenvectors of eig-besselbasis.mat: 19 even fields (boundary set 3) and 25 odd fields at mu = 0
(boundary set 4, smooth at the origin; set 1 with --odd-set 1), solved by
`Spectral/validate-spectral-solver.py` in a Galerkin space of M x L modes. Stages:

  candidate  write the frozen candidate RefinedProfile/Data as the .mat file of --profile
  solve    the solves (arguments of the solver in --solver-args)
  scan     every certified quantity of one family of solves, unrounded and rounded to dyadic
           grids (uniform or per field, chosen from the measured rounding response), with the
           size of the stored files: the trade-off between space, precision and storage
  export   round the solved coefficients to the chosen grids and write one numerator file per
           field (Data/Even/jNN.json, Data/Odd/jNN.json, `field_words.py`) and
           Data/provenance.json (layouts, equation, precisions, digests, solver records)
  even     closure quantities of the stored even fields with the closure study's own code
           (Closure/phi-residual-gram.py, Closure/pointwise-bounds.py): K7 in operator and
           trace form, A, I, the finite-rank map norms, the phi Gram and the sup norms
  odd      determinant-route quantities of the stored odd fields: residual delta, t_G,
           det(1 + Lambda), with the dual pairings in the energy norm |grad h|^2 + c |h|^2
           computed in Galerkin spaces of divergence-free odd fields (energy_space.py), and the
           crude bounds that replace every dual norm by c^(-1/2) times the L2 norm
  summary  every value against its frozen target and the margins beta

Conventions (Euclidean volume, ball modes normalized as in the closure study): with the stored
fields phi_j solving lfs(phi_j) = -Q psi_j - e_j, the determinant route uses
phi0_j = -lambda_j^(-1/2) phi_j / sqrt(4 pi), l_j(h) = lambda_j^(-1/2) int Q psi_j . h / sqrt(4 pi),
and r_j = L phi0_j - l_j = -lambda_j^(-1/2) e_j / sqrt(4 pi), with the stored pressures. Then

  delta = |h -> sum_j l_j(h) r_j|_{E -> E*} = lambda_max(H_l^(1/2) H_r H_l^(1/2))^(1/2),
  t_G = |I + G|_{E -> E},  G h = sum_j l_j(h) phi0_j,
  Lambda_ij = l_i(phi0_j),

with H_l, H_r the dual Grams of l_j and r_j. t_G is computed exactly on span{f_j, phi0_j}
(f_j the representers of l_j), where I + G acts; on its orthogonal complement it is the
identity. The Galerkin dual Grams are lower bounds. The crude values use the Loewner bounds
H_l <= H_l^2 and H_r <= H_r^2 by the L2 Grams over c (|f|_{E*} <= c^(-1/2) |f|_{L2}):

  delta <= lambda_max((H_l^2)^(1/2) H_r^2 (H_l^2)^(1/2))^(1/2),
  t_G <= 1 + |G| <= 1 + lambda_max((H_l^2)^(1/2) H_phi0 (H_l^2)^(1/2))^(1/2),

with H_phi0 the exact energy Gram of the stored phi0_j.

Usage: finite-rank-fields.py --data DATA --out OUT --stage STAGE [options]
"""

import argparse
import hashlib
import importlib.util
import json
import math
import re
import shlex
import subprocess
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
COMP = HERE.parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(COMP / "Spectral"))
sys.path.insert(0, str(COMP / "Closure"))

import ball_input  # noqa: E402
import field_words as fw  # noqa: E402
from energy_space import EnergySpace  # noqa: E402
from dual_solver import DualResidualSolver  # noqa: E402
from lsq_solver import GalerkinLSQ  # noqa: E402
from ball_modes import BallModes  # noqa: E402
from operators import LinearizedOperator, linear_terms, identity_terms, Evaluator  # noqa: E402
from quadrature import exact_rule, gauss_beta  # noqa: E402
from spectral_basis import Nodes, SpectralField, load_field, polar_from_radial  # noqa: E402
import closure_fields as cf  # noqa: E402

SOURCE = json.loads((COMP / "Spectral" / "source-data.json").read_text())
SHA256 = SOURCE["source_sha256"]
FROZEN = json.loads((COMP / "Closure" / "frozen.json").read_text())
SCALE = 22.0
QUAD = SCALE ** 2                      # quadrant pairing / code pairing
BETA_BALL = float(np.arctan(32.0 / 22.0))
GROUPS = {"even": {"bdry": 3, "dir": "Even"}, "odd": {"bdry": 1, "dir": "Odd"}}
EIGEN = {"record": None}             # provenance of the ball eigenpairs in use (set in main)
DATA_DIR = HERE / "Data"          # replaced by --words
RESULTS = HERE / "results"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def check_inputs(data, names):
    out = {}
    for name in names:
        h = sha(Path(data) / name)
        if h != SHA256[name]:
            raise ValueError(f"{name} is not the pinned source file")
        out[name] = h
    return out


def profile_path(a):
    """The stationary candidate: the .mat file of --profile (the frozen refined candidate, written
    by --stage candidate) or the published UP.mat."""
    return Path(a.profile) if a.profile else Path(a.data) / "UP.mat"


def profile_record(a):
    """File and digest of the candidate, with the record of its words when the .mat file was
    written by --stage candidate."""
    p = profile_path(a)
    rec = {"file": p.name, "sha256": sha(p)}
    words = p.with_suffix(".json")
    if words.exists():
        rec["words"] = json.loads(words.read_text())["words"]
    return rec


def stage_candidate(a):
    """Write the frozen candidate (`RefinedProfile/Data`, CandidateCoefficients 1200 150) as a
    .mat file in the layout of UP.mat, after checking the hex and rational digests of every
    array against its provenance.json; the record next to it names the words."""
    sys.path.insert(0, str(COMP / "RefinedProfile"))
    import candidate_io as ci
    from scipy.io import savemat
    words = COMP / "RefinedProfile" / "Data"
    prov = json.loads((words / "provenance.json").read_text())
    f = ci.load_words(words)
    arrays = {"u1": f.u1, "u2": f.stored_u2, "u3": f.u3, "p": f.p}
    for k, A in arrays.items():
        if ci.rational_digest(A) != prov["arrays"][k]["rationalSHA256"]:
            raise ValueError(f"{k}: rational digest differs from {words}/provenance.json")
    out = Path(a.profile)
    savemat(out, dict(arrays, scl_fac=np.array([[f.scale]])))
    # a fixed MAT-file header text (savemat writes the creation time), so the file is reproducible
    raw = bytearray(out.read_bytes())
    raw[:116] = b"MATLAB 5.0 MAT-file, frozen candidate RefinedProfile/Data".ljust(116)
    out.write_bytes(bytes(raw))
    rec = {"words": {"directory": "RefinedProfile/Data",
                     "provenanceSHA256": sha(words / "provenance.json"),
                     "hexSHA256": {k: prov["arrays"][k]["hexSHA256"] for k in ci.ARRAYS}},
           "mat": {"file": out.name, "sha256": sha(out)},
           "polar_overwrite_max_difference": float(np.max(np.abs(f.stored_u2 - f.u2)))}
    out.with_suffix(".json").write_text(json.dumps(rec, indent=1) + "\n")
    return rec


def frozen_interfaces():
    """The interfaces of the frozen parameters (flat file; nested route_A files are read too)."""
    return FROZEN["interfaces"] if "interfaces" in FROZEN else FROZEN["route_A"]["interfaces"]


def frozen_value(section, key):
    return frozen_interfaces()[section][key]


def frac(s):
    return Fr(s)


def git_head():
    try:
        return subprocess.run(["git", "-C", str(HERE), "rev-parse", "HEAD"], capture_output=True,
                              text=True, check=True).stdout.strip()
    except Exception:  # noqa: BLE001
        return None


# ------------------------------------------------------------------ stored fields

# Basis of each stored array, coefficient (m, l) with m = 0..M-1, l = 0..L-1 (u2: m = 0..M).
# With beta = arctan(r / 22) the physical velocity is cos(beta) times the series of (u1, u2, u3)
# (radial, polar, azimuthal components) and the physical pressure cos(beta) times the series of p.
LAYOUTS = {
    3: {"u1": "sin(2(m+1) beta) P_(2l+2)(cos theta)",
        "u2": "polar overwrite of u1 (not stored): u2[:, l] = -(D u1[:, l]) / ((2l+2)(2l+3)), "
              "D = div_matrix(M, '00') ((M+1) x M), basis sin(2(m+1) beta) "
              "sin(theta) P'_(2l+2)(cos theta)",
        "u3": "sin(2(m+1) beta) sin((2l+1) theta)",
        "p": "cos((2m+1) beta) cos(2l theta)"},
    4: {"u1": "R_(m,l)(beta) P_(2l+1)(cos theta) with R_(m,0) = cos((2m+1) beta) and, for l >= 1, "
              "R_(m,l) = cos((2m+1) beta) - cos((2m+3) beta) = 2 sin(beta) sin(2(m+1) beta)",
        "u2": "polar overwrite of u1 (not stored): u2[:, l] = -(D_l u1[:, l]) / ((2l+1)(2l+2)), "
              "D_0 = div_matrix(M, '10'), D_l = div_matrix(M, '1d') for l >= 1 ((M+1) x M), "
              "basis R_(m,l)(beta) sin(theta) P'_(2l+1)(cos theta), m = 0..M",
        "u3": "(cos((2m+1) beta) - cos((2m+3) beta)) sin(2(l+1) theta)",
        "p": "sin(2(m+1) beta) cos((2l+1) theta)"},
}


def family_record(group):
    return json.loads((DATA_DIR / "provenance.json").read_text())["families"][group]


def load_words(group, check=True):
    """Arrays u1, u2, u3, p of the stored fields of a family in index order; u2 is the polar
    overwrite of the stored u1."""
    rec = family_record(group)
    out = []
    for name in sorted(rec["fields"]):
        frec = rec["fields"][name]
        arr, _ = fw.read_field(DATA_DIR / rec["directory"] / frec["file"], frec if check else None)
        arr["u2"] = polar_from_radial(arr["u1"], rec["boundarySet"])
        out.append(arr)
    return out


def word_digests(group):
    rec = family_record(group)
    return {name: rec["fields"][name]["sha256"] for name in sorted(rec["fields"])}


def as_spectral(arrays, bd):
    return [SpectralField(x["u1"], np.zeros((x["u1"].shape[0] + 1, x["u1"].shape[1])), x["u3"],
                          x["p"], bd, SCALE) for x in arrays]


def spectral_fields(group):
    return as_spectral(load_words(group), GROUPS[group]["bdry"])


def merged_npz(spec):
    z = {}
    for f in spec.split(","):
        with np.load(f) as d:
            z.update({k: d[k] for k in d.files})
    m = len([k for k in z if k.startswith("u1_")])
    if sorted(int(k[3:]) for k in z if k.startswith("u1_")) != list(range(m)):
        raise ValueError(f"{spec}: the solves do not cover the indices 0..{m - 1}")
    return z, m


def field_precisions(precision, m):
    """Per-field precisions: a dict (the same grids for every field) or a list of m dicts."""
    if precision is None or isinstance(precision, list):
        return precision
    return [precision] * m


def solved_arrays(z, m, precision=None):
    """The solved arrays u1, u3, p of each field, rounded to the grids of `precision` (one
    dict for all fields or one per field)."""
    P = field_precisions(precision, m)
    out = []
    for j in range(m):
        out.append({k: (z[f"{k}_{j}"] if P is None else fw.snap(z[f"{k}_{j}"], P[j][k]))
                    for k in fw.STORED})
    return out


def parse_precision(text):
    p1, p3, pp = (int(x) for x in text.split(","))
    return {"u1": p1, "u3": p3, "p": pp}


def storage_size(arrays, precision, bd):
    """Bytes of the field files and the largest numerator size of each array."""
    size, bits = 0, {k: 0 for k in fw.STORED}
    for arr, P in zip(arrays, field_precisions(precision, len(arrays))):
        text, nums = fw.encode(arr, P, bd)
        size += len(text.encode())
        for k in fw.STORED:
            bits[k] = max(bits[k], int(np.max(np.abs(nums[k]))).bit_length())
    return size, bits


EQUATION = ("lfs(phi_j) = -Q psi_j - e_j: least-squares solution in the code-weighted L2 norm, "
            "lfs(phi) = Ubar.grad phi + phi.grad Ubar - lin(phi, p) the coercive linearization "
            "at the candidate (Spectral/operators.py, stored pressure sign), psi_j = sum_i V_ij b_i "
            "with V the eigenvectors of eig-besselbasis.mat over besselBasis 32 evaluated at x / 32 (rho = "
            "r / 32), e_j the residual")


def stage_export(a):
    inputs = check_inputs(a.data, ("UP.mat", "eig.mat", "bessel_zeros.mat", "approx_Q.mat"))
    top = {"kind": "finite-rank fields on the frozen candidate",
           "trust": "Untrusted float64 least-squares solutions rounded to dyadic grids; "
                    "literal inputs only, no residual bound",
           "candidate": profile_record(a), "ballFrame": a.frame,
           "ballEigenpairs": EIGEN["record"], "sourceSHA256": inputs,
           "format": fw.__doc__.strip(), "families": {}}
    for group, spec, prec in (("even", a.even_npz, a.even_precision),
                              ("odd", a.odd_npz, a.odd_precision)):
        if not spec:
            continue
        P = (json.loads(Path(prec).read_text()) if Path(prec).is_file()
             else parse_precision(prec))
        g = GROUPS[group]
        files = spec.split(",")
        z, m = merged_npz(spec)
        solve_json = [json.loads(Path(f).with_suffix(".json").read_text()) for f in files]
        recs, total = {}, 0
        Pj = field_precisions(P, m)
        for j, arr in enumerate(solved_arrays(z, m)):
            path = DATA_DIR / g["dir"] / f"j{j:02d}.json"
            rec = fw.write_field(path, arr, Pj[j], g["bdry"])
            back, _ = fw.read_field(path, rec)
            rec["maxRoundingChange"] = {k: float(np.max(np.abs(back[k] - arr[k])))
                                        for k in fw.STORED}
            recs[f"j{j:02d}"] = rec
            total += rec["bytes"]
        shape = list(z["u1_0"].shape)
        top["families"][group] = {
            "boundarySet": g["bdry"], "count": m, "directory": g["dir"], "shape": shape,
            "precision": "per field (fields.jNN.arrays.*.precision)", "bytes": total,
            "layout": LAYOUTS[g["bdry"]],
            "equation": EQUATION, "index": "j = 0..m-1 follows the eigenvalue order of the "
                                           "eigenpairs of eig-besselbasis.mat (decreasing)",
            "solves": {Path(f).name: sha(f) for f in files},
            "solver": [{"stage": "solve-" + group, "indices": s["indices"],
                        "iterations": s["iterations"], "solve_grid": s["solve_grid"],
                        "space": s.get("space", [300, 150]), "merge_low": s["merge_low"],
                        "boundary_set": s["boundary_set"], "seconds": s["seconds"]}
                       for s in solve_json],
            "fields": recs}
        print(group, "exported", m, "fields,", total, "bytes", flush=True)
    top["scripts"] = {p.name: sha(p) for p in sorted(HERE.glob("*.py"))}
    top["scripts"].update({f"Spectral/{p.name}": sha(p) for p in sorted((COMP / "Spectral").glob("*.py"))})
    (DATA_DIR / "provenance.json").write_text(json.dumps(top, indent=1) + "\n")
    return top


# ------------------------------------------------------------------ even sector

def import_script(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def closure_even_fields(arrays=None):
    """Even fields as closure_fields.SpectralField objects (the closure study's own reader of
    boundary set 3, with its divergence-free overwrite and conversions): the stored fields, or
    the given arrays u1, u3, p."""
    out = []
    for arr in (load_words("even") if arrays is None else arrays):
        coef = {"u1": arr["u1"], "u2": polar_from_radial(arr["u1"], 3), "u3": arr["u3"],
                "p": arr["p"]}
        fld = cf.SpectralField(coef, 3, SCALE)
        fld.file_conv = {"u1": fld.conv["u1"], "u2": fld.conv["u2"]}
        out.append(fld)
    return out


BALL_GRAMS = {}


def ball_gram(data, group, nr=1400, nt=600):
    """Gram of q_j = Q psi_j / lambda_j on B(0, 32), quadrant convention, by a Gauss rule on the
    unit ball (as Closure/odd-phi-gram.py), in the frame set by ball_input.use_frame."""
    lam, V = cf.load_eig(str(Path(data) / "eig.mat"))[group]
    basis = cf.BallBasis(str(Path(data) / "bessel_zeros.mat"), group)
    Q = cf.load_Q(str(Path(data) / "approx_Q.mat"))
    rho, wr = cf.gauss(nr, 0.0, 1.0)
    th, wt = cf.gauss(nt, 0.0, np.pi / 2)
    QP = cf.apply_Q(cf.eval_Q(Q, rho, th), basis.combine(rho, th, V))
    W = (wr * rho ** 2)[:, None] * (wt * np.sin(th))[None, :]
    G = cf.R_BALL ** 3 * sum(np.einsum("ab,abi,abj->ij", W, QP[c], QP[c]) for c in range(3))
    return G / np.outer(lam, lam)


def stage_even(a):
    res = even_values(a, closure_even_fields(), f"-{a.frame}")
    res["words"] = word_digests("even")
    return res


def even_values(a, fields, tag, pointwise=True):
    """Closure quantities of the even fields with the closure study's programs; the result
    files of the programs are named with `tag` in the scratch directory."""
    check_inputs(a.data, ("UP.mat", "eig.mat", "bessel_zeros.mat", "approx_Q.mat"))
    out = Path(a.out)

    def loader(path):
        return fields[int(re.search(r"UP_phi_(\d+)\.mat", path).group(1))]

    cf.load_phi_even = loader
    if a.profile:
        load_profile = cf.load_profile
        cf.load_profile = lambda path: load_profile(str(profile_path(a)))
    resf, pwf = out / f"even-phi-residual{tag}.json", out / f"even-pointwise{tag}.json"
    t0 = time.time()
    grids = sorted(a.grid, key=lambda g: g[0])
    if "even" not in BALL_GRAMS:
        BALL_GRAMS["even"] = ball_gram(a.data, "even")
    gq_check = BALL_GRAMS["even"]
    if a.frame == "code" and not a.eigen:
        # the ball Gram of the closure study (finest grid of phi-residual-gram.py)
        gball = COMP / "Closure" / "results" / "G_q_even.npy"
    else:
        gball = out / f"G_q_even-{a.frame}.npy"
        np.save(gball, gq_check)
    gq_diff = float(np.max(np.abs(np.load(gball) - gq_check)) / np.max(np.abs(gq_check)))
    extra = ["--gball", str(gball)]
    if not resf.exists():
        prg = import_script(COMP / "Closure" / "phi-residual-gram.py", "phi_residual_gram")
        argv = ["phi-residual-gram.py", a.data, str(resf), "--plus-only"] + extra
        for g in grids:
            argv += ["--grid"] + [str(x) for x in g]
        sys.argv = argv
        prg.main()
    print("phi-residual-gram", round(time.time() - t0, 1), flush=True)
    if pointwise and not pwf.exists():
        pwb = import_script(COMP / "Closure" / "pointwise-bounds.py", "pointwise_bounds")
        sys.argv = ["pointwise-bounds.py", a.data, str(gball), str(pwf)]
        pwb.main()
    print("pointwise-bounds", round(time.time() - t0, 1), flush=True)
    res = json.loads(resf.read_text())
    res["grids"] = sorted(res["grids"], key=lambda r: r["grid"][0])
    pw = json.loads(pwf.read_text()) if pointwise else None
    s4 = math.sqrt(4 * math.pi)
    bern = 0.97
    grids = []
    for rec in res["grids"]:
        inv = rec["plus_rhs"]
        grids.append({"grid": rec["grid"], "K7_operator": inv["K7_operator_quadrant"],
                      "K7_trace": inv["K7_trace_quadrant"],
                      "lambda_max_G_r": float(np.linalg.eigvalsh(
                          QUAD * np.array(rec["plus_rhs_matrices"]["G_r"]))[-1]),
                      "residual_norms_quadrant": inv["residual_norms_quadrant"],
                      "map_norm_GU": inv["finite_rank_map_norm"],
                      "phi_gram_lmax": inv["G_phi_lmax_quadrant"] / (4 * math.pi),
                      "interaction_I": inv["interaction_sqrt_sum_quadrant"] / s4})
    fine = grids[-1]
    mats = res["grids"][-1]["plus_rhs_matrices"]
    lam = cf.load_eig(str(Path(a.data) / "eig.mat"))["even"][0]
    Gr = QUAD * np.array(mats["G_r"])
    Gq = QUAD * np.array(mats["G_rhs"])
    rel = (np.sqrt(np.diag(Gr)) / (np.sqrt(np.diag(Gq)) * lam)).tolist()
    values = {
        "K7_operator": fine["K7_operator"], "K7_trace": fine["K7_trace"],
        "lambda_max_G_r": fine["lambda_max_G_r"],
        "relative_residuals": rel, "max_relative_residual": max(rel),
        "I": fine["interaction_I"], "GU": fine["map_norm_GU"],
        "g_phi": fine["phi_gram_lmax"],
        "phi_norm_code": res["phi_norm_code_notebook_reading"],
        "u2_overwrite_change_max": max(res["phi_u2_overwrite_change"]),
    }
    if pw is not None:
        values.update({
            "A": pw["A_op_quadrant"] / s4 / bern, "A_mesh": pw["A_op_quadrant"] / s4,
            "A_componentwise": pw["A_source_form_quadrant"] / s4 / bern,
            "GU_inf": pw["GU_inf_quadrant"] / s4 / bern,
            "GU_inf_mesh": pw["GU_inf_quadrant"] / s4,
            "GU_grad": pw["GU_grad_frobenius_quadrant"] / s4 / bern,
            "GU_grad_mesh": pw["GU_grad_frobenius_quadrant"] / s4,
            "B_U": pw["sqrt_sum_sup_value_sq"] / s4 / bern})
    return {"inputs": check_inputs(a.data, ("UP.mat", "eig.mat", "bessel_zeros.mat",
                                            "approx_Q.mat")),
            "profile": profile_record(a),
            "frame": a.frame, "ball_gram": {"file": str(gball.name), "sha256": sha(gball),
                                            "lambda_max": float(np.linalg.eigvalsh(np.load(gball))[-1]),
                                            "max_rel_diff_ball_gauss_rule": gq_diff},
            "ball_eigenpairs": EIGEN["record"], "grids": grids, "values": values,
            "conversions": "A, GU_inf, GU_grad, B_U: mesh sup / sqrt(4 pi) / 0.97 (closure-route.py); "
                           "I: / sqrt(4 pi); g_phi: / (4 pi); K7, GU invariant"}


# ------------------------------------------------------------------ odd sector

def sqrtm_psd(A):
    w, V = np.linalg.eigh((A + A.T) / 2)
    return V @ np.diag(np.sqrt(np.clip(w, 0, None))) @ V.T


def lmax(A):
    return float(np.linalg.eigvalsh((A + A.T) / 2)[-1])


def operator_norm_I_plus_G(HF, Lam, Hphi, rel_tol=1e-13):
    """|I + G| on span{f, phi0} from its Gram K and the coefficient matrix of I + G."""
    m = HF.shape[0]
    K = np.block([[HF, Lam], [Lam.T, Hphi]])
    K = (K + K.T) / 2
    C = np.eye(2 * m)
    C[m:, :m] += HF
    C[m:, m:] += Lam
    w, U = np.linalg.eigh(K)
    keep = w > rel_tol * w[-1]
    S = U[:, keep] / np.sqrt(w[keep])[None, :]
    B = S.T @ C.T @ K @ C @ S
    top = lmax(B)
    return max(1.0, math.sqrt(top)), int(keep.sum())


def determinant_route(lam, HQQ, Hee, Hphi, Lam_code, Rphi_code, Ge_code, Gq_code, c):
    """Determinant-route values from code-convention Grams: the Galerkin ones (dual pairings in
    the Galerkin energy space) and the crude ones, which replace every dual Gram by the L2
    Gram over c (|f|_{E*} <= c^(-1/2) |f|_{L2}) and are upper bounds given the L2 Grams."""
    D = np.diag(lam ** -0.5)
    HF = D @ (QUAD * HQQ) @ D
    Hr = D @ (QUAD * Hee) @ D
    Hp = D @ (QUAD * Hphi) @ D
    Lam = -D @ (QUAD * Lam_code) @ D
    half = sqrtm_psd(HF)
    delta = math.sqrt(max(lmax(half @ Hr @ half), 0.0))
    Hr_l2 = D @ (QUAD * Ge_code) @ D / c
    HF_l2 = D @ (QUAD * Gq_code) @ D / c
    half_l2 = sqrtm_psd(HF_l2)
    delta_l2 = math.sqrt(max(lmax(half @ Hr_l2 @ half), 0.0))
    delta_l2_l2 = math.sqrt(max(lmax(half_l2 @ Hr_l2 @ half_l2), 0.0))
    tG, rank = operator_norm_I_plus_G(HF, Lam, Hp)
    tG_triangle = 1 + math.sqrt(max(lmax(half @ Hp @ half), 0.0))
    tG_crude = 1 + math.sqrt(max(lmax(half_l2 @ Hp @ half_l2), 0.0))
    tG_crude_product = 1 + math.sqrt(lmax(Hp) * lmax(HF_l2))
    tG_crude_rows = 1 + math.sqrt(lmax(Hp) * float(np.trace(HF_l2)))
    one = np.eye(len(lam))
    sign, logdet = np.linalg.slogdet(one + Lam)
    sv = np.linalg.svd(one + Lam, compute_uv=False)
    # capture check on span(phi0): <L h, h> + |l h|^2 against (1 - theta) |h|_E^2
    Rp = D @ (QUAD * Rphi_code) @ D            # <r_i, phi0_j>, sign: (-)(-) = +
    Lform = Lam + Rp                            # <L phi0_i, phi0_j> = l_i(phi0_j) + <r_i, phi0_j>
    cap = (Lform + Lform.T) / 2 + Lam.T @ Lam
    w, U = np.linalg.eigh(Hp)
    S = U / np.sqrt(w)[None, :]
    capture_min = float(np.linalg.eigvalsh(S.T @ cap @ S)[0])
    return {
        "delta": delta, "tG": tG, "span_rank": rank, "tG_triangle_bound": tG_triangle,
        "delta_l2_residual": delta_l2, "delta_l2_both": delta_l2_l2,
        "tG_crude": tG_crude, "tG_crude_product": tG_crude_product,
        "tG_crude_rows": tG_crude_rows,
        "det_sign": int(sign), "log_abs_det": float(logdet),
        "det": float(sign * math.exp(logdet)),
        "singular_values_1_plus_Lambda": [float(sv[0]), float(sv[-1])],
        "norm_l_sq": lmax(HF), "norm_l_sq_l2_bound": lmax(HF_l2), "norm_Phi_sq": lmax(Hp),
        "residual_dual_norms": np.sqrt(np.diag(Hr)).tolist(),
        "residual_l2_over_sqrt_c": np.sqrt(np.diag(Hr_l2)).tolist(),
        "phi0_energy_norms": np.sqrt(np.diag(Hp)).tolist(),
        "capture_min_on_span_phi0": capture_min,
        "Lambda_diag": np.diag(Lam).tolist(),
        "matrices": {"H_l": HF.tolist(), "H_r": Hr.tolist(), "H_phi0": Hp.tolist(),
                     "Lambda": Lam.tolist(), "H_l_L2": HF_l2.tolist(), "H_r_L2": Hr_l2.tolist()},
    }


def embed(fields, M, L, es):
    """Coefficients of the fields in a Galerkin space of the same set with at least their size."""
    x = es.zeros(len(fields))
    iz = np.linalg.inv(es.conv)
    for b, f in enumerate(fields):
        m0, l0 = f.u1.shape
        if m0 > M or l0 > L:
            raise ValueError("field larger than the Galerkin space")
        x["u1"][:m0, :l0, b] = f.u1
        u3 = np.zeros((M, L))
        u3[:m0, :l0] = f.u3
        x["u3"][:, :, b] = u3 @ iz
    return x


class OddContext:
    """Quadrature grid, right-hand sides Q psi_j, Galerkin energy spaces with the dual Grams of
    l_j for the odd-sector values of any set of fields on this grid."""

    def __init__(self, a, up, lam, bm, n1, n2, spaces, cs):
        self.bd = GROUPS["odd"]["bdry"]
        self.a = a
        self.lam = lam
        m = len(lam)
        beta, wb = gauss_beta([(0.0, BETA_BALL, n1), (BETA_BALL, np.pi / 2, n2)])
        _, _, th, wt = exact_rule(4, a.N1)
        self.beta, self.wb, self.th, self.wt = beta, wb, th, wt
        self.grid = [n1, n2]
        self.W = SCALE * np.outer(wb, wt)
        Fin = bm.rhs("odd", Nodes(x=beta.x[:n1]), th)
        self.Fq = [np.zeros((m, len(beta), len(th))) for _ in range(3)]
        for k in range(3):
            self.Fq[k][:, :n1, :] = np.moveaxis(Fin[k], 2, 0)
        del Fin
        self.Gq = self.gram(self.Fq, self.Fq)
        self.op = LinearizedOperator(up, self.bd, 1, 1, beta, th)
        self.evaluators = {}
        self.spaces = []
        for M, L in spaces:
            for c in cs:
                t0 = time.time()
                es = EnergySpace(self.bd, M, L, beta, wb, th, wt, c, SCALE, log=print)
                es.build_preconditioner()
                bq = es.pairing_vector(self.Fq)
                z, hist = es.solve(bq, maxiter=a.maxiter, rtol=a.rtol)
                self.spaces.append({"space": [M, L], "c": c, "es": es, "bq": bq,
                                    "HQQ": es.dot_matrix(bq, z), "cg_iterations_l": len(hist),
                                    "seconds": round(time.time() - t0, 1)})
                print(f"  energy space {M}x{L}, c = {c}: H_l in {time.time() - t0:.0f} s",
                      flush=True)

    def gram(self, A, B):
        return sum(np.einsum("aik,bik->ab", A[k] * self.W, B[k], optimize=True) for k in range(3))

    def use_size(self, M, L):
        if (M, L) not in self.evaluators:
            self.evaluators[(M, L)] = Evaluator(self.bd, M, L, self.beta, self.th)
        self.op.ev = self.evaluators[(M, L)]

    def values(self, fields, modes, keep_matrices=False):
        """Residuals and determinant-route values of the fields for every Galerkin space and
        weight c, for the first `mm` fields for each mm in modes."""
        t0 = time.time()
        m = len(fields)
        M, L = fields[0].M, fields[0].L
        self.use_size(M, L)
        E = [np.empty_like(self.Fq[k][:m]) for k in range(3)]
        V = [np.empty_like(self.Fq[k][:m]) for k in range(3)]
        for j, phi in enumerate(fields):
            e = self.op.apply(phi)
            v = self.op.identity(phi)
            for k in range(3):
                E[k][j] = e[k] + self.Fq[k][j]
                V[k][j] = v[k]
        Fq = [f[:m] for f in self.Fq]
        Ge = self.gram(E, E)
        Gq = self.Gq[:m, :m]
        Lam_code = self.gram(Fq, V)
        Rphi_code = self.gram(E, V)
        rel = (np.sqrt(np.diag(Ge)) / np.sqrt(np.diag(Gq))).tolist()
        out = {"grid": self.grid, "theta_nodes": len(self.th), "field_space": [M, L],
               "relative_residuals_l2": rel, "max_relative_residual_l2": max(rel),
               "residual_seconds": round(time.time() - t0, 1), "spaces": []}
        # energy identity <-lin(phi, 0), phi> = |grad phi|^2 + |phi|^2 / 4 on one field
        ev = self.evaluators[(M, L)]
        f0 = SpectralField(fields[0].u1, fields[0].u2, fields[0].u3,
                           np.zeros_like(fields[0].p), self.bd, SCALE)
        lin = ev.evaluate_all(f0, linear_terms(self.bd, SCALE))
        val = ev.evaluate_all(f0, identity_terms())
        ident = -sum(float(np.sum(self.W * lin[k] * val[k])) for k in range(3))
        for sp in self.spaces:
            t1 = time.time()
            es, c = sp["es"], sp["c"]
            Ms, Ls = sp["space"]
            xphi = embed(fields, Ms, Ls, es)
            ax = es.apply(xphi)
            Ggr = sum(np.einsum("aik,bik->ab", ax[o] * es.W, ax[o], optimize=True)
                      for o in range(9))
            Gm = sum(np.einsum("aik,bik->ab", ax[o] * es.W, ax[o], optimize=True)
                     for o in range(9, 12)) / c
            del ax
            be = es.pairing_vector(E)
            z, hist = es.solve(be, maxiter=self.a.maxiter, rtol=self.a.rtol)
            Hee = es.dot_matrix(be, z)
            Lam_pair = es.dot_matrix(sp["bq"], xphi)[:m, :m]
            rec = {"space": [Ms, Ls], "c": c, "cg_iterations": len(hist),
                   "cg_iterations_l": sp["cg_iterations_l"],
                   "pairing_check_max_rel": float(np.max(np.abs(Lam_pair - Lam_code)) /
                                                  np.max(np.abs(Lam_code))),
                   "energy_identity_rel": float((ident - Ggr[0, 0] - Gm[0, 0] / 4) / ident),
                   "by_modes": {}}
            for mm in modes:
                sl = slice(0, mm)
                d = determinant_route(self.lam[sl], sp["HQQ"][sl, sl], Hee[sl, sl],
                                      (Ggr + c * Gm)[sl, sl], Lam_code[sl, sl],
                                      Rphi_code[sl, sl], Ge[sl, sl], Gq[sl, sl], c)
                if not keep_matrices:
                    d.pop("matrices")
                rec["by_modes"][str(mm)] = d
            rec["seconds"] = round(time.time() - t1, 1)
            out["spaces"].append(rec)
            print(f"  space {Ms}x{Ls}, c = {c}: " + ", ".join(
                f"m {mm}: delta {d['delta']:.3g} / {d['delta_l2_both']:.3g}, t_G {d['tG']:.4g} / "
                f"{d['tG_crude']:.4g}" for mm, d in rec["by_modes"].items()) +
                f" ({time.time() - t1:.0f} s)", flush=True)
        return out


def odd_setup(a):
    up = load_field(str(profile_path(a)), 2)
    bm = BallModes(a.data)
    lam = bm.eigval["odd"].astype(float)
    return up, bm, lam


def stage_odd(a):
    inputs = check_inputs(a.data, ("UP.mat", "eig.mat", "bessel_zeros.mat", "approx_Q.mat"))
    up, bm, lam = odd_setup(a)
    fields = spectral_fields("odd")
    m = len(fields)
    modes = sorted(set([m] + (a.modes or [])), reverse=True)
    out = {"inputs": inputs, "profile": profile_record(a), "c": a.c, "frame": a.frame,
           "odd_boundary_set": GROUPS["odd"]["bdry"], "modes": modes,
           "words": word_digests("odd"), "ball_eigenpairs": EIGEN["record"], "grids": []}
    for n1, n2 in a.beta_grid:
        ctx = OddContext(a, up, lam, bm, n1, n2, a.space, a.c)
        out["grids"].append(ctx.values(fields, modes, keep_matrices=a.keep_matrices))
        del ctx
    return out


# ------------------------------------------------------------------ storage scan

def rounding_response(a, group, z, m, P0, n1=700, n2=500):
    """Relative L2 residual (against |Q psi_j|) of the rounding error of each stored array of
    each field on the grid 2^-P0: the field with only that array's rounding error, through
    lfs. The residual of a rounding error scales like 2^-P statistically."""
    bd = GROUPS[group]["bdry"]
    up = load_field(str(profile_path(a)), 2)
    bm = BallModes(a.data)
    beta, wb = gauss_beta([(0.0, BETA_BALL, n1), (BETA_BALL, np.pi / 2, n2)])
    _, _, th, wt = exact_rule(4, a.N1)
    W = SCALE * np.outer(wb, wt)
    Fin = bm.rhs(group, Nodes(x=beta.x[:n1]), th)
    M, L = z["u1_0"].shape
    op = LinearizedOperator(up, bd, M, L, beta, th)
    out = []
    for j in range(m):
        q = math.sqrt(sum(float(np.sum(W[:n1] * Fin[k][:, :, j] ** 2)) for k in range(3)))
        rec = {}
        for name in fw.STORED:
            parts = {k: np.zeros((M, L)) for k in fw.STORED}
            parts[name] = fw.snap(z[f"{name}_{j}"], P0) - z[f"{name}_{j}"]
            e = op.apply(as_spectral([parts], bd)[0])
            rec[name] = math.sqrt(sum(float(np.sum(W * x * x)) for x in e)) / q
        out.append(rec)
    return out


def adaptive_precisions(response, P0, tau):
    """Per-field precisions with predicted rounding residual tau / sqrt(3) for each array."""
    t = tau / math.sqrt(3)
    return [{k: max(1, P0 + math.ceil(math.log2(r[k] / t))) for k in fw.STORED}
            for r in response]


def stage_scan(a):
    """Every certified quantity of one family on its solved fields, unrounded and rounded to the
    dyadic grids of --precisions (P_u1,P_u3,P_p each), with the size of the stored files."""
    group = a.family
    bd = GROUPS[group]["bdry"]
    z, m = merged_npz(a.even_npz if group == "even" else a.odd_npz)
    M, L = z["u1_0"].shape
    precs = [(None, None)] + [(parse_precision(p), None) for p in a.precisions or []]
    response = None
    if a.adaptive:
        response = rounding_response(a, group, z, m, a.response_precision)
        precs += [(adaptive_precisions(response, a.response_precision, tau), tau)
                  for tau in a.adaptive]
    name = RESULTS / f"scan-{group}-{M}x{L}{a.scan_tag}.json"
    res = json.loads(name.read_text()) if name.exists() else {
        "family": group, "boundary_set": bd, "field_space": [M, L], "fields": m,
        "profile": profile_record(a), "ball_eigenpairs": EIGEN["record"],
        "solves": a.even_npz or a.odd_npz, "entries": []}
    if response is not None:
        res["rounding_response"] = {"precision": a.response_precision, "relative": response}
    done = {json.dumps(e["precision"]) for e in res["entries"]}
    ctx = None
    for P, tau in precs:
        if json.dumps(P) in done:
            continue
        t0 = time.time()
        arrays = solved_arrays(z, m, P)
        size, bits = storage_size(arrays, P, bd) if P else (None, None)
        if group == "odd":
            if ctx is None:
                up, bm, lam = odd_setup(a)
                n1, n2 = a.beta_grid[0]
                ctx = OddContext(a, up, lam, bm, n1, n2, a.space, a.c)
            vals = ctx.values(as_spectral(arrays, bd), sorted(set([m] + (a.modes or [])),
                                                              reverse=True))
        else:
            tag = f"-scan-{M}x{L}-" + ("none" if P is None else hashlib.sha256(
                json.dumps(P).encode()).hexdigest()[:12])
            vals = even_values(a, closure_even_fields(arrays), tag, pointwise=a.pointwise)
            vals = {"values": vals["values"], "grids": vals["grids"]}
        res["entries"].append({"precision": P, "adaptive_tau": tau, "bytes": size, "maxNumeratorBits": bits,
                               "values": vals, "seconds": round(time.time() - t0, 1)})
        name.write_text(json.dumps(res, indent=1) + "\n")
        print(f"scan {group} {M}x{L} precision {P}: {size} bytes, {time.time() - t0:.0f} s",
              flush=True)
    return None


# ------------------------------------------------------------------ dual-norm solves

def stage_dual_solve(a):
    """Odd fields re-solved from the stored words by minimizing the residual in the dual of a
    Galerkin test space (dual_solver.py); writes the new coefficients in the solver layout."""
    c = float(frac(frozen_value("determinant_route", "energyWeight")["value"]))
    up = load_field(str(profile_path(a)), 2)
    bm = BallModes(a.data)
    m = len(bm.eigval["odd"])
    sel = a.dual_fields or list(range(m))
    stored = spectral_fields("odd")
    n1, n2 = a.beta_grid[0]
    beta, wb = gauss_beta([(0.0, BETA_BALL, n1), (BETA_BALL, np.pi / 2, n2)])
    _, _, th, wt = exact_rule(4, a.N1)
    Fin = bm.rhs("odd", Nodes(x=beta.x[:n1]), th)
    f = [np.zeros((len(sel), len(beta), len(th))) for _ in range(3)]
    for k in range(3):
        for i, j in enumerate(sel):
            f[k][i, :n1, :] = Fin[k][:, :, j]
    S = GalerkinLSQ(up, 1, 300, 150, beta, wb, th, wt, SCALE, log=print)
    S.build_preconditioner(merge_low=8)
    MT, LT = a.space[0]
    T = EnergySpace(1, MT, LT, beta, wb, th, wt, c, SCALE, log=print)
    T.build_preconditioner()
    D = DualResidualSolver(S, T)
    x0 = S.from_fields([stored[j] for j in sel])
    d0, l0 = D.dual_sq(x0, f)
    t0 = time.time()
    x, hist = D.solve(f, x0, maxiter=a.maxiter, rtol=a.rtol)
    d1, l1 = D.dual_sq(x, f)
    arrays = {}
    for i, j in enumerate(sel):
        u1, u2, u3, pp = S.to_field_arrays(x, i)
        for name, arr in (("u1", u1), ("u2", u2), ("u3", u3), ("p", pp)):
            arrays[f"{name}_{j}"] = arr
    tag = a.dual_tag or "dual"
    np.savez(Path(a.out) / f"solve-odd-{tag}.npz", **arrays)
    rec = {"indices": sel, "test_space": [MT, LT], "grid": [n1, n2], "c": c,
           "iterations": len(hist), "history_max": hist, "seconds": round(time.time() - t0, 1),
           "dual_norm_code_before": np.sqrt(d0).tolist(), "dual_norm_code_after": np.sqrt(d1).tolist(),
           "l2_code_before": np.sqrt(l0).tolist(), "l2_code_after": np.sqrt(l1).tolist(),
           "ball_eigenpairs": EIGEN["record"], "profile": profile_record(a)}
    print(json.dumps({k: v for k, v in rec.items() if k != "history_max"}), flush=True)
    return rec


# ------------------------------------------------------------------ eigenpair check

def stage_check_eigen(a):
    """The ball eigenpairs in use against the pencil of the chosen frame: Lambda^(-1/2) G
    Lambda^(-1/2) with G_ij = <psi_i, Q psi_j> on B(0, 32) (quadrant convention, Gauss rule on
    the unit ball), and the energy normalization psi_j^T B psi_j with the diagonal energy Gram
    B of the modes, |psi_k|^2 ((alpha_k / 32)^2 + 1/200)."""
    data = Path(a.data)
    out = {"frame": a.frame, "ball_eigenpairs": EIGEN["record"]}
    Q = cf.load_Q(str(data / "approx_Q.mat"))
    rho, wr = cf.gauss(a.ball_nodes[0], 0.0, 1.0)
    th, wt = cf.gauss(a.ball_nodes[1], 0.0, np.pi / 2)
    W = (wr * rho ** 2)[:, None] * (wt * np.sin(th))[None, :]
    Qv = cf.eval_Q(Q, rho, th)
    for group in ("even", "odd"):
        lam, V = cf.load_eig(str(data / "eig.mat"))[group]
        basis = cf.BallBasis(str(data / "bessel_zeros.mat"), group)
        P = basis.combine(rho, th, V)
        QP = cf.apply_Q(Qv, P)
        G = cf.R_BALL ** 3 * sum(np.einsum("ab,abi,abj->ij", W, P[c], QP[c]) for c in range(3))
        G = (G + G.T) / 2
        Gn = G / np.sqrt(np.outer(lam, lam))
        ev = np.linalg.eigvalsh(Gn)
        Pm = basis.modes(rho, th)
        m2 = cf.R_BALL ** 3 * sum(np.einsum("ab,abk,abk->k", W, Pm[c], Pm[c]) for c in range(3))
        Bd = m2 * ((basis.alpha / cf.R_BALL) ** 2 + cf.ETA2)
        En = np.einsum("kj,k,kj->j", V, Bd, V)
        Bg = V.T @ (Bd[:, None] * V)
        out[group] = {"modes": int(V.shape[0]), "eigenpairs": int(V.shape[1]),
                      "lambda_range": [float(lam.min()), float(lam.max())],
                      "pencil_deviation": float(np.max(np.abs(1 - ev))),
                      "pencil_max_offdiagonal": float(np.max(np.abs(Gn - np.diag(np.diag(Gn))))),
                      "energy_norm_range": [float(En.min()), float(En.max())],
                      "energy_gram_deviation": float(np.max(np.abs(Bg - np.eye(len(lam)))))}
        print(group, json.dumps(out[group]), flush=True)
    return out


# ------------------------------------------------------------------ frame test

def stage_frame_check(a):
    """Test the two inequalities that the ball modes must satisfy, on the span of given odd
    solenoidal fields h, for three readings of the modes and of Q, with the eigenvectors in use:
      source_modes: psi in the frame of the source code (D b), Q as stored;
      divergence_free_modes: psi with negated polar and azimuthal components (b, Lean's
        besselBasis), Q as stored;
      divergence_free_modes_flipped_Q: the same psi, Q with negated (r, theta), (r, phi) entries.
    The capture form is <Q h, h> - sum_j <Q psi_j, h>^2 / lambda_j, checked against
    M1 |grad h|^2 + M2 |h|^2 (odd M1, M2 of the frozen parameters); the determinant-route
    capture <L h, h> + sum_j <Q psi_j, h>^2 / lambda_j is checked against (1 - theta) |h|_E^2.
    Each value is the extreme generalized eigenvalue on the span, relative to |h|_E^2."""
    check_inputs(a.data, ("UP.mat", "up_eig.mat", "eig.mat", "bessel_zeros.mat", "approx_Q.mat"))
    c = float(frac(frozen_value("determinant_route", "energyWeight")["value"]))
    one_m_theta = float(frac(frozen_value("determinant_route", "oddCapture")["value"]))
    m1 = float(frac(frozen_value("odd_capture", "m1Odd")["value"]))
    m2 = float(frac(frozen_value("odd_capture", "m2Odd")["value"]))
    up = load_field(str(profile_path(a)), 2)
    bm = BallModes(a.data)
    lam = bm.eigval["odd"].astype(float)
    tests = {"solved": spectral_fields("odd")}
    names = [f"phi_odd/up_phi_{j}.mat" for j in range(24)]
    check_inputs(a.data, names)
    tests["published"] = [load_field(f"{a.data}/{n}", 1) for n in names] + \
        [load_field(f"{a.data}/up_eig.mat", 1)]
    n1, n2 = a.beta_grid[0]
    beta, wb = gauss_beta([(0.0, BETA_BALL, n1), (BETA_BALL, np.pi / 2, n2)])
    _, _, th, wt = exact_rule(4, a.N1)
    W = SCALE * np.outer(wb, wt)
    bi = beta.x[:n1]
    rho = np.tan(bi) * SCALE / 32.0
    wgt = (np.tan(bi) / np.cos(bi))[:, None, None]
    P = [x * wgt for x in bm.psi("odd", rho, th)]
    if a.frame == "lean":
        P = [P[0], -P[1], -P[2]]          # always start from the code frame D b
    Qv = bm.q_values(rho, th)
    keys = (("A11", "A12", "A13"), ("A12", "A22", "A23"), ("A13", "A23", "A33"))

    def qmat(flip):
        sgn = {"A12": -1.0, "A13": -1.0} if flip else {}
        return [[Qv[k] * sgn.get(k, 1.0) for k in row] for row in keys]

    def apply(Qm, F):
        return [sum(Qm[i][j][..., None] * F[j] if F[j].ndim == 3 else Qm[i][j] * F[j]
                    for j in range(3)) for i in range(3)]

    Dp = [P[0], -P[1], -P[2]]
    variants = {"source_modes": (qmat(False), P), "divergence_free_modes": (qmat(False), Dp),
                "divergence_free_modes_flipped_Q": (qmat(True), Dp)}
    op = LinearizedOperator(up, 1, 300, 150, beta, th)
    out = {"c": c, "M1": m1, "M2": m2, "one_minus_theta": one_m_theta, "grid": [n1, n2],
           "tests": {}}
    for tname, fields in tests.items():
        es = EnergySpace(1, 300, 150, beta, wb, th, wt, c, SCALE, log=print)
        x = es.from_fields(fields)
        ax = es.apply(x)
        grad = sum(np.einsum("aik,bik->ab", ax[o] * es.W, ax[o]) for o in range(9))
        mass = sum(np.einsum("aik,bik->ab", ax[o] * es.W, ax[o]) for o in range(9, 12)) / c
        vals = [op.identity(f) for f in fields]
        V = [np.stack([v[k] for v in vals]) for k in range(3)]
        lf = [op.apply(f) for f in fields]
        Lf = [np.stack([v[k] for v in lf]) for k in range(3)]
        Lmat = sum(np.einsum("aik,bik->ab", Lf[k] * W, V[k]) for k in range(3))
        Lsym = (Lmat + Lmat.T) / 2
        Egram = grad + c * mass
        w, U = np.linalg.eigh(Egram)
        keep = w > 1e-12 * w[-1]
        S = U[:, keep] / np.sqrt(w[keep])[None, :]
        Vin = [v[:, :n1, :] for v in V]
        Win = W[:n1]
        rec = {"fields": len(fields), "rank": int(keep.sum())}
        for vname, (Qm, Pv) in variants.items():
            QV = apply(Qm, [np.moveaxis(v, 0, 2) for v in Vin])
            Qform = sum(np.einsum("ikb,ik,ika->ab", QV[k], Win, np.moveaxis(Vin[k], 0, 2))
                        for k in range(3))
            Qform = (Qform + Qform.T) / 2
            QP = apply(Qm, Pv)
            pair = sum(np.einsum("ikj,ik,aik->ja", QP[k], Win, Vin[k]) for k in range(3))
            lquad = QUAD * pair.T @ np.diag(1.0 / lam) @ pair
            lemma3 = S.T @ (Qform - lquad - m1 * grad - m2 * mass) @ S
            capture = S.T @ (Lsym + lquad - one_m_theta * Egram) @ S
            rec[vname] = {"lemma3_max": float(np.linalg.eigvalsh(lemma3)[-1]),
                          "capture_min": float(np.linalg.eigvalsh(capture)[0]),
                          "captured_fraction_max": float(np.linalg.eigvalsh(
                              S.T @ lquad @ S)[-1])}
        out["tests"][tname] = rec
        print(tname, json.dumps(rec), flush=True)
    return out


# ------------------------------------------------------------------ solves

def stage_solve(a):
    """The least-squares solves of `Spectral/validate-spectral-solver.py` in the chosen frame of
    the ball modes; --solver-args is passed to it unchanged."""
    vss = import_script(COMP / "Spectral" / "validate-spectral-solver.py", "validate_spectral_solver")
    sys.argv = ["validate-spectral-solver.py", "--data", a.data, "--out", a.out] + \
        shlex.split(a.solver_args)
    vss.main()


# ------------------------------------------------------------------ summary

def odd_row(rec, one_m_theta, eps):
    """beta = (1 - theta) - delta - eps t_G with the Galerkin values, with the crude ones, and
    with the crude t_G and the residual-side L2 delta."""
    d = rec
    return {"delta_galerkin": d["delta"], "delta_l2_residual": d["delta_l2_residual"],
            "delta_crude": d["delta_l2_both"], "tG_galerkin": d["tG"], "tG_crude": d["tG_crude"],
            "tG_crude_product": d["tG_crude_product"], "det_sign": d["det_sign"],
            "det": d["det"], "smallest_singular_value_1_plus_Lambda":
                d["singular_values_1_plus_Lambda"][1],
            "capture_min_on_span_phi0": d["capture_min_on_span_phi0"],
            "one_minus_theta": one_m_theta, "eps_det": eps,
            "beta_galerkin": one_m_theta - d["delta"] - eps * d["tG"],
            "beta_crude": one_m_theta - d["delta_l2_both"] - eps * d["tG_crude"],
            "beta_crude_tG_l2_residual_delta": one_m_theta - d["delta_l2_residual"] -
                eps * d["tG_crude"],
            "tG_window_crude_delta": (one_m_theta - d["delta_l2_both"]) / eps}


# The 24-mode variant of the odd capture (RefinedProfile/results/route-targets.json, not frozen):
# energy weight, 1 - theta and eps_det with the Ladyzhenskaya constant at the frozen radii.
ODD24 = {"c": "193/250", "oneMinusTheta": "114775367/1915433325", "epsDet": "137/5000000"}


def stage_summary(a):
    """Every value against its frozen target and the determinant-route margins
    beta = (1 - theta) - delta - eps t_G for 25 odd modes (frozen) and 24 (ODD24)."""
    evf = RESULTS / f"even-closure-{a.frame}.json"
    ev = json.loads(evf.read_text()) if evf.exists() else None
    odf = RESULTS / f"odd-determinant-{a.frame}.json"
    od = json.loads(odf.read_text()) if odf.exists() else None
    I = frozen_interfaces()
    pc, fm, dr = I["profile_closure"], I["finite_rank_maps"], I["determinant_route"]
    tgt = {"K7_operator": pc["k7"]["value"], "A": pc["operatorNorm"]["value"],
           "I": pc["interactionNorm"]["value"], "GU": fm["mapNorm"]["value"],
           "GU_inf": fm["pointwiseMapNorm"]["value"], "GU_grad": fm["gradientMapNorm"]["value"],
           "g_phi": fm["phiGram"]["value"], "B_U": fm["supNorm"]["value"],
           "lambda_max_G_r": pc["k7"].get("scalar_form_gr")}
    eps_u, r0 = Fr(I["residual"]["epsU"]["value"]), Fr(pc["r0"]["value"])
    m3, m2 = Fr(pc["m3"]["value"]), Fr(I["even_capture"]["m2Even"]["value"])
    ceiling = float(Fr(1, 4) - Fr(199, 1000) - m2 - (eps_u / r0 + m3 * r0))
    even = {}
    if ev:
        for k, t in tgt.items():
            if t is None or k not in ev["values"]:
                continue
            v = ev["values"][k]
            even[k] = {"value": v, "frozen": t, "ratio": v / float(Fr(t)),
                       "within": v <= float(Fr(t))}
        even["K7_trace"] = ev["values"]["K7_trace"]
        even["max_relative_residual"] = max(ev["values"]["relative_residuals"])
        even["K7_ceiling_at_frozen_radii"] = ceiling
    acc = dr["acceptance"]
    odd = {}
    if od:
        counts = [(str(od["modes"][0]), float(Fr(dr["energyWeight"]["value"])),
                   float(Fr(dr["oddCapture"]["value"])), float(Fr(dr["epsDet"]["value"]))),
                  ("24", float(Fr(ODD24["c"])), float(Fr(ODD24["oneMinusTheta"])),
                   float(Fr(ODD24["epsDet"])))]
        for g in od["grids"]:
            for sp in g["spaces"]:
                for mm, c, omt, eps in counts:
                    if abs(sp["c"] - c) < 1e-12 and mm in sp["by_modes"]:
                        row = odd_row(sp["by_modes"][mm], omt, eps)
                        row.update({"grid": g["grid"], "space": sp["space"], "c": c,
                                    "max_relative_residual_l2": g["max_relative_residual_l2"],
                                    "within_frozen_window": (
                                        row["delta_crude"] <= float(Fr(acc["delta_max"])) and
                                        row["tG_crude"] <= float(Fr(acc["tG_max"])))
                                    if mm != "24" else None})
                        odd.setdefault(mm, []).append(row)
    return {"frame": a.frame, "frozen": {"epsU": str(eps_u), "r0": str(r0),
                                         "epsDet": dr["epsDet"]["value"],
                                         "energyWeight": dr["energyWeight"]["value"],
                                         "oddCapture": dr["oddCapture"]["value"],
                                         "delta_max": acc["delta_max"], "tG_max": acc["tG_max"]},
            "odd24": ODD24, "profile": (od or ev or {}).get("profile"), "even": even,
            "odd": odd, "odd_words": (od or {}).get("words"),
            "even_words": (ev or {}).get("words")}


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--data", required=True)
    ap.add_argument("--out", required=True, help="scratch directory")
    ap.add_argument("--stage", required=True,
                    choices=["candidate", "solve", "dual-solve", "export", "even", "odd",
                             "scan", "check-eigen", "frame-check", "summary"])
    ap.add_argument("--frame", choices=ball_input.FRAMES, default="code",
                    help="tangential sign of the ball modes (ball_input.py)")
    ap.add_argument("--eigen", help="ball eigenpairs: eig.mat-like file or word directory "
                                    "(default DATA/eig.mat)")
    ap.add_argument("--ball-nodes", type=int, nargs=2, default=[1400, 600],
                    help="check-eigen: Gauss nodes in rho and theta on the unit ball")
    ap.add_argument("--frozen", help="frozen parameters (default Closure/frozen.json)")
    ap.add_argument("--profile", help="stationary candidate in the layout of UP.mat (default UP.mat)")
    ap.add_argument("--words", default=str(HERE / "Data"), help="directory of the stored fields")
    ap.add_argument("--results", default=str(HERE / "results"), help="directory of the results")
    ap.add_argument("--even-npz", help="comma-separated solve-even npz files")
    ap.add_argument("--odd-npz", help="comma-separated solve-odd npz files")
    ap.add_argument("--grid", type=int, nargs=3, action="append",
                    help="even: closure grid n_in n_out n_theta (repeatable)")
    ap.add_argument("--beta-grid", type=int, nargs=2, action="append",
                    help="odd: Gauss nodes in beta inside and outside the ball (repeatable)")
    ap.add_argument("--N1", type=int, default=612, help="odd: intervals of the theta rule")
    ap.add_argument("--space", type=int, nargs=2, action="append",
                    help="odd: Galerkin energy space M L (repeatable)")
    ap.add_argument("--solver-args", default="",
                    help="solve: arguments of Spectral/validate-spectral-solver.py")
    ap.add_argument("--odd-set", type=int, choices=[1, 4], default=1,
                    help="boundary set of the stored odd fields (4: smooth at the origin, no "
                         "Lean reconstruction)")
    ap.add_argument("--dual-fields", type=int, nargs="*", help="dual-solve: odd field indices")
    ap.add_argument("--dual-tag", help="dual-solve: name of the output npz")
    ap.add_argument("--maxiter", type=int, default=60)
    ap.add_argument("--rtol", type=float, default=1e-10)
    ap.add_argument("--keep-matrices", action="store_true")
    ap.add_argument("--c", type=float, nargs="+",
                    help="odd, scan: energy weights c (default: the frozen energyWeight)")
    ap.add_argument("--modes", type=int, nargs="*",
                    help="odd, scan: also evaluate the first mm fields for each mm given")
    ap.add_argument("--family", choices=["even", "odd"], help="scan: field family")
    ap.add_argument("--precisions", nargs="*",
                    help="scan: dyadic precisions P_u1,P_u3,P_p (one entry per grid set)")
    ap.add_argument("--scan-tag", default="", help="scan: suffix of the result name")
    ap.add_argument("--adaptive", type=float, nargs="*",
                    help="scan: per-field precisions with predicted rounding residual tau "
                         "(relative to |Q psi_j|) for each tau given")
    ap.add_argument("--response-precision", type=int, default=30,
                    help="scan: grid 2^-P of the measured rounding response")
    ap.add_argument("--no-pointwise", dest="pointwise", action="store_false",
                    help="scan of the even family: skip Closure/pointwise-bounds.py")
    ap.add_argument("--even-precision", default="40,40,40",
                    help="export: precisions P_u1,P_u3,P_p of the even fields")
    ap.add_argument("--odd-precision", default="40,40,40",
                    help="export: precisions P_u1,P_u3,P_p of the odd fields")
    a = ap.parse_args()
    global DATA_DIR, RESULTS, FROZEN
    GROUPS["odd"]["bdry"] = a.odd_set
    DATA_DIR, RESULTS = Path(a.words), Path(a.results)
    if a.frozen:
        FROZEN = json.loads(Path(a.frozen).read_text())
    ball_input.use_frame(a.frame)
    _, EIGEN["record"] = ball_input.use_eigen(a.eigen or Path(a.data) / "eig.mat")
    Path(a.out).mkdir(parents=True, exist_ok=True)
    RESULTS.mkdir(parents=True, exist_ok=True)
    t = time.time()
    if a.stage == "candidate":
        print(json.dumps(stage_candidate(a), indent=1))
        return
    a.c = a.c or [float(frac(frozen_value("determinant_route", "energyWeight")["value"]))]
    if a.stage == "solve":
        stage_solve(a)
        return
    if a.stage == "scan":
        a.beta_grid = a.beta_grid or [[1000, 700]]
        a.space = a.space or [[300, 150]]
        a.grid = a.grid or [[900, 500, 640], [1400, 800, 800], [2200, 1100, 900]]
        stage_scan(a)
        return
    if a.stage == "export":
        res = stage_export(a)
        name = None
    elif a.stage == "even":
        a.grid = a.grid or [[900, 500, 640], [1400, 800, 800], [2200, 1100, 900]]
        res = stage_even(a)
        name = f"even-closure-{a.frame}.json"
    elif a.stage == "odd":
        a.beta_grid = a.beta_grid or [[700, 500]]
        a.space = a.space or [[300, 150]]
        res = stage_odd(a)
        name = f"odd-determinant-{a.frame}.json"
    elif a.stage == "dual-solve":
        a.beta_grid = a.beta_grid or [[700, 500]]
        a.space = a.space or [[400, 200]]
        res = stage_dual_solve(a)
        name = f"dual-solve-{a.dual_tag or 'dual'}.json"
    elif a.stage == "check-eigen":
        res = stage_check_eigen(a)
        name = f"check-eigen-{a.frame}.json"
    elif a.stage == "frame-check":
        a.beta_grid = a.beta_grid or [[700, 500]]
        res = stage_frame_check(a)
        name = "frame-check.json" if not a.eigen else "frame-check-eigen.json"
    else:
        res = stage_summary(a)
        name = f"summary-{a.frame}.json"
    if name:
        res["stage_seconds"] = round(time.time() - t, 1)
        res["code"] = {"git_head": git_head(),
                       "scripts": {p.name: sha(p) for p in sorted(HERE.glob("*.py"))}}
        (RESULTS / name).write_text(json.dumps(res, indent=1) + "\n")
        print(json.dumps({k: v for k, v in res.items() if k not in ("grids",)}, indent=1)[:3000])


if __name__ == "__main__":
    main()
