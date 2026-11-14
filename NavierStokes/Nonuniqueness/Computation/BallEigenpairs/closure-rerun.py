#!/usr/bin/env python3
"""The closure study rerun with the ball eigenpairs of eig-besselbasis.mat (float64, untrusted).

The scripts of Closure/ are run unchanged, in the order of closure-route.py's docstring, with
two substitutions:

* the ball modes are read on besselBasis 32 (leanframe.use) and the eigenpairs are those of
  results/eig-besselbasis.mat (19 even, 25 odd), through an overlay of the source data folder in
  which eig.mat is that file (all other files are links to the pinned source files);
* the 19 even finite-rank fields phi_j are least-squares solutions of L phi_j = -Q psi-bar_j for
  these eigenpairs, computed here with Spectral/validate-spectral-solver.py (stage solve-even,
  boundary set 3, 300 x 150 coefficients).

compensation-qmin.json depends on Q only and is copied from closure/results. odd-phi-gram.py
still reads the 24 odd fields phi_odd/ of the source data; its map norm |G^v| enters only the
eigenpair-route diagnostic of route.json, and its G_q_odd.npy enters the odd capture. With an odd
count other than 24, odd-phi-gram.py and closure-route.py run with the count substitutions of
script_substitutions. Stages:

  overlay      WORK/data: links to the source files, eig.mat = eig-besselbasis.mat
  solve-even   WORK/solve/solve-even-{0,1}of2.npz (+ .json), skipped if present
  chain        OUT/results/*.json, G_q_even.npy, G_q_odd.npy (each script skipped if its output exists)
  route        OUT/route.json by Closure/closure-route.py and a "rerun" record of the substitutions;
               with --eps EPS_FLOAT:EPS_RATIONAL the residual bound is that of another candidate,
               described by --candidate, and the file is OUT/ROUTE (--route)

Usage: closure-rerun.py --data DATA --work WORK --out OUT --stage STAGE
           [--eps EPS_FLOAT:EPS_RATIONAL --candidate TEXT --route ROUTE]
"""

import argparse
import hashlib
import importlib.util
import json
import shutil
import sys
import time
from pathlib import Path

import numpy as np
import scipy.io

HERE = Path(__file__).resolve().parent
COMP = HERE.parent
CLOSURE = COMP / "Closure"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(CLOSURE))
sys.path.insert(0, str(COMP / "Spectral"))
import closure_fields as cf  # noqa: E402
import leanframe  # noqa: E402

LINKS = ("UP.mat", "up_eig.mat", "bessel_zeros.mat", "approx_Q.mat", "phi_even", "phi_odd")
GRIDS = ["--grid", "900", "500", "640", "--grid", "1400", "800", "800", "--grid", "2200", "1100", "900"]
BATCHES = ((0, 2), (1, 2))


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def load_script(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def substituted(name, subs):
    """Namespace of Closure/NAME executed from its source with the (old, new) substitutions, each
    of which must match exactly once."""
    src = (CLOSURE / name).read_text()
    for old, new in subs:
        assert src.count(old) == 1, (name, old)
        src = src.replace(old, new)
    ns = {"__name__": name.replace("-", "_").replace(".py", "") + "_rerun", "__file__": str(CLOSURE / name)}
    exec(compile(src, str(CLOSURE / name), "exec"), ns)
    return ns


def odd_count(data):
    return int(scipy.io.loadmat(str(Path(data) / "eig.mat"))["eig_vec_odd"].shape[1])


def script_substitutions(name, m_odd):
    """Substitutions for an odd count other than the 24 of eig.mat. odd-phi-gram.py pairs the 24
    odd fields of phi_odd/ with q_j; its map norm uses the Gram of the first 24 q_j (a diagnostic,
    see the rerun record). closure-route.py labels the pencil eigenvalues m, m + 1."""
    if m_odd == 24:
        return []
    if name == "odd-phi-gram.py":
        return [("    h = Vv @ np.diag(np.sqrt(np.clip(w, 0, None))) @ Vv.T\n",
                 "    h = Vv @ np.diag(np.sqrt(np.clip(w, 0, None))) @ Vv.T\n"
                 "    wm, Vm = np.linalg.eigh(Gq[:m, :m])\n"
                 "    hm = Vm @ np.diag(np.sqrt(np.clip(wm, 0, None))) @ Vm.T\n"),
                ('"map_norm_Gv": float(np.sqrt(np.linalg.eigvalsh(h @ Gphi @ h)[-1])),',
                 '"map_norm_Gv": float(np.sqrt(np.linalg.eigvalsh(hm @ Gphi @ hm)[-1])),'),
                ('"loose_sqrt_gq_gphi": float(np.sqrt(w[-1] * np.linalg.eigvalsh(Gphi)[-1])),',
                 '"loose_sqrt_gq_gphi": float(np.sqrt(wm[-1] * np.linalg.eigvalsh(Gphi)[-1])),')]
    if name == "closure-route.py":
        return [('"pencil_eigenvalues_24_25": bo["pencil_top"][23:25]',
                 f'"pencil_eigenvalues_{m_odd}_{m_odd + 1}": bo["pencil_top"][{m_odd - 1}:{m_odd + 1}]'),
                ("19 x 19 (24 x 24) difference", f"19 x 19 ({m_odd} x {m_odd}) difference")]
    return []


def run_script(name, argv, m_odd=24):
    ns = substituted(name, script_substitutions(name, m_odd))
    sys.argv = [name] + [str(a) for a in argv]
    t0 = time.time()
    ns["main"]()
    print(f"{name}: {time.time() - t0:.1f} s", flush=True)


def stage_overlay(a):
    d = Path(a.work) / "data"
    d.mkdir(parents=True, exist_ok=True)
    for name in LINKS:
        link = d / name
        if not link.exists():
            link.symlink_to(Path(a.data).resolve() / name)
    shutil.copyfile(HERE / "results" / "eig-besselbasis.mat", d / "eig.mat")
    rec = {"eig.mat": sha(d / "eig.mat"), **{n: sha(d / n) for n in LINKS if (d / n).is_file()}}
    (Path(a.work) / "overlay.json").write_text(json.dumps(rec, indent=1) + "\n")
    print(json.dumps(rec, indent=1))


def stage_solve_even(a):
    data = Path(a.work) / "data"
    out = Path(a.work) / "solve"
    out.mkdir(parents=True, exist_ok=True)
    leanframe.use(spectral=True)
    vss = load_script(COMP / "Spectral" / "validate-spectral-solver.py", "validate_spectral_solver")
    vss.SHA256 = dict(vss.SHA256, **{"eig.mat": sha(data / "eig.mat")})
    for k, n in BATCHES:
        if (out / f"solve-even-{k}of{n}.npz").exists():
            print(f"batch {k} of {n} present", flush=True)
            continue
        sys.argv = ["validate-spectral-solver.py", "--data", str(data), "--out", str(out),
                    "--stage", "solve-even", "--batch", str(k), str(n), "--maxiter", str(a.maxiter),
                    "--rtol", str(a.rtol)]
        vss.main()


def solved_fields(work):
    z = {}
    for k, n in BATCHES:
        with np.load(Path(work) / "solve" / f"solve-even-{k}of{n}.npz") as f:
            z.update({key: f[key] for key in f.files})
    fields = []
    for j in range(19):
        fld = cf.SpectralField({c: z[f"{c}_{j}"] for c in ("u1", "u2", "u3", "p")}, 3, cf.SCALE)
        fld.file_conv = {"u1": fld.conv["u1"], "u2": fld.conv["u2"]}
        fields.append(fld)
    return fields


def install(a):
    leanframe.use()
    fields = solved_fields(a.work)
    cf.load_phi_even = lambda path: fields[int(Path(path).stem.rsplit("_", 1)[1])]


def stage_chain(a):
    install(a)
    data = Path(a.work) / "data"
    R = Path(a.out) / "results"
    R.mkdir(parents=True, exist_ok=True)
    steps = [
        ("validate-fields.py", [data, R / "validate-fields.json"], R / "validate-fields.json"),
        ("phi-residual-gram.py", [data, R / "phi-residual-conv.json", "--plus-only"] + GRIDS,
         R / "phi-residual-conv.json"),
        ("phi-residual-structure.py", [data, R / "phi-residual-structure.json"], R / "phi-residual-structure.json"),
        ("projected-residual.py", [data, R / "G_q_even.npy", R / "projected-residual.json"] + GRIDS +
         ["--pressure", "300", "150", "--pressure", "600", "300", "--solenoidal", "300", "150",
          "--solenoidal", "600", "300"], R / "projected-residual.json"),
        ("ball-capture.py", [data, "even", R / "ball-capture-even.json"], R / "ball-capture-even.json"),
        ("ball-capture.py", [data, "odd", R / "ball-capture-odd.json"], R / "ball-capture-odd.json"),
        ("pointwise-bounds.py", [data, R / "G_q_even.npy", R / "pointwise-bounds.json"], R / "pointwise-bounds.json"),
        ("odd-phi-gram.py", [data, R / "odd-phi-gram.json"], R / "odd-phi-gram.json"),
        ("rhs-spectrum.py", [data, R / "rhs-spectrum.json"], R / "rhs-spectrum.json"),
        ("eigenfunction-capture.py", [data, R / "eigenfunction-capture.json"], R / "eigenfunction-capture.json"),
        ("eps4-forms.py", [data, R / "eps4-forms.json", "1/5000"], R / "eps4-forms.json"),
    ]
    if not (R / "compensation-qmin.json").exists():
        shutil.copyfile(HERE / "closure" / "results" / "compensation-qmin.json", R / "compensation-qmin.json")
    m_odd = odd_count(data)
    for name, argv, target in steps:
        if target.exists():
            print(f"{name}: {target.name} present", flush=True)
            continue
        run_script(name, argv, m_odd)


def stage_route(a):
    install(a)
    data = Path(a.work) / "data"
    m_odd = odd_count(data)
    ns = substituted("closure-route.py", script_substitutions("closure-route.py", m_odd))
    route_path = Path(a.out) / a.route
    sys.argv = ["closure-route.py", str(data), str(Path(a.out) / "results"), str(route_path)]
    if a.eps:
        sys.argv += ["--eps", a.eps]
    t0 = time.time()
    ns["main"]()
    route = json.loads(route_path.read_text())
    route["rerun"] = {
        "eigenpairs": "eig-besselbasis.mat on besselBasis 32 (BallEigenpairs/results)",
        "even_fields": ("the 19 even fields solved here for the right-hand sides Q psi-bar_j of "
                        "eig-besselbasis.mat; the keys 'published_phi' of i_profile_closure describe "
                        "these fields"),
        "odd_fields": ("odd-phi-gram.py reads the 24 fields of phi_odd/, so map_norm_Gv (paired with the "
                       "first 24 q_j when more odd modes are kept) and the eigenpair-route diagnostic "
                       "refer to those fields; G_q_odd and p0 (odd) refer to the eigenpairs of "
                       "eig-besselbasis.mat"),
        "odd_count": m_odd,
        "radii": ("closure-route.py's rule: r0, r1 rounded for the exact a, b and raised in the last "
                  "decimal place until the decimal a, b pass hbudget and hgradient"),
        "compensation_qmin": "copied from Closure/results (depends on Q only)",
        "even_field_solves": {f.name: sha(f) for f in sorted((Path(a.work) / "solve").glob("solve-even-*.npz"))},
        "even_field_solver": {k: v for k, v in json.loads((Path(a.work) / "solve" / "solve-even-0of2.json")
                                                           .read_text()).items()
                              if k in ("method", "merge_low", "boundary_set", "solve_grid")},
        "verdict_text": ("vi_verdict: the candidate line and the first two conditions are restated for "
                         "this rerun; the other conditions are the closure study's text with this "
                         "rerun's numbers"),
    }
    pp = route["i_profile_closure"]["published_phi"]
    tgt = route["i_profile_closure"]["refreshed_phi_target"]
    verdict = route["vi_verdict"]
    verdict["candidate"] = ("published U-bar and Q, psi-bar and lambda-bar of eig-besselbasis.mat on "
                            "besselBasis 32, Bessel data")
    verdict["conditions"][0] = (
        "the 19 even fields solved here for the right-hand sides Q psi-bar_j have relative residuals at "
        "most %.2g and K7 = %.2g in operator form (Leray-projected residual in [%.4g, %.4g]), below the "
        "target 0.004 and the closure bound %.4f; the final even fields on the frozen candidate solve "
        "the same right-hand sides to K7 <= 0.004" % (
            max(pp["relative_residuals"]), pp["K7_operator"], *pp["K7_leray_projected"]["K7_bracket"],
            tgt["K7_max_for_closure"]))
    verdict["conditions"][1] = ("the even field words solve the right-hand sides Q psi-bar_j of "
                                "eig-besselbasis.mat")
    if a.eps:
        route["rerun"]["residual_bound"] = {
            "candidate": a.candidate, "eps_float": float(a.eps.split(":")[0]), "eps": a.eps.split(":")[1],
            "meaning": ("eps of this candidate; the even fields, the maps and the chain results are those "
                        "of the published candidate, whose targets carry over with their margins")}
        verdict["route"] = "refined candidate"
        verdict["candidate"] = ("%s, Q, psi-bar and lambda-bar of eig-besselbasis.mat on besselBasis 32, "
                                "Bessel data" % a.candidate)
        route["v_labels"]["eps"]["method"] = "exact tensor rule on the trigonometric residual of the candidate"
        det = route["iv_determinant_route"]["eps_options"]
        main = det[next(k for k in det if k.startswith("Ladyzhenskaya constant") and "tight" in k)]
        verdict["conditions"][5] = (
            "with this candidate's residual bound the determinant window is t_G <= %.1f for delta = 0 and "
            "%.1f for delta <= 1/100 (Ladyzhenskaya constant 3^(-3/4), tight pointwise maps)" % (
                main["tG_max_for_delta_0"], main["tG_max_for_delta_0.01"]))
    route_path.write_text(json.dumps(route, indent=1, default=str))
    print(f"closure-route.py: {time.time() - t0:.1f} s", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", required=True)
    ap.add_argument("--work", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--stage", required=True, choices=["overlay", "solve-even", "chain", "route"])
    ap.add_argument("--maxiter", type=int, default=200)
    ap.add_argument("--rtol", type=float, default=1e-9)
    ap.add_argument("--eps", metavar="EPS_FLOAT:EPS_RATIONAL")
    ap.add_argument("--candidate", default="published U-bar")
    ap.add_argument("--route", default="route.json")
    a = ap.parse_args()
    {"overlay": stage_overlay, "solve-even": stage_solve_even, "chain": stage_chain,
     "route": stage_route}[a.stage](a)


if __name__ == "__main__":
    main()
