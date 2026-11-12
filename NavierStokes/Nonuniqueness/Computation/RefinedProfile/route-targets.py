#!/usr/bin/env python3
"""Closure scalars of the closure route for a refined stationary candidate (float64, untrusted).

The profile closure of NavierStokes.exists_solenoidal_transport_correction_of_finiteRank needs

    eps + M3 r0^2 <= a r0,   a r0^2 <= 4 b r1^2,   M3 = sqrt(g) A + g I,

with the values a, b, g, A, I of a closure route file (route.json of closure-route.py) and eps
an upper bound of the Euclidean residual norm |E^U|. Only eps depends on the candidate. The radii
are those of closure-route.py's rule (`radii`): rounded for the exact a, b and then raised in their
last decimal place until the decimal lower values of a and b pass both inequalities as well. The
determinant route perturbs the linearized operator by the correction U1 + U2 of size (r0, r1);
with an L4 constant C_L (||u||_4^4 <= C_L^2 ||u|| ||grad u||^3: 3^(-3/4) <= 4387/10000 proved
as l4_ladyzhenskaya_gradient, the constant 2 of the plan, or Talenti's constant) and the tight pointwise maps of G^U
of the route file this gives eps_det(c), and beta = (1 - theta) - delta - eps_det t_G > 0 needs
t_G <= (1 - theta - delta) / eps_det. Each --odd option gives an odd capture (number of captured
odd modes, its weight c and its 1 - theta) together with an upper bound of t_G and the defect
delta; the script reports eps_det(c), the windows and beta for every candidate.
The eigenpair route of Proposition 2 needs eps_v + eps5 below the threshold of the route file, with
eps5 linear in (r0, r1).

Usage: route-targets.py ROUTE_JSON OUT_JSON NAME=EPS_EUCLIDEAN_FLOAT:EPS_RATIONAL ...
           [--odd M=C:ONE_MINUS_THETA:TG_UPPER:DELTA ...]
"""

import argparse
import hashlib
import importlib.util
import json
import math
from fractions import Fraction as Fr
from pathlib import Path

CL_L4 = Fr(4387, 10000)          # rational upper bound of 3^(-3/4)


def up(x, digits=4):
    """Smallest decimal with `digits` significant digits that is >= x."""
    if x <= 0:
        return Fr(0)
    e = math.floor(math.log10(x)) - digits + 1
    q = Fr(math.ceil(Fr(x) / Fr(10) ** e)) * Fr(10) ** e
    return q


def closure_route():
    """closure-route.py of Closure/, loaded as a module for its radii rule."""
    path = Path(__file__).resolve().parents[1] / "Closure" / "closure-route.py"
    spec = importlib.util.spec_from_file_location("closure_route", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def eps_det(CL, c, r0, r1, GUinf, GUgrad):
    kappa = 0.25 ** 0.25 * 0.75 ** 0.75 * c ** -0.25
    u1 = math.sqrt(CL) * float(r0) ** 0.25 * float(r1) ** 0.75 * math.sqrt(CL * kappa) \
        + CL * kappa * float(r1)
    u2 = GUinf * float(r0) / math.sqrt(c) + GUgrad * float(r0) / c
    return up((u1 + u2) * 1.01, 3)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("route_json")
    ap.add_argument("out_json")
    ap.add_argument("candidates", nargs="+", metavar="NAME=EPS_FLOAT:EPS_RATIONAL")
    ap.add_argument("--odd", action="append", default=[],
                    metavar="M=C:ONE_MINUS_THETA:TG_UPPER:DELTA")
    args = ap.parse_args()
    radii = closure_route().radii
    route = json.loads(open(args.route_json).read())
    com = route["i_profile_closure"]["common"]
    tgt = route["i_profile_closure"]["refreshed_phi_target"]
    det = route["iv_determinant_route"]
    maps = route["iii_finite_rank_maps"]
    prop2 = det["eigenpair_route"]
    a, b = Fr(tgt["a"]), Fr(tgt["b"])
    a_dec = Fr(tgt.get("a_decimal_lower", tgt["a"]))
    b_dec = Fr(tgt.get("b_decimal_lower", tgt["b"]))
    M3 = Fr(com["M3"])
    M2 = Fr(com["M2"])
    one_m_theta = Fr(det["one_minus_theta"])
    c = float(Fr(det["c"]))
    GUinf, GUgrad = float(Fr(maps["GU_inf"])), float(Fr(maps["GU_grad_frobenius"]))
    GU_L2 = maps["GU_L2_to_L2"]
    talenti = (2 ** (2 / 3) / (3 ** 0.5 * math.pi ** (2 / 3))) ** 1.5
    sv = math.sqrt(4 * math.pi) * 22.0
    gradv_inf, v_inf = 3.39973 / sv, 2.51136 / sv
    odd = []
    for spec in args.odd:
        m, vals = spec.split("=")
        cq, omt, tg, dl = vals.split(":")
        odd.append({"odd_modes": int(m), "c": cq, "one_minus_theta": omt,
                    "tG_upper": float(tg), "delta": float(dl)})
    rows = {}
    for spec in args.candidates:
        name, vals = spec.split("=")
        eps_float, eps_q = vals.split(":")
        eps = Fr(eps_q)
        assert float(eps) >= float(eps_float)
        rec = {"eps_float": float(eps_float), "eps": eps_q,
               "energy_margin_eps_sq_over_measured_sq": float(eps) ** 2 / float(eps_float) ** 2,
               "compactified_residual_energy_float": float(eps_float) ** 2 / 22 ** 3,
               "compactified_residual_energy_bound": str(eps ** 2 / 22 ** 3)}
        if a_dec * a_dec < 4 * eps * M3:
            rec["closure"] = False
            rows[name] = rec
            continue
        r0, r1 = radii(a, b, a_dec, b_dec, eps, M3)
        # largest K7 of the even finite-rank fields for which the closure still holds, and r0
        # in the source units of the paper's radius x0^U (Euclidean / (sqrt(4 pi) 22))
        k7_max = float(Fr(1, 4) - Fr(199, 1000) - M2) - math.sqrt(4 * float(eps) * float(M3))
        rec.update({"K7_max_for_closure": k7_max,
                    "r0_source_units": float(r0) / (math.sqrt(4 * math.pi) * 22.0)})
        rec.update({"closure": True, "closure_ratio_a2_over_4epsM3": float(a * a / (4 * eps * M3)),
                    "r0": str(r0), "r0_float": float(r0), "r1": str(r1), "r1_float": float(r1),
                    "hbudget": bool(eps + M3 * r0 ** 2 <= a * r0),
                    "hgradient": bool(a * r0 ** 2 <= 4 * b * r1 ** 2),
                    "hbudget_decimal_a": bool(eps + M3 * r0 ** 2 <= a_dec * r0),
                    "hgradient_decimal_a_b": bool(a_dec * r0 ** 2 <= 4 * b_dec * r1 ** 2)})
        constants = (("Ladyzhenskaya constant 3^(-3/4) <= 4387/10000", float(CL_L4)),
                     ("plan constant 2", 2.0), ("Talenti", talenti))
        for lab, CL in constants:
            eq = eps_det(CL, c, r0, r1, GUinf, GUgrad)
            rec[f"determinant_{lab}"] = {
                "eps_det": str(eq), "eps_det_float": float(eq),
                "tG_max_for_delta_0": float(one_m_theta / eq),
                "tG_max_for_delta_0.01": float((one_m_theta - Fr(1, 100)) / eq)}
        caps = []
        for o in odd:
            co = float(Fr(o["c"]))
            omt = Fr(o["one_minus_theta"])
            eq = eps_det(float(CL_L4), co, r0, r1, GUinf, GUgrad)
            beta = float(omt) - o["delta"] - float(eq) * o["tG_upper"]
            other = {}
            for lab, CL in constants[1:]:
                e2 = eps_det(CL, co, r0, r1, GUinf, GUgrad)
                other[lab] = {"eps_det": str(e2), "tG_max_for_delta_0": float(omt / e2),
                              "tG_max_for_delta_0.01": float((omt - Fr(1, 100)) / e2)}
            caps.append(dict(o, **{
                "eps_det": str(eq), "eps_det_float": float(eq),
                "tG_max_for_delta_0": float(omt / eq),
                "tG_max_for_delta_0.01": float((omt - Fr(1, 100)) / eq),
                "tG_max_for_delta": (float(omt) - o["delta"]) / float(eq),
                "beta_at_tG_upper": beta, "other_L4_constants": other}))
        if caps:
            rec["odd_captures_Ladyzhenskaya_constant"] = caps
        eps5 = (float(r0) + GU_L2 * float(r0)) * gradv_inf + float(r1) * v_inf + GUgrad * float(r0)
        rec["eigenpair_route_eps5"] = eps5
        rec["eigenpair_route_threshold_eps_v_plus_eps5"] = prop2["threshold_eps_v_plus_eps5"]
        rec["eigenpair_route_eps_v"] = prop2["eps_v_float"]
        rows[name] = rec
    route_sha = hashlib.sha256(open(args.route_json, "rb").read()).hexdigest()
    res = {"inputs": {"route_file_sha256": route_sha, "a": tgt["a"], "b": tgt["b"],
                      "a_decimal_lower": str(a_dec), "b_decimal_lower": str(b_dec),
                      "M3": com["M3"], "M2": com["M2"],
                      "one_minus_theta": det["one_minus_theta"], "c": det["c"],
                      "GU_inf": maps["GU_inf"], "GU_grad_frobenius": maps["GU_grad_frobenius"],
                      "GU_L2_to_L2": GU_L2, "L4_constant": str(CL_L4),
                      "tG_heuristic_lower_estimate":
                      det["tG_heuristic_lower_estimate"]["value"], "odd_captures": odd},
           "candidates": rows}
    with open(args.out_json, "w") as f:
        f.write(json.dumps(res, indent=2) + "\n")
    for name, rec in rows.items():
        d = rec.get("determinant_Ladyzhenskaya constant 3^(-3/4) <= 4387/10000", {})
        print(name, rec["eps"], rec.get("r0"), rec.get("r1"), d.get("eps_det"),
              d.get("tG_max_for_delta_0"), rec.get("eigenpair_route_eps5"))
        for o in rec.get("odd_captures_Ladyzhenskaya_constant", []):
            print(f"  {o['odd_modes']} odd modes, c = {o['c']}: eps_det {o['eps_det']}, window "
                  f"{o['tG_max_for_delta_0']:.1f} / {o['tG_max_for_delta_0.01']:.1f}, "
                  f"beta at t_G <= {o['tG_upper']:.1f}: {o['beta_at_tG_upper']:+.5f}")


if __name__ == "__main__":
    main()
