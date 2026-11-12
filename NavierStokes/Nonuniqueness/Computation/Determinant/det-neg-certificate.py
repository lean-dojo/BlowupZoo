#!/usr/bin/env python3
"""The determinant certificate of a family of frozen odd fields.

Inputs: a JSON file with the Lean values `vel_cross_center` of `Ball.velCrossCenterNum lit a b`
(default Data/det-neg-inputs.json, the stored odd fields of the route: the ball cross integrals
`∫_{B(0,32)} ⟪Q ψ̄_a, F_b⟫` are within εL of Lc_ab = -512 velCrossCenterNum a b / 2^60,
εL = `Ball.velCrossRadius` = 1e-7 + 3e-4 + 19e-10, by `Ball.abs_integral_ball_velCross_sub_le_center`)
and Data/amplification-certificate.json (the square-root bounds sLo, sHi of the capture
eigenvalues at 2^-40, so that κ_a κ_b lies in [kLo, kHi] = [2^80/(sHi_a sHi_b), 2^80/(sLo_a sLo_b)]).

With the weights σ_b = c κ_b of the fields (`--scale c`, `1` for the route, `4` for the shifted
families, whose stored fields are a quarter of the solved ones) the matrix of the determinant is
1 + Λ⁰, Λ⁰ = c κκ Lc; the numerators X₀ = round((c k_mid Lc + δ) 2^A) at 2^-A, or of
-(1 + Λ⁰) with `--negate` (for a positive determinant: `Eigenvalue.det_pos_of_ball` checks
`det (-(1 + Λ)) < 0`), the fit ε = max over the entries of max(|c kLo Lc - q|, |c kHi Lc - q|) +
c kHi εL with q = ±X₀/2^A - δ, rounded up, and the `detSignCheck` data of
`determinant-certificates.py` (`det_certificate`: L, U, P, f, p with f + p n ε < 1 and
∏ U_ii < 0).

Output (with --write): the certificate (default Data/det-neg-certificate.json). Without --write the
script recomputes the data and compares it with the file on disk. For the shifted families the
inputs are written by `Computation/Shifted/vel-cross-centers.py`:

    python3 det-neg-certificate.py --inputs ../Shifted/Data/Lower/vel-cross-center.json \
        --scale 4 --out ../Shifted/Data/Lower/det-certificate.json --write
    python3 det-neg-certificate.py --inputs ../Shifted/Data/Upper/vel-cross-center.json \
        --scale 4 --negate --out ../Shifted/Data/Upper/det-certificate.json --write
"""
import argparse, importlib.util, json, math
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("dc", HERE / "determinant-certificates.py")
dc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(dc)

M = 25
A = 40
EPS_L = Fr(1, 10 ** 7) + Fr(3, 10 ** 4) + Fr(19, 10 ** 10)


def certificate(inputs, scale=Fr(1), negate=False):
    C = json.loads(Path(inputs).read_text())["vel_cross_center"]
    amp = json.loads((HERE / "Data/amplification-certificate.json").read_text())
    s_lo, s_hi = amp["sLo"], amp["sHi"]
    sign = -1 if negate else 1
    X0 = [[0] * M for _ in range(M)]
    fit = Fr(0)
    for i in range(M):
        for j in range(M):
            lc = Fr(-512 * C[i][j], 2 ** 60)
            k_lo = scale * Fr(2 ** 80, s_hi[i] * s_hi[j])
            k_hi = scale * Fr(2 ** 80, s_lo[i] * s_lo[j])
            d = 1 if i == j else 0
            X0[i][j] = round(sign * ((k_lo + k_hi) / 2 * lc + d) * 2 ** A)
            q = sign * Fr(X0[i][j], 2 ** A) - d
            fit = max(fit, max(abs(k_lo * lc - q), abs(k_hi * lc - q)) + k_hi * EPS_L)
    eps = Fr(math.ceil(fit * 10 ** 6), 10 ** 6)
    cert = dc.det_certificate(X0, A, eps)
    assert cert["ok"], cert["margin"]
    return {"X0": X0, "L": cert["L"], "U": cert["U"], "P": cert["P"], "a": A, "b": cert["b"],
            "c": cert["c"], "f": [cert["f"].numerator, cert["f"].denominator],
            "p": [cert["p"].numerator, cert["p"].denominator],
            "eps": [eps.numerator, eps.denominator], "margin": cert["margin"],
            "fit": float(fit), "det": cert["det_float"]}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--inputs", default=str(HERE / "Data/det-neg-inputs.json"))
    ap.add_argument("--out", default=str(HERE / "Data/det-neg-certificate.json"))
    ap.add_argument("--scale", default="1", help="c in the weights c κ_b of the fields")
    ap.add_argument("--negate", action="store_true", help="numerators of -(1 + Λ)")
    ap.add_argument("--write", action="store_true")
    a = ap.parse_args()
    if Fr(a.scale) < 0:
        ap.error("the scale of the weights must be nonnegative")
    data = certificate(a.inputs, Fr(a.scale), a.negate)
    out = Path(a.out)
    text = json.dumps(data)
    if a.write:
        out.write_text(text)
        print("wrote", out)
    else:
        same = out.exists() and json.loads(out.read_text()) == json.loads(text)
        print("data on disk", "agree" if same else "DIFFER")
    print("fit", data["fit"], "eps", data["eps"], "margin", data["margin"], "det", data["det"],
          "f", data["f"][0] / data["f"][1], "p", data["p"][0] / data["p"][1])
    if not a.write and not same:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
