#!/usr/bin/env python3
"""Matrix certificates of the determinant route and their Lean modules.

Input: a Gram file (JSON) with the midpoints and radii of
  energy      E[a][b]  ~ <phi0_a, phi0_b>_E                (node sums of the exact rules)
  dual        Q[a][b]  ~ int g_a . g_b                     (ball quadrature, Ball/QGram)
  residual    S[a][b]  ~ int S_a . S_b                     (node sums of the exact rule)
  cross       C[a][b]  ~ int g_a . S_b                     (ball quadrature, Ball/QGram)
  coordinate  X[i][j]  ~ F_i(phi0_j) = sigma_j int g_i . phi_j  (ball quadrature, Ball/QGram)
and the energy weight c, tGMax, deltaMax. Every entry is a decimal string, a fraction "p/q" or a
float; radii are absolute entrywise bounds.

Output (with --write): a data file Data/<Prefix>.json and three Lean modules
  <Prefix>Data.lean    the integer tables (json_data%),
  <Prefix>AmplificationCheck.lean, <Prefix>ResidualCheck.lean, <Prefix>DeterminantCheck.lean
                       the two sandwichCheck and the detSignCheck by cega [fast] (one module
                       each: about 28 s, 33 s and 15 s in the kernel profile at m = 25),
  <Prefix>.lean        tG_le and det_neg for any family of odd fields whose Gram quantities lie
                       in the enclosures (the residual field of the frozen fields is proved by
                       the trace split of Eigenvalue/FrozenResidual.lean, not from this module).
Without --write the script recomputes everything and compares with the files on disk.

Certificates (all checks are replayed here in exact integer arithmetic before writing):
  amplification  g_E B_E - B_E A B_E >= 0,  B_E = E + m eE 1, A = Q + m eQ 1, t_G = 1 + sqrt(g_E / c)
  residual       g' B_R - B_R A B_R >= 0,  B_R = S - C^T - C + Q + m (eS + 2 eC + eQ) 1,
                 delta = sqrt(g') / c
  determinant    P (1 + X0) ~ 1 with P = U' L' from an LU factorization without pivoting.
The positive semidefiniteness checks use the dense LDL^T check CAS.Numerics.ldltCheck on the integer
numerators of g B - B A B at the scale 2^-(gamma + 3 s).
"""
import argparse, json, math, sys
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent


def parse(x):
    if isinstance(x, (int, float)):
        return Fr(x)
    if isinstance(x, str):
        return Fr(x)
    raise ValueError(x)


def mat(rows):
    return [[parse(v) for v in r] for r in rows]


def to_float(M):
    return np.array([[float(v) for v in r] for r in M])


def dyadic_round(M, s):
    """Nearest integers of M * 2^s and the rounding radius (half an ulp)."""
    N = [[round(v * (1 << s)) for v in r] for r in M]
    return N


def ceil_div(a, b):
    return -((-a) // b)


def radius_num(r, s):
    """Numerator at 2^-s of an upper bound of r + 2^-(s+1) (rounding of the midpoints)."""
    return int(math.ceil((r + Fr(1, 1 << (s + 1))) * (1 << s))) + 1


def matmul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def shift_diag(X, r):
    return [[X[i][j] + (r if i == j else 0) for j in range(len(X))] for i in range(len(X))]


def residual_gram(S, C, Q):
    n = len(S)
    return [[S[i][j] - C[j][i] - C[i][j] + Q[i][j] for j in range(n)] for i in range(n)]


# ----------------------------------------------------------------------------- LDL check

def ldlt_residual(M, L, d, s, tau):
    n = len(M)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            v = tau.denominator * ((1 << (2 * s)) * M[i][j] - sum(L[i][k] * d[k] * L[j][k] for k in range(n)))
            if i == j:
                v -= tau.numerator * (1 << (3 * s))
            out[i][j] = v
    return out


def ldlt_check(M, L, d, s, tau):
    R = ldlt_residual(M, L, d, s, tau)
    n = len(M)
    for i in range(n):
        off = sum(abs(R[i][j]) + abs(R[j][i]) for j in range(n) if j != i)
        if not off <= 2 * R[i][i]:
            return False
    return all(x >= 0 for x in d)


def ldlt_factor(M, s, eta):
    """Integer factor of M / 2^s - eta I at the scale 2^s (exact rational LDL, then rounding)."""
    n = len(M)
    A = [[Fr(M[i][j], 1 << s) - (eta if i == j else 0) for j in range(n)] for i in range(n)]
    Lr = [[Fr(0)] * n for _ in range(n)]
    D = [Fr(0)] * n
    for j in range(n):
        D[j] = A[j][j] - sum(Lr[j][k] ** 2 * D[k] for k in range(j))
        if D[j] <= 0:
            raise ValueError(f"not positive definite at pivot {j}")
        Lr[j][j] = Fr(1)
        for i in range(j + 1, n):
            Lr[i][j] = (A[i][j] - sum(Lr[i][k] * Lr[j][k] * D[k] for k in range(j))) / D[j]
    Li = [[round(Lr[i][j] * (1 << s)) for j in range(n)] for i in range(n)]
    di = [round(D[j] * (1 << s)) for j in range(n)]
    return Li, di


def sandwich(Bn, An, s, gnum, gamma):
    """Numerators of 2^(gamma + 3 s) (g B - B A B) with B = Bn / 2^s, A = An / 2^s."""
    BA = matmul(Bn, An)
    BAB = matmul(BA, Bn)
    n = len(Bn)
    Mn = [[gnum * Bn[i][j] * (1 << (2 * s)) - (1 << gamma) * BAB[i][j] for j in range(n)] for i in range(n)]
    return BA, Mn


def sandwich_certificate(Bn, An, s, gamma, g_target):
    """Smallest dyadic g >= g_target (at 2^-gamma) with a passing LDL check of g B - B A B."""
    gnum = int(math.ceil(g_target * (1 << gamma)))
    BA, Mn = sandwich(Bn, An, s, gnum, gamma)
    S = gamma + 3 * s
    Mf = np.array([[float(Fr(v, 1 << S)) for v in r] for r in Mn])
    lam = np.linalg.eigvalsh((Mf + Mf.T) / 2)[0]
    if lam <= 0:
        raise ValueError(f"g B - B A B not positive definite (min eig {lam})")
    eta = Fr(lam / 4)
    L, d = ldlt_factor(Mn, S, eta)
    if not ldlt_check(Mn, L, d, S, Fr(0)):
        raise ValueError("LDL check failed")
    return {"gnum": gnum, "gamma": gamma, "BA": BA, "L": L, "d": d, "scale": S, "min_eig": float(lam)}


# ----------------------------------------------------------------------------- determinant

def det_certificate(X0n, a, eps, b=50, c=50):
    n = len(X0n)
    X = np.array([[x / 2 ** a for x in r] for r in X0n])
    Lf = np.eye(n)
    U = X.copy()
    for k in range(n):
        for i in range(k + 1, n):
            Lf[i, k] = U[i, k] / U[k, k]
            U[i, :] -= Lf[i, k] * U[k, :]
    Li = np.linalg.inv(Lf)
    Ui = np.linalg.inv(U)
    Lz = [[(round(Li[i, j] * 2 ** b) if j < i else 0) for j in range(n)] for i in range(n)]
    Uz = [[(round(Ui[i, j] * 2 ** c) if j >= i else 0) for j in range(n)] for i in range(n)]
    Lunit = [[(Lz[i][j] if j < i else ((1 << b) if i == j else 0)) for j in range(n)] for i in range(n)]
    P = matmul(Uz, Lunit)
    st = a + b + c
    Z = [[sum(P[i][k] * X0n[k][j] for k in range(n)) - ((1 << st) if i == j else 0) for j in range(n)]
         for i in range(n)]
    fz = sum(z * z for r in Z for z in r)
    pz = sum(v * v for r in P for v in r)
    f = Fr(math.isqrt(fz) + 1, 1 << st)
    p = Fr(math.isqrt(pz) + 1, 1 << (b + c))
    f = Fr(math.ceil(f * 10 ** 12) + 1, 10 ** 12) if f < 1 else f
    p = Fr(math.ceil(p * 10 ** 6) + 1, 10 ** 6)
    assert fz * f.denominator ** 2 <= f.numerator ** 2 * 4 ** st
    assert pz * p.denominator ** 2 <= p.numerator ** 2 * 4 ** (b + c)
    margin = 1 - f - p * n * eps
    prod = 1
    for i in range(n):
        prod *= Uz[i][i]
    ok = margin > 0 and prod < 0
    return {"L": Lz, "U": Uz, "P": P, "a": a, "b": b, "c": c, "f": f, "p": p, "eps": eps,
            "margin": float(margin), "ok": ok, "det_float": float(np.linalg.det(X))}


# ----------------------------------------------------------------------------- Lean output

def frac_lean(q):
    q = Fr(q)
    return f"({q.numerator} / {q.denominator} : ℚ)" if q.denominator != 1 else f"({q.numerator} : ℚ)"


def write_lean(prefix, ns, data_rel, cert, m):
    header = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

"""
    mats = ["E", "Q", "S", "C", "BAt", "Lt", "BAr", "Lr", "X0", "Ld", "Ud", "Pd"]
    vecs = ["dt", "dr"]
    data = header + f"""public import CAS.Numerics.Json
public import Mathlib.Data.Matrix.Basic

/-!
# Data of the determinant certificate `{prefix}`

Integer tables written by `Computation/Determinant/determinant-certificates.py`: the midpoints
`E`, `Q`, `S`, `C` of the energy, dual, residual and cross Gram matrices at the scale
`2 ^ (-{cert['s']})`, the products and `LDLᵀ` factors of the two sandwich certificates, and the
numerators of `1 + Λ⁰` with the factors of its preconditioner.
-/

@[expose] public section

namespace {ns}

"""
    for k in mats:
        data += f"/-- The table `{k}` of the certificate data. -/\n"
        data += f"def {k}Rows : Array (Array Int) :=\n  json_data% (include_str \"{data_rel}\") \"{k}\"\n\n"
        data += f"/-- The entries of the table `{k}`. -/\n"
        data += f"def {k} (i j : Fin {m}) : ℤ := ({k}Rows.getD i.val #[]).getD j.val 0\n\n"
    for k in vecs:
        data += f"/-- The weights `{k}` of the certificate data. -/\n"
        data += f"def {k}Row : Array Nat :=\n  json_data% (include_str \"{data_rel}\") \"{k}\"\n\n"
        data += f"/-- The entries of the weights `{k}`. -/\n"
        data += f"def {k} (i : Fin {m}) : ℕ := {k}Row.getD i.val 0\n\n"
    data += f"end {ns}\n"

    t, r, dt = cert["tG"], cert["res"], cert["det"]
    s = cert["s"]
    def check_module(title, body):
        return header + f"""public import NavierStokes.Nonuniqueness.Determinant.Certificate
public import {cert['module_root']}.{prefix}Data
public import CAS.Numerics.Tactic
public import CAS.Numerics.VectorLookup
public import CAS.CEGA

/-!
# {title} of the determinant certificate `{prefix}`

Checked by `cega [fast]`, in the kernel in the kernel profile.
-/

@[expose] public section

namespace {ns}

open CAS.Numerics NavierStokes.Nonuniqueness.Determinant

{body}
end {ns}
"""
    amp = check_module("The amplification check", f"""theorem E_symm : ∀ i j, E i j = E j i := by
  cega [fast]

theorem Q_symm : ∀ i j, Q i j = Q j i := by
  cega [fast]

/-- The amplification certificate. -/
theorem tG_check : sandwichCheck (shiftDiagNumerator Q (({m} : ℕ) * ({cert['eQ']} : ℤ)))
    (shiftDiagNumerator E (({m} : ℕ) * ({cert['eE']} : ℤ))) BAt Lt dt
    ({t['gnum']} : ℤ) {s} {s} {t['gamma']} 0 = true := by
  cega [fast]
""")
    res = check_module("The residual check", f"""theorem S_symm : ∀ i j, S i j = S j i := by
  cega [fast]

/-- The residual certificate. -/
theorem residual_check : sandwichCheck (shiftDiagNumerator Q (({m} : ℕ) * ({cert['eQ']} : ℤ)))
    (shiftDiagNumerator (residualGramNumerator S C Q)
      (({m} : ℕ) * (({cert['eS']} : ℤ) + 2 * ({cert['eC']} : ℤ) + ({cert['eQ']} : ℤ))))
    BAr Lr dr
    ({r['gnum']} : ℤ) {s} {s} {r['gamma']} 0 = true := by
  cega [fast]
""")
    det = check_module("The determinant check", f"""/-- The determinant certificate. -/
theorem det_check : detSignCheck X0 Ld Ud Pd {dt['a']} {dt['b']} {dt['c']}
    {frac_lean(dt['f'])}
    {frac_lean(dt['p'])}
    {frac_lean(dt['eps'])} = true := by
  cega [fast]
""")
    checks = {"AmplificationCheck": amp, "ResidualCheck": res, "DeterminantCheck": det}
    final = header + f"""public import {cert['module_root']}.{prefix}AmplificationCheck
public import {cert['module_root']}.{prefix}ResidualCheck
public import {cert['module_root']}.{prefix}DeterminantCheck

/-!
# The determinant-route hypotheses from the certificate `{prefix}`

For every family of `{m}` odd finite-rank fields with common scale `s`, in the closed span of a
dilation test space, whose energy node sums and dual integrals lie in the enclosures of
`{prefix}Data`, the amplification `t_G ≤ {cert['tGMax_lean']}` and `det (1 + Λ) < 0`
hold, with energy weight `c = {cert['c_lean']}`.
-/

@[expose] public noncomputable section

namespace {ns}

open MeasureTheory PDE.Analysis.Operator NavierStokes.Selfsimilar
  NavierStokes.Nonuniqueness.Determinant NavierStokes.Nonuniqueness.FiniteRank
open scoped RealInnerProductSpace

variable (T : DilationTestSpace 3) {{M L : ℕ}} (B : Fin {m} → OddCoefficients M L)
  (hs : ∀ j, 0 < (B j).scale) (σ : Fin {m} → ℝ) (g : Fin {m} → ℝ^3 → ℝ^3)
  (hg : ∀ i, MemLp (g i) 2 volume)

theorem weight_pos : (0 : ℝ) < {cert['c_lean']} := by norm_num

/-- The amplification bound `t_G ≤ {cert['tGMax_lean']}`. -/
theorem tG_le (hmem : ∀ j, (B j).velocityH1 (hs j) ∈ T.space) {{s : ℝ}}
    (hss : ∀ j, (B j).scale = s) {{N P : ℕ}} (hN : 2 * M + 3 + 3 < 2 * N) (hP : 0 < P)
    (hLP : 2 * L + 1 ≤ P)
    (hE : ∀ a b, |σ a * σ b * (4 * Real.pi * s ^ 3 * ((B a).gradientNodeSum (B b) N P +
      {cert['c_lean']} * (B a).massNodeSum (B b) N P)) - (E a b : ℝ) / 2 ^ {cert['s']}| ≤
        ({cert['eE']} : ℝ) / 2 ^ {cert['s']})
    (hQ : ∀ a b, |(∫ x, ⟪g a x, g b x⟫) - (Q a b : ℝ) / 2 ^ {cert['s']}| ≤
      ({cert['eQ']} : ℝ) / 2 ^ {cert['s']})
    (h : T.weighted {cert['c_lean']}) :
    ‖h + reconstruction (oddField T weight_pos B hs hmem σ)
      (coordinateMap (coordinate T weight_pos g hg) h)‖ ≤ {cert['tGMax_lean']} * ‖h‖ := by
  refine tG_le_odd T weight_pos B hs hmem σ g hg hss hN hP hLP (E₀ := dyadicMatrix E {cert['s']})
    (Q₀ := dyadicMatrix Q {cert['s']}) (isSymm_dyadicMatrix E_symm _) hE hQ (by positivity)
    (cert_tG_of_sandwichCheck tG_check) ?_ h
  have hsq : √(({cert['tG']['gnum']} : ℤ) / 2 ^ {cert['tG']['gamma']} *
      ({cert['c_lean']})⁻¹ : ℝ) ≤ {cert['tGMax_lean']} - 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith

/-- The sign of the determinant: `det (1 + Λ) < 0`. -/
theorem det_neg (hmem : ∀ j, (B j).velocityH1 (hs j) ∈ T.space)
    (hΛ : ∀ i j, |σ j * (∫ x, ⟪g i x, (B j).cartesianVelocity x⟫) +
      (if i = j then 1 else 0) - (X0 i j : ℝ) / 2 ^ {cert['det']['a']}| ≤
        (({frac_lean(cert['det']['eps'])}) : ℝ)) :
    (1 + coordinateMatrix T weight_pos g hg (oddField T weight_pos B hs hmem σ)).det < 0 :=
  det_neg_odd T weight_pos B hs hmem σ g hg det_check hΛ

end {ns}
"""
    return data, checks, final


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--gram", required=True)
    ap.add_argument("--prefix", required=True, help="Lean module and data name, e.g. SyntheticDeterminant")
    ap.add_argument("--namespace", required=True)
    ap.add_argument("--module-root", required=True, help="e.g. NavierStokes.Nonuniqueness.Determinant")
    ap.add_argument("--out-dir", required=True, help="directory of the Lean modules")
    ap.add_argument("--scale", type=int, default=64)
    ap.add_argument("--write", action="store_true")
    a = ap.parse_args()
    g = json.loads(Path(a.gram).read_text())
    m = int(g["m"])
    c = parse(g["c"])
    tGMax = parse(g["tGMax"])
    deltaMax = parse(g["deltaMax"])
    s = a.scale
    E, Q, S, C, X = (mat(g[k]["mid"]) for k in ("energy", "dual", "residual", "cross", "coordinate"))
    rE, rQ, rS, rC, rX = (parse(g[k]["radius"]) for k in ("energy", "dual", "residual", "cross", "coordinate"))
    # symmetric midpoints
    E = [[(E[i][j] + E[j][i]) / 2 for j in range(m)] for i in range(m)]
    Q = [[(Q[i][j] + Q[j][i]) / 2 for j in range(m)] for i in range(m)]
    S = [[(S[i][j] + S[j][i]) / 2 for j in range(m)] for i in range(m)]
    En, Qn, Sn, Cn = (dyadic_round(M, s) for M in (E, Q, S, C))
    En = [[En[min(i, j)][max(i, j)] for j in range(m)] for i in range(m)]
    Qn = [[Qn[min(i, j)][max(i, j)] for j in range(m)] for i in range(m)]
    Sn = [[Sn[min(i, j)][max(i, j)] for j in range(m)] for i in range(m)]
    eE, eQ, eS, eC = (radius_num(r, s) for r in (rE, rQ, rS, rC))
    BE = shift_diag(En, m * eE)
    AQ = shift_diag(Qn, m * eQ)
    BR = shift_diag(residual_gram(Sn, Cn, Qn), m * (eS + 2 * eC + eQ))
    # amplification
    Bf = to_float([[Fr(v, 1 << s) for v in r] for r in BE])
    Af = to_float([[Fr(v, 1 << s) for v in r] for r in AQ])
    wA, VA = np.linalg.eigh(Af)
    sA = VA @ np.diag(np.sqrt(np.clip(wA, 0, None))) @ VA.T
    gstar = float(np.linalg.eigvalsh(sA @ Bf @ sA)[-1])
    gamma = 30
    tG = cert_tG = None
    tcert = sandwich_certificate(BE, AQ, s, gamma, gstar * (1 + 1e-4))
    gE = Fr(tcert["gnum"], 1 << gamma)
    tG_float = 1 + math.sqrt(float(gE / c))
    # residual
    Rf = to_float([[Fr(v, 1 << s) for v in r] for r in BR])
    gRstar = float(np.linalg.eigvalsh(sA @ Rf @ sA)[-1])
    gammaR = 120
    rcert = sandwich_certificate(BR, AQ, s, gammaR, gRstar * (1 + 1e-4))
    gR = Fr(rcert["gnum"], 1 << gammaR)
    delta_float = math.sqrt(float(gR)) / float(c)
    # determinant
    adet = 60
    X0n = [[round((X[i][j] + (1 if i == j else 0)) * (1 << adet)) for j in range(m)] for i in range(m)]
    epsX = Fr(math.ceil((rX + Fr(1, 1 << (adet + 1))) * 10 ** 15) + 1, 10 ** 15)
    dcert = det_certificate(X0n, adet, epsX)
    summary = {"m": m, "c": str(c), "scale": s, "tG": tG_float, "tGMax": float(tGMax),
               "tG_ok": tG_float <= float(tGMax), "gE_star": gstar, "gE": float(gE),
               "tG_min_eig": tcert["min_eig"], "delta": delta_float, "deltaMax": float(deltaMax),
               "delta_ok": delta_float <= float(deltaMax), "gR_star": gRstar, "gR": float(gR),
               "res_min_eig": rcert["min_eig"], "det_float": dcert["det_float"],
               "det_margin": dcert["margin"], "det_ok": dcert["ok"]}
    print(json.dumps(summary, indent=1))
    if not (summary["tG_ok"] and summary["delta_ok"] and summary["det_ok"]):
        print("certificate targets not met", file=sys.stderr)
        sys.exit(1)
    out = {"E": En, "Q": Qn, "S": Sn, "C": Cn, "BAt": tcert["BA"], "Lt": tcert["L"], "dt": tcert["d"],
           "BAr": rcert["BA"], "Lr": rcert["L"], "dr": rcert["d"], "X0": X0n, "Ld": dcert["L"],
           "Ud": dcert["U"], "Pd": dcert["P"]}
    out = {k: ([[str(v) for v in r] for r in M] if isinstance(M[0], list) else [str(v) for v in M])
           for k, M in out.items()}
    meta = {"scale": s, "eE": eE, "eQ": eQ, "eS": eS, "eC": eC,
            "tG": {"gnum": str(tcert["gnum"]), "gamma": gamma, "scale": tcert["scale"]},
            "res": {"gnum": str(rcert["gnum"]), "gamma": gammaR, "scale": rcert["scale"]},
            "det": {"a": adet, "b": dcert["b"], "c": dcert["c"], "f": str(dcert["f"]), "p": str(dcert["p"]),
                    "eps": str(dcert["eps"])},
            "summary": summary, "source": str(Path(a.gram).name)}
    out["meta"] = meta
    outdir = Path(a.out_dir)
    data_rel = f"Data/{a.prefix}.json"
    def lean_num(q):
        q = Fr(q)
        return f"({q.numerator} / {q.denominator} : ℝ)" if q.denominator != 1 else f"({q.numerator} : ℝ)"
    cert = {"s": s, "eE": eE, "eQ": eQ, "eS": eS, "eC": eC, "module_root": a.module_root,
            "c_lean": lean_num(c), "tGMax_lean": lean_num(tGMax), "deltaMax_lean": lean_num(deltaMax),
            "tG": {"gnum": tcert["gnum"], "gamma": gamma}, "res": {"gnum": rcert["gnum"], "gamma": gammaR},
            "det": {"a": adet, "b": dcert["b"], "c": dcert["c"], "f": dcert["f"], "p": dcert["p"],
                    "eps": dcert["eps"]}}
    data_lean, checks_lean, final_lean = write_lean(a.prefix, a.namespace, data_rel, cert, m)
    files = {outdir / data_rel: json.dumps(out, indent=0) + "\n",
             outdir / f"{a.prefix}Data.lean": data_lean,
             outdir / f"{a.prefix}.lean": final_lean}
    for k, text in checks_lean.items():
        files[outdir / f"{a.prefix}{k}.lean"] = text
    if a.write:
        for p, text in files.items():
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text)
            print("wrote", p)
    else:
        bad = [str(p) for p, text in files.items() if not p.is_file() or p.read_text() != text]
        if bad:
            print("differs:", *bad, file=sys.stderr)
            sys.exit(1)
        print("all files reproduced")


if __name__ == "__main__":
    main()
