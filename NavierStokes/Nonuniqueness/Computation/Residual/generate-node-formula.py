#!/usr/bin/env python3
"""Generate the Lean module of the residual node formula (Profile/ResidualNodeFormula.lean).

The three residual components at a node are polynomials (`eval_residualTrig_zero/one/two`) in
30 variables: sin β, cos β, sin θ, cos θ (indices 0-3) and the 26 factor values (4-29, order of
FACTORS below), with κ₁ = 1/s and κ₂ = 1/s². For the scale s = 22 the script writes
* `residualFormula c κ₁ κ₂ y`: the formula, transcribed from ResidualFactors;
* `residualMonomials c`: the expanded polynomial 968 · formula (κ₁ = 1/22, κ₂ = 1/484) as a
  list of integer monomials (for the perturbation bound `pairPolyErr`);
* `residualPair c x`: straight-line code on pairs of naturals for the integer polynomial
  968 · 2^D · formula(x_v / 2^scale_v), scales 62 (trig) and 244 (factors), with products of
  sin β and cos β grouped so that the kernel shares them between nodes.
Usage: generate-node-formula.py [--write] (default: compare with the module).
"""
import os
import sys
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "..", "Profile", "ResidualNodeFormula.lean")
TRIG = ["sb", "cb", "st", "ct"]
FACTORS = ["U0", "dbU0", "dbbU0", "dtU0", "qU0", "dtqU0", "RDD", "dtRDD",
           "U1", "dbU1", "dbbU1", "dtU1", "PDD", "dtPDD", "dttPDD",
           "U2", "dbU2", "dbbU2", "dtU2", "SD", "SDD", "dtSDD", "dttSDD",
           "P", "dbP", "dtP"]
NAMES = TRIG + FACTORS
SCALE_TRIG, SCALE_FACTOR, DEN = 62, 244, 968
syms = sp.symbols(NAMES)
V = dict(zip(NAMES, syms))
k1, k2 = sp.symbols("k1 k2")
globals().update(V)


def formulas():
    s = V
    r0 = (-sp.Rational(1, 2) * (sb*cb*U0 + sb**2*dbU0)
          + k1 * (sb*cb*U0*(cb*dbU0 - sb*U0) + cb*(U1*dtU0 - U1*U1 - U2*U2))
          - k2 * (-3*sb*cb**3*U0 + (2*cb**4 - 2*sb**2*cb**2)*dbU0 + sb*cb**3*dbbU0)
          - k2 * cb * (2*ct*RDD + st*dtRDD - 2*qU0 - 4*ct*PDD - 2*st*dtPDD)
          - k1 * (sb*cb*dbP - sb**2*P))
    r1 = (-sp.Rational(1, 2) * (sb*cb*U1 + sb**2*dbU1)
          + k1 * (sb*cb*U0*(cb*dbU1 - sb*U1) + cb*(U1*dtU1 + U1*U0 - ct*U2*SD))
          - k2 * (-3*sb*cb**3*U1 + (2*cb**4 - 2*sb**2*cb**2)*dbU1 + sb*cb**3*dbbU1)
          - k2 * cb * (-2*st*PDD + 3*ct*dtPDD + st*dttPDD + 2*dtqU0)
          - k1 * dtP)
    r2 = (-sp.Rational(1, 2) * (sb*cb*U2 + sb**2*dbU2)
          + k1 * (sb*cb*U0*(cb*dbU2 - sb*U2) + cb*(U1*dtU2 + U2*U0 + ct*SD*U1))
          - k2 * (-3*sb*cb**3*U2 + (2*cb**4 - 2*sb**2*cb**2)*dbU2 + sb*cb**3*dbbU2)
          - k2 * cb * (-2*st*SDD + 3*ct*dtSDD + st*dttSDD))
    return [r0, r1, r2]


# Lean transcription of the formulas, with y v for the variables
LEAN = [
"""-(1 / 2) * (sb * cb * U0 + sb ^ 2 * dbU0) +
      κ₁ * (sb * cb * U0 * (cb * dbU0 - sb * U0) + cb * (U1 * dtU0 - U1 * U1 - U2 * U2)) -
      κ₂ * (-3 * sb * cb ^ 3 * U0 + (2 * cb ^ 4 - 2 * sb ^ 2 * cb ^ 2) * dbU0 +
        sb * cb ^ 3 * dbbU0) -
      κ₂ * cb * (2 * ct * RDD + st * dtRDD - 2 * qU0 - 4 * ct * PDD - 2 * st * dtPDD) -
      κ₁ * (sb * cb * dbP - sb ^ 2 * P)""",
"""-(1 / 2) * (sb * cb * U1 + sb ^ 2 * dbU1) +
      κ₁ * (sb * cb * U0 * (cb * dbU1 - sb * U1) + cb * (U1 * dtU1 + U1 * U0 - ct * U2 * SD)) -
      κ₂ * (-3 * sb * cb ^ 3 * U1 + (2 * cb ^ 4 - 2 * sb ^ 2 * cb ^ 2) * dbU1 +
        sb * cb ^ 3 * dbbU1) -
      κ₂ * cb * (-2 * st * PDD + 3 * ct * dtPDD + st * dttPDD + 2 * dtqU0) -
      κ₁ * dtP""",
"""-(1 / 2) * (sb * cb * U2 + sb ^ 2 * dbU2) +
      κ₁ * (sb * cb * U0 * (cb * dbU2 - sb * U2) + cb * (U1 * dtU2 + U2 * U0 + ct * SD * U1)) -
      κ₂ * (-3 * sb * cb ^ 3 * U2 + (2 * cb ^ 4 - 2 * sb ^ 2 * cb ^ 2) * dbU2 +
        sb * cb ^ 3 * dbbU2) -
      κ₂ * cb * (-2 * st * SDD + 3 * ct * dtSDD + st * dttSDD)""",
]


def scale(var):
    return SCALE_TRIG if str(var) in TRIG else SCALE_FACTOR


def main():
    rs = formulas()
    polys = []
    for r in rs:
        e = sp.expand(DEN * r.subs({k1: sp.Rational(1, 22), k2: sp.Rational(1, 484)}))
        polys.append(sp.Poly(e, *syms))
    D = max(sum(scale(syms[i]) * d for i, d in enumerate(m)) for P in polys for m in P.monoms())
    out = []
    out.append(HEADER.replace("@D@", str(D)))
    # variable abbreviations
    for c in range(3):
        used = [n for n in NAMES if __import__("re").search(r"\b" + n + r"\b", LEAN[c])]
        letv = "\n".join(f"  let {n} := y {i}" for i, n in enumerate(NAMES) if n in used)
        out.append(f"""/-- The residual component `{c}` at a node, in the variables `y 0, …, y 29`. -/
noncomputable def residualFormula{c} (κ₁ κ₂ : ℝ) (y : ℕ → ℝ) : ℝ :=
{letv}
  ({LEAN[c]})
""")
    for c, P in enumerate(polys):
        mons = []
        for m, coef in P.terms():
            vs = []
            for i, d in enumerate(m):
                vs += [i] * d
            neg = "true" if coef < 0 else "false"
            mons.append(f"⟨{neg}, {abs(int(coef))}, {vs}⟩")
        body = ",\n    ".join(mons)
        out.append(f"""/-- The integer polynomial `968 ·` component `{c}` at scale `22`, as monomials. -/
def residualMonomials{c} : List PairMonomial :=
  [{body}]
""")
    # straight-line pair code: group by the monomial in (st, ct, factors); coefficient polynomial in sb, cb
    for c, P in enumerate(polys):
        groups = {}
        for m, coef in P.terms():
            key = m[2:]
            groups.setdefault(key, []).append((m[0], m[1], int(coef)))
        lines = []
        tnames = []
        for g, (key, lst) in enumerate(groups.items()):
            sc = sum(scale(syms[i + 2]) * d for i, d in enumerate(key))
            bnames = []
            for h, (a, b, coef) in enumerate(lst):
                shift = D - sc - SCALE_TRIG * (a + b)
                cst = (f"(0, {abs(coef)} * 2 ^ {shift})" if coef < 0
                       else f"({abs(coef)} * 2 ^ {shift}, 0)")
                nm = f"b{g}_{h}"
                lines.append(f"  let {nm} : ℕ × ℕ := {cst}")
                for step, v in enumerate([0] * a + [1] * b):
                    lines.append(f"  let {nm}m{step} := pairMul {nm} (x {v})")
                    nm = f"{nm}m{step}"
                bnames.append(nm)
            acc = bnames[0]
            for h, bn in enumerate(bnames[1:]):
                nm = f"b{g}s{h}"
                lines.append(f"  let {nm} := pairAdd {acc} {bn}")
                acc = nm
            expr = acc
            for i, d in enumerate(key):
                for _ in range(d):
                    expr = f"pairMul {wrap(expr)} (x {i + 2})"
            nm = f"t{g}"
            lines.append(f"  let {nm} := {expr}")
            tnames.append(nm)
        acc = tnames[0]
        for h, tn in enumerate(tnames[1:]):
            nm = f"s{h}"
            lines.append(f"  let {nm} := pairAdd {acc} {tn}")
            acc = nm
        lines.append(f"  {acc}")
        body = "\n".join(lines)
        out.append(f"""/-- Straight-line pair code for `968 · 2 ^ {D}` times component `{c}`, with the variables `x v`
on the scales `2 ^ 62` (`v < 4`) and `2 ^ 244`. -/
def residualPair{c} (x : ℕ → ℕ × ℕ) : ℕ × ℕ :=
{body}
""")
    for c in range(3):
        out.append(f"""theorem pairPolyValue_residualMonomials{c} (y : ℕ → ℝ) :
    pairPolyValue residualMonomials{c} y = 968 * residualFormula{c} (1 / 22) (1 / 484) y := by
  simp only [pairPolyValue, residualMonomials{c}, residualFormula{c}, PairMonomial.sign, List.map,
    List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.cond_false,
    Bool.cond_true]
  push_cast
  ring

set_option exponentiation.threshold 1024 in
/-- The pair code of component `{c}` evaluates the integer polynomial: its value is
`968 · 2 ^ {D}` times the component at the scaled variables. -/
theorem pairValue_residualPair{c} (x : ℕ → ℕ × ℕ) :
    ((pairValue (residualPair{c} x) : ℤ) : ℝ) = 968 * 2 ^ {D} * residualFormula{c} (1 / 22) (1 / 484)
      (fun v ↦ (pairValue (x v) : ℝ) / 2 ^ (if v < 4 then 62 else 244)) := by
  simp only [residualPair{c}, pairValue_pairAdd, pairValue_pairMul]
  simp only [residualFormula{c}, pairValue]
  norm_num
  ring
""")
    out.append(FOOTER)
    text = "\n".join(out)
    if "--write" in sys.argv:
        open(OUT, "w").write(text)
        print(f"wrote {OUT} (D = {D}, monomials {[len(P.terms()) for P in polys]})")
        return
    if not os.path.exists(OUT) or open(OUT).read() != text:
        print("ResidualNodeFormula.lean differs from the generator")
        sys.exit(1)
    print("ResidualNodeFormula.lean agrees with the generator")


def wrap(e):
    return e if e.startswith("(") else f"({e})"


HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import CAS.Numerics.PairPolynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The residual at a node as a polynomial

Written by `Computation/Residual/generate-node-formula.py`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics
"""
FOOTER = """end NavierStokes.SpectralProfile
"""

if __name__ == "__main__":
    main()
