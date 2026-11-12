#!/usr/bin/env python3
"""Write the determinant modules of a shifted family.

From the certificate `Data/TAG/det-certificate.json` of `../Determinant/det-neg-certificate.py`
(with `--scale 4`, and `--negate` for `Upper`), for the family TAG of `Eigenvalue/Shifted/TAG/`:

- `TAG/DetData.lean`: the numerators `X₀` and the factors `L`, `U`, `P` of the check, read from the
  certificate during elaboration;
- `TAG/Determinant.lean`: the bound of the total of the ball cross kernel, the centres `detLc` of
  the ball cross integrals and their enclosures `velCross_hL`, the determinant check
  `det_sign_check` and the fit `detFitOk_eq` (`cega [fast]`), and the sign of the determinant of
  `1 + Λ` for the frozen fields of the family with the weights `4 κ_j`: negative for `Lower`
  (`det_neg`), positive for `Upper` (`det_pos`, the check runs on `-(1 + Λ)`).

Usage (from the repository root):
  python3 NavierStokes/Nonuniqueness/Computation/Shifted/det-modules.py --tag TAG
"""
import argparse, json
from fractions import Fraction as Fr
from pathlib import Path

HDR = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

"""
ap = argparse.ArgumentParser()
ap.add_argument('--tag', required=True, choices=['Lower', 'Upper'])
tag = ap.parse_args().tag
low = tag.lower()
neg = tag == 'Upper'
here = Path(__file__).resolve().parent
cert = json.loads((here / 'Data' / tag / 'det-certificate.json').read_text())
M = f'NavierStokes.Nonuniqueness.Eigenvalue.Shifted.{tag}'
NS = f'NavierStokes.Nonuniqueness.Shifted.{tag}'
out = Path('NavierStokes/Nonuniqueness/Eigenvalue/Shifted') / tag
src = f"../../../Computation/Shifted/Data/{tag}/det-certificate.json"
what = '-(1 + Λ⁰)' if neg else '1 + Λ⁰'

tables = "".join(f"""
/-- The table `{n}` of the certificate data. -/
def det{n}Rows : Array (Array Int) :=
  json_data% (include_str "{src}") "{n}"

/-- {doc} -/
def det{n} (i j : Fin 25) : ℤ := (det{n}Rows.getD i.val #[]).getD j.val 0
""" for n, doc in [('X0', f'The numerators at `2^-40` of `{what}`.'),
                   ('L', 'The lower factor of the determinant check.'),
                   ('U', 'The upper factor of the determinant check.'),
                   ('P', 'The product of the factors of the determinant check.')])
(out / 'DetData.lean').write_text(HDR + f"""public import CAS.Numerics.Json
public import Mathlib.Data.Matrix.Basic

/-!
# Data of the determinant certificate of the {low} family

Integer tables written by `Computation/Determinant/det-neg-certificate.py`: the numerators `X₀` at
`2^-40` of the matrix `{what}`, `Λ⁰ = 4 κ κ Lc` with the centres `Lc` of the ball cross integrals
of the frozen fields of the family, and the factors `L`, `U` and the product `P` of the
determinant check `detSignCheck`. Written by `Computation/Shifted/det-modules.py`.
-/

@[expose] public section

namespace {NS}
{tables}
end {NS}
""")


def q(x):
    x = Fr(x[0], x[1])
    return f"({x.numerator} / {x.denominator})" if x.denominator != 1 else f"{x.numerator}"


eps = Fr(*cert['eps'])
f, p = Fr(*cert['f']), Fr(*cert['p'])
X = "(fun i j ↦ -detX0 i j)" if neg else "detX0"
fitx = "-((detX0 i j : ℝ) / 2 ^ 40)" if neg else "(detX0 i j : ℝ) / 2 ^ 40"
fitcast = """
  have e : ((-detX0 i j : ℤ) : ℝ) / 2 ^ 40 = -((detX0 i j : ℝ) / 2 ^ 40) := by
    push_cast
    ring
  rw [← e]""" if neg else ""
if neg:
    final = f"""/-- **The determinant at the upper endpoint is positive**: `det (1 + Λ) > 0` for the frozen fields
of the {low} family with the weights `4 κ_j`. -/
theorem det_pos :
    0 < (1 + Determinant.coordinateMatrix oddTests energyWeight_pos oddDualField
      memLp_oddDualField (determinantField family.frozenField family.frozenField_scale_eq
        fun j ↦ 4 * oddDualWeight j)).det :=
  det_pos_of_ball family.frozenField family.frozenField_scale_eq (c := 4) (by norm_num)
    (fun j ↦ by norm_num) det_sign_check velCross_hL det_hfit"""
else:
    final = f"""/-- **The determinant at the lower endpoint is negative**: `det (1 + Λ) < 0` for the frozen fields
of the {low} family with the weights `4 κ_j`. -/
theorem det_neg :
    (1 + Determinant.coordinateMatrix oddTests energyWeight_pos oddDualField memLp_oddDualField
      (determinantField family.frozenField family.frozenField_scale_eq
        fun j ↦ 4 * oddDualWeight j)).det < 0 :=
  det_neg_of_ball family.frozenField family.frozenField_scale_eq (c := 4) (by norm_num)
    (fun j ↦ by norm_num) det_sign_check velCross_hL det_hfit"""
(out / 'Determinant.lean').write_text(HDR + f"""public import NavierStokes.Nonuniqueness.Eigenvalue.CoordinateField
public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossGram
public import {M}.VelData
public import {M}.VelCrossTotal
public import {M}.DetData
public import PDE.Numerics.Certificates.DeterminantSign

/-!
# The sign of the determinant of the {low} family

The ball cross integrals `∫_{{B(0,32)}} ⟪Q ψ̄_i, F_j⟫` of the frozen fields `F_j` of the {low}
family are within `Ball.velCrossRadius` of the centres `detLc = -512 velCrossCenterNum / 2^60`
(`velCross_hL`: `Ball.abs_integral_ball_velCross_sub_le_center` with the velocity data
`isVelData`, the flags and the total of the nodes of the rule and the bound
`velCrossTotal_bound`). The numerators `X₀` of `{what}` pass the determinant check
(`det_sign_check`, `f = {float(f):.3g}`, `p = {float(p):.7g}`, `ε = {float(eps):.6g}`) and fit the
centres over the ranges `[4 ampKLo, 4 ampKHi]` of the weights `4 κ_i κ_j` (`detFitOk_eq`), so
**`{'det_pos' if neg else 'det_neg'}`**. Written by `Computation/Shifted/det-modules.py`.
-/

@[expose] public noncomputable section

namespace {NS}

open CAS.Numerics NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Eigenvalue
open NavierStokes.Nonuniqueness.Ball (velCrossRadius velCrossCenterNum)
open scoped RealInnerProductSpace

/-- The rational parts of the weighted pair sums of the family are at most `2^180`. -/
theorem velCrossTotal_bound : ∀ k < 625, |signedSlot 256 (2 * k) velCrossTotalLit| ≤ 2 ^ 180 := by
  decide +kernel

/-- The centres of the ball cross integrals `∫_{{B(0,32)}} ⟪Q ψ̄_i, F_j⟫`. -/
def detLc (i j : Fin 25) : ℚ := -512 * ((velCrossCenterNum velCrossTotalLit i j : ℚ) / 2 ^ 60)

/-- **The enclosures of the ball cross integrals.** -/
theorem velCross_hL (i j : Fin 25) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪Determinant.compensatedOddEigenfunction publishedCompensation i x,
          (family.frozenField j).cartesianVelocity x⟫) - (detLc i j : ℝ)| ≤
      (velCrossRadius : ℝ) := by
  have h := Ball.abs_integral_ball_velCross_sub_le_center isVelData velCrossFlags velCrossTotal
    velCrossTotal_bound i j.isLt
  have e : family.frozenField j = (-Ball.eigenvectorNormalization) • family.fieldN j := by
    rw [TableFamily.fieldN_eq _ j.isLt]
    rfl
  have hc : (detLc i j : ℝ) = -512 * ((velCrossCenterNum velCrossTotalLit i j : ℝ) / 2 ^ 60) := by
    unfold detLc
    push_cast
    ring
  rw [e, hc]
  exact h

/-- The fit radius `ε` of the determinant check. -/
def detEps : ℚ := {q(cert['eps'])}

/-- The determinant certificate. -/
theorem det_sign_check :
    detSignCheck detX0 detL detU detP 40 {cert['b']} {cert['c']} {q(cert['f'])} {q(cert['p'])}
      detEps = true := by
  cega [fast]

/-- The fit of `X₀` over the range of the products of the weights. -/
theorem detFitOk_eq : ballFitOk {X} 40 detLc 4 velCrossRadius detEps = true := by
  cega [fast]

/-- The fit of the determinant check to the cross enclosures. -/
theorem det_hfit (i j : Fin 25) :
    max |((4 * ampKLo i j : ℚ) : ℝ) * (detLc i j : ℝ) - ({fitx} -
        (if i = j then 1 else 0))| |((4 * ampKHi i j : ℚ) : ℝ) * (detLc i j : ℝ) -
          ({fitx} - (if i = j then 1 else 0))| +
      ((4 * ampKHi i j : ℚ) : ℝ) * (velCrossRadius : ℝ) ≤ (detEps : ℝ) := by{fitcast}
  exact ballFitOk_spec detFitOk_eq i j

{final}

end {NS}
""")
print('wrote', out)
