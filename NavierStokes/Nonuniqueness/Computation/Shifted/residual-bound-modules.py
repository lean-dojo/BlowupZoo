#!/usr/bin/env python3
"""Write the residual bound modules of a shifted family.

From the sandwich certificate `Data/TAG/residual-certificate.json` of `residual-certificate.py`,
for the family TAG of `Eigenvalue/Shifted/TAG/`:

- `TAG/ResidualSandwichData.lean`: the midpoints `A`, the product `R Q` and the `LDLᵀ` factor of
  the sandwich certificate, read from the certificate during elaboration;
- `TAG/Residual.lean`: the checks of the midpoints (`resA_midpointsOk`), of their symmetry, of the
  sandwich certificate and of the bound `δ` (`cega [fast]`), and the residual bound of the frozen
  fields of the family with the weights `4 κ_j` at the shift of the family (`residual_le`), from
  `Shifted.shiftedResidual_pairing_le_of_certificate` with the Gram enclosure and the weighted
  radii of `TAG/ResidualCertificate.lean` and the remainder fields of `TAG/Remainder.lean`.

`δ` is the bound `delta` of the certificate, `√g / ω` (`g = gnum / 2^40`, `ω = 493/1000`)
rounded up at `10^-5`.

Usage (from the repository root):
  python3 NavierStokes/Nonuniqueness/Computation/Shifted/residual-bound-modules.py --tag TAG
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
SHIFT = {'Lower': '21 / 200', 'Upper': '3 / 25'}
OMEGA = Fr(493, 1000)

ap = argparse.ArgumentParser()
ap.add_argument('--tag', required=True, choices=sorted(SHIFT))
tag = ap.parse_args().tag
low = tag.lower()
here = Path(__file__).resolve().parent
cert = json.loads((here / 'Data' / tag / 'residual-certificate.json').read_text())
assert cert['gamma'] == 40
g = Fr(cert['gnum'], 2 ** 40)
delta = Fr(cert['delta'])
assert g <= (delta * OMEGA) ** 2
M = f'NavierStokes.Nonuniqueness.Eigenvalue.Shifted.{tag}'
NS = f'NavierStokes.Nonuniqueness.Shifted.{tag}'
out = Path('NavierStokes/Nonuniqueness/Eigenvalue/Shifted') / tag
src = f"../../../Computation/Shifted/Data/{tag}/residual-certificate.json"

tables = "".join(f"""
/-- The table `{n}` of the certificate data. -/
def res{n}Rows : Array (Array Int) :=
  json_data% (include_str "{src}") "{n}"

/-- {doc} -/
def res{n} (i j : Fin 25) : ℤ := (res{n}Rows.getD i.val #[]).getD j.val 0
""" for n, doc in [('A', 'The midpoints at `2^-60` of the weighted residual Gram of the fields less '
                         'their tables.'),
                   ('RQ', 'The product `R Q` of the sandwich certificate.'),
                   ('L', 'The `LDLᵀ` factor of the sandwich certificate.')])
(out / 'ResidualSandwichData.lean').write_text(HDR + f"""public import CAS.Numerics.Json
public import Mathlib.Data.Matrix.Basic

/-!
# Data of the residual certificate of the {low} family

Integer tables written by `Computation/Shifted/residual-certificate.py`: the midpoints `A` at
`2^-60` of the weighted residual Gram `16 κ_a κ_b 22³ gramCenter a b / 2^80` of the stored fields
less their tables, and the product `R Q` and the `LDLᵀ` factor of the sandwich certificate
`g R - R Q R ⪰ 0` of the split matrix `R`. Written by
`Computation/Shifted/residual-bound-modules.py`.
-/

@[expose] public section

namespace {NS}
{tables}
/-- The table `d` of the certificate data. -/
def resDRow : Array Nat :=
  json_data% (include_str "{src}") "d"

/-- The diagonal of the `LDLᵀ` factor. -/
def resD (i : Fin 25) : ℕ := resDRow.getD i.val 0

end {NS}
""")

eps = Fr(cert['epsANum'], 2 ** 60)
(out / 'Residual.lean').write_text(HDR + f"""public import {M}.ResidualCertificate
public import {M}.ResidualSandwichData
public import {M}.Remainder
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualBound

/-!
# The residual bound of the {low} family

The residual of the frozen fields of the {low} family (shift `μ = {SHIFT[tag]}`) with the
weights `4 κ_j`, from `Shifted.shiftedResidual_pairing_le_of_certificate`: the Gram enclosure of
the residuals of the stored fields less their tables `Q` (`residualCertificate_checked`,
`dataRow_table`), the weighted radii at most `resEpsA` (`res_hεA`), the remainder fields of the
tables (`integral_norm_remainderField_sq_le`), the midpoints `resA` within `2^-50` of the
weighted centers (`resA_midpointsOk`, symmetric by `resA_symm`), `εA = resEpsANum / 2^60`
(`≈ {float(eps):.3e}`), the sandwich certificate with `g = resG / 2^40` (`res_sandwich_check`)
and `√g / ω ≤ resDelta = {delta.numerator} / {delta.denominator}` (`res_deltaOk`), so
**`residual_le`**. Written by `Computation/Shifted/residual-bound-modules.py`.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open scoped Sobolev RealInnerProductSpace Matrix

namespace {NS}

open NavierStokes.Selfsimilar NavierStokes.Nonuniqueness.Eigenvalue CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (shiftDiagNumerator)

/-- The numerator at `2^-60` of the bound `εA` of the midpoints of the weighted residual Gram. -/
def resEpsANum : ℤ := {cert['epsANum']}

/-- The numerator at `2^-40` of the constant `g` of the sandwich certificate. -/
def resG : ℤ := {cert['gnum']}

/-- The residual bound `δ ≥ √g / ω`. -/
def resDelta : ℚ := {delta.numerator} / {delta.denominator}

/-- The midpoints `resA` of the weighted centers. -/
theorem resA_midpointsOk : midpointsOk residualCertificate resA = true := by
  cega [fast]

/-- The midpoints are symmetric. -/
theorem resA_symm : ∀ i j, resA i j = resA j i := by
  cega [fast]

/-- The sandwich certificate of the split matrix. -/
theorem res_sandwich_check :
    sandwichCheck (shiftDiagNumerator ampQ ((25 : ℕ) * ampEQ)) (splitNumerator resA resEpsANum)
      resRQ resL resD resG 30 63 40 0 = true := by
  cega [fast]

/-- The bound `√g / ω ≤ resDelta`. -/
theorem res_deltaOk : deltaOk resG resDelta = true := by
  cega [fast]

/-- **The residual of the {low} family**: the residual bound of the frozen fields of the family
with the weights `4 κ_j` at the shift `{SHIFT[tag]}`, the hypothesis of
`exists_unstable_eigen_mem_Ioo_of_fields`. -/
theorem residual_le :
    ∃ p : ℝ, ∀ h x : oddTests.weighted Frozen.energyWeight,
      |⟪∑ j, oddCoordinates oddTests energyWeight_pos h j •
          (massField (shiftedResidual family.frozenField shiftedWeight ({SHIFT[tag]}) p j)
            (memLp_shiftedResidual family.frozenField family.frozenField_scale_eq
              shiftedWeight ({SHIFT[tag]}) p j) -
            massField (oddDualField j) (memLp_oddDualField j)),
        oddTests.weightedMass energyWeight_pos x⟫| ≤ (resDelta : ℝ) * ‖h‖ * ‖x‖ :=
  shiftedResidual_pairing_le_of_certificate residualCertificate residualCertificate_checked
    dataRow_table (fun a ↦ integral_norm_remainderField_sq_le a.isLt) resA_midpointsOk resA_symm
    res_hεA (by norm_num [resEpsA, resEpsANum]) res_sandwich_check res_deltaOk

end {NS}
""")
print(tag, 'g', float(g), 'delta', delta, float(delta), 'epsA', float(eps))
