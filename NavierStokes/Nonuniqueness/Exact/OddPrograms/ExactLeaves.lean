/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowsNear
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.ExactVars
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowsNear

/-!
# The exact leaves of the rows of the residual of a stored odd field

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5, pp. 42-43) computes, at a node `β`, integer rows that
approximate rows of real numbers: the leaves of three row expressions. Which real rows are
they, for a field stored in the authors' layout, where column `0` is in `cos ((2m+1)β)` and the
other columns, the swirl and the pressure are in `sin ((2m+2)β)`?

## The idea

A leaf is a sum over the angular columns `l` of a number that depends on `β` times a fixed row
in `θ`. The number is a first-stage value: the sum over the radial index of the stored
coefficients of the column against a mode family (`stageValue`). There are five transforms of
a column (`StageKind`): its value, its two derivatives in `β`, its quotient by `sin β` and its
quotient by `cos β`. Each is a trigonometric polynomial in `β`, also the quotients, so a leaf
is defined at every `β`: column `0` uses `cos ((2m+1)β)`, its derivatives,
`(cos ((2m+1)β) - cos ((2M+3)β)) / sin β` and `cos ((2m+1)β) / cos β`; the other columns use
`sin ((2m+2)β)`, its derivatives and its two quotients. For column `0` the quotient by `sin β`
is taken after subtracting the last mode; the radial and the polar part enter the residual
together, and their sum vanishes at the origin, so nothing is lost.

The fixed rows in `θ` are level 8's Laurent rows of the angular parts of an odd velocity:
the zonal harmonics of odd degree, their derivatives, the even sines, their derivatives,
quotients by `sin θ` and angular Laplacians, and the odd cosines of the pressure.

With these leaves the three row expressions of the even family (`velExpr0`, `velExpr1`,
`velExpr2`) serve unchanged: the leaves `0, 1, 2` are the field-only part (drift and
Laplacians), `3` to `12` the ten series of the field, `13` to `22` the ten series of the
profile, `23` the row of `2 cos θ`, and the leaves `24, 25, 26`, which the expressions
subtract, hold the eigenvalue term `λ sin β · Φ / cos β` and the pressure gradient, where the
even family has its stored table.

## Main results

Definitions only (scope: all stored odd fields `B`, all profiles `A`, all `λ`, all `β`).

* `columnSum`: the sum of a column of an array against a family of functions of `β`.
* `StageKind`, `firstMode`, `laterMode`, `stageValue`: the five transforms and the first-stage
  values of the three sources (radial, polar, swirl).
* `fieldLaurent`, `fieldValueRow`, `fieldWeightedRow`, `fieldDθRow`, `fieldQuotRow`: the ten
  series of the field on the window `2L`.
* `fieldOnlyRow`: the drift and the Laplacians.
* `massRow`, `pressureGradientRow`: the weighted velocity and the pressure gradient.
* `residualLeaves`: the 27 leaves. The expression of the component `k` is the even family's
  `InverseResidual.velExprOf K k`.

## Relations

The mode families are level 8's and SymLean's: `cosMode`, `cosModeDeriv`
(`Profile/FiniteRank/Odd/RowForms.lean`), `cosModeDeriv2` (`Determinant/FieldLaurent.lean`),
`originQuotientMode` (`ExactCert/EigenResidual/ExactVars.lean`),
`CAS.Analysis.oddCosineQuotient`; `evenMode`, `evenModeDeriv`, `evenModeDeriv2`, `evenModeQuot`
(`EvenResidual/FieldRows.lean`), `pressModeQuot` (`Determinant/ResidualPressure.lean`). The
rows in `θ` are `scalarLaurent`, `polarLaurent`, `polarDerivLaurent`, `swirlLaurent`,
`swirlDerivLaurent`, `pressureLaurent` (`Profile/FiniteRank/Odd/AngularLaurent.lean`),
`swirlDivLaurent`, `swirlLapLaurent` (`Determinant/FieldLaurent.lean`), `pressureDerivLaurent`
(`Determinant/ResidualPressure.lean`); the series of the profile are `profU`, `profW`,
`profDθ`, `profQ` (`Determinant/ResidualLaurent.lean`). The leaves of the even family are
`InverseResidual.opLeaves` (`Exact/InverseResidual/OperatorRowsNear.lean`), with the same
numbering. Level 8's rows for its own odd layout are `Determinant.fieldU`, `fieldW`, `fieldDθ`,
`fieldQ`, `fieldF`; a stored field of this layout differs from it in the family of the columns
`l ≥ 1` and of the swirl. The row program that approximates these leaves is
`RowPrograms.lean` of this folder.

## What stays open

That the entries of `velExprOf K k` (`Exact/InverseResidual/OperatorVelFamily.lean`) at these
leaves are `B.scale ^ 2` times the Laurent row of the table `B.rawResidualTrig A lam k` is not
proved in this module: it is `coeff_velExprOf_residualLeaves` (`ExactRows.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.Eigenpair (angularEigenvalue)
open NavierStokes.Nonuniqueness.FiniteRank (rowCombination cosMode cosModeDeriv scalarLaurent
  polarLaurent polarDerivLaurent swirlLaurent swirlDerivLaurent pressureLaurent)
open NavierStokes.Nonuniqueness.Determinant (cosModeDeriv2 coefU coefD1 coefD2 profU profW
  profDθ profQ swirlDivLaurent swirlLapLaurent pressureDerivLaurent pressModeQuot)
open NavierStokes.Nonuniqueness.EvenResidual (evenMode evenModeDeriv evenModeDeriv2
  evenModeQuot coefNq)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (originQuotientMode)
open CAS.Analysis (oddCosineQuotient)
open NavierStokes.Nonuniqueness.Exact.InverseResidual (twoCosRow)

/-- The sum of the column `l` of an array against a family `κ` of functions of `β`:
`∑_m a_(m l) κ_m(β)`. -/
def columnSum {n L : ℕ} (a : Fin n → Fin L → ℝ) (κ : ℕ → ℝ → ℝ) (l : Fin L) (β : ℝ) : ℝ :=
  ∑ m : Fin n, a m l * κ m β

/-- The five transforms in `β` of a column of a stored odd field: its value, its first and
second derivative, its quotient by `sin β` and its quotient by `cos β`. -/
inductive StageKind where
  /-- The value of the column. -/
  | value
  /-- The derivative in `β`. -/
  | deriv
  /-- The second derivative in `β`. -/
  | deriv2
  /-- The quotient by `sin β`. -/
  | divSin
  /-- The quotient by `cos β`. -/
  | divCos

/-- The mode family of column `0` of the radial and of the polar array of a field with `M`
radial modes under a transform: `cos ((2m+1)β)`, its derivatives,
`(cos ((2m+1)β) - cos ((2M+3)β)) / sin β` and `cos ((2m+1)β) / cos β`, the two quotients as
trigonometric polynomials. -/
def firstMode (M : ℕ) : StageKind → ℕ → ℝ → ℝ
  | .value => cosMode
  | .deriv => cosModeDeriv
  | .deriv2 => cosModeDeriv2
  | .divSin => originQuotientMode M
  | .divCos => oddCosineQuotient

/-- The mode family of the columns `l ≥ 1`, of the swirl and of the pressure under a
transform: `sin ((2m+2)β)`, its derivatives, and its quotients by `sin β` and by `cos β` as
trigonometric polynomials. -/
def laterMode : StageKind → ℕ → ℝ → ℝ
  | .value => evenMode
  | .deriv => evenModeDeriv
  | .deriv2 => evenModeDeriv2
  | .divSin => evenModeQuot
  | .divCos => pressModeQuot

variable {M L N K : ℕ} (B : Eigenpair.CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K)

/-- The first-stage value of the column `l` of the source `c` of a stored odd field under the
transform `t`, at `β`: the radial array (`c = 0`) and the overwritten polar array (`c = 1`)
against the family of column `0` for `l = 0` and against the family of the later columns
otherwise, the swirl array (`c ≥ 2`) against the family of the later columns. -/
def stageValue (c : ℕ) (t : StageKind) (l : Fin L) (β : ℝ) : ℝ :=
  match c with
  | 0 => columnSum B.radial (if (l : ℕ) = 0 then firstMode M t else laterMode t) l β
  | 1 => columnSum B.overwrittenPolar (if (l : ℕ) = 0 then firstMode M t else laterMode t) l β
  | _ => columnSum B.swirl (laterMode t) l β

/-- The Laurent rows on the window `2L` of the angular parts of the three components of an odd
velocity: the zonal harmonic of degree `2l+1` (`c = 0`), the polar angular basis (`c = 1`),
`sin ((2l+2)θ)` (`c ≥ 2`). -/
def fieldLaurent (L : ℕ) (c : ℕ) : Fin L → ℕ → ℝ :=
  match c with
  | 0 => scalarLaurent L
  | 1 => polarLaurent L
  | _ => swirlLaurent L

/-- The row at `β` of the velocity table of the source `c`. -/
def fieldValueRow (c : ℕ) (β : ℝ) : ℕ → ℝ :=
  rowCombination (stageValue B c .value · β) (fieldLaurent L c)

/-- The row at `β` of the weighted derivative `cos β ∂_β U - sin β U` of the velocity table of
the source `c`. -/
def fieldWeightedRow (c : ℕ) (β : ℝ) : ℕ → ℝ :=
  rowCombination (fun l ↦ Real.cos β * stageValue B c .deriv l β -
    Real.sin β * stageValue B c .value l β) (fieldLaurent L c)

/-- The row at `β` of the derivative in `θ` of the velocity table of the source `c`. The
derivative of the zonal harmonic is minus the polar angular basis. -/
def fieldDθRow (c : ℕ) (β : ℝ) : ℕ → ℝ :=
  match c with
  | 0 => rowCombination (fun l ↦ -stageValue B 0 .value l β) (polarLaurent L)
  | 1 => rowCombination (stageValue B 1 .value · β) (polarDerivLaurent L)
  | _ => rowCombination (stageValue B 2 .value · β) (swirlDerivLaurent L)

/-- The row at `β` of the swirl table divided by `sin θ`. -/
def fieldQuotRow (β : ℝ) : ℕ → ℝ :=
  rowCombination (stageValue B 2 .value · β) (swirlDivLaurent L)

/-- The row at `β` of the field-only part of the residual of the source `c`: the drift and the
radial Laplacian through the node constants `coefU`, `coefD1`, `coefD2`, and the angular
Laplacian through the quotients by `sin β`, with the constant `coefNq`. With
`μ_l = (2l+1)(2l+2)` the angular Laplacian couples the radial and the polar source:
`(μ_l + 2) F_l + 2 μ_l G_l` on the zonal harmonics and `μ_l G_l + 2 F_l` on the polar basis. -/
def fieldOnlyRow (c : ℕ) (β : ℝ) : ℕ → ℝ :=
  match c with
  | 0 => rowCombination (fun l ↦ coefU B.scale β * stageValue B 0 .value l β +
      coefD1 B.scale β * stageValue B 0 .deriv l β +
      coefD2 B.scale β * stageValue B 0 .deriv2 l β +
      coefNq B.scale β * -((angularEigenvalue l + 2) * stageValue B 0 .divSin l β +
        2 * angularEigenvalue l * stageValue B 1 .divSin l β)) (scalarLaurent L)
  | 1 => rowCombination (fun l ↦ coefU B.scale β * stageValue B 1 .value l β +
      coefD1 B.scale β * stageValue B 1 .deriv l β +
      coefD2 B.scale β * stageValue B 1 .deriv2 l β +
      coefNq B.scale β * -(angularEigenvalue l * stageValue B 1 .divSin l β +
        2 * stageValue B 0 .divSin l β)) (polarLaurent L)
  | _ => rowCombination (fun l ↦ coefU B.scale β * stageValue B 2 .value l β +
      coefD1 B.scale β * stageValue B 2 .deriv l β +
      coefD2 B.scale β * stageValue B 2 .deriv2 l β) (swirlLaurent L) +
    coefNq B.scale β • rowCombination (stageValue B 2 .divSin · β) (swirlLapLaurent L)

/-- The row at `β` of the weighted velocity `sin β · U / cos β` of the source `c`, the factor
of the eigenvalue in the residual table. -/
def massRow (c : ℕ) (β : ℝ) : ℕ → ℝ :=
  rowCombination (fun l ↦ Real.sin β * stageValue B c .divCos l β) (fieldLaurent L c)

/-- The row at `β` of the component `c` of the weighted gradient of the stored pressure, which
is in `sin ((2m+2)β) cos ((2l+1)θ)`: `(sin β cos β ∂_β P - sin² β P) / s` on the odd cosines
for the radial component, `∂_θ P / s` for the polar one, zero for the azimuthal one. -/
def pressureGradientRow (c : ℕ) (β : ℝ) : ℕ → ℝ :=
  match c with
  | 0 => (1 / B.scale) • rowCombination (fun l ↦
      Real.sin β * Real.cos β * columnSum B.pressure evenModeDeriv l β -
        Real.sin β ^ 2 * columnSum B.pressure evenMode l β) (pressureLaurent L)
  | 1 => (1 / B.scale) • rowCombination (columnSum B.pressure evenMode · β)
      (pressureDerivLaurent L)
  | _ => 0

/-- **The exact leaves** of the row expressions of the residual `L_A v - λ v - ∇q` of the
stored odd field `B` at the profile `A`, at `β`. `0, 1, 2`: `B.scale ^ 2` times the field-only
parts; `3` to `12`: the ten series of the field (values, weighted derivatives, derivatives in
`θ`, the swirl quotient); `13` to `22`: the ten series of the profile; `23`: the row of
`2 cos θ`; `24, 25, 26`: `B.scale ^ 2` times the eigenvalue term plus the pressure gradient,
which the expressions subtract. The numbering is that of the even family
(`InverseResidual.opLeaves`). -/
def residualLeaves (lam β : ℝ) : ℕ → ℕ → ℝ
  | 0 => B.scale ^ 2 • fieldOnlyRow B 0 β
  | 1 => B.scale ^ 2 • fieldOnlyRow B 1 β
  | 2 => B.scale ^ 2 • fieldOnlyRow B 2 β
  | 3 => fieldValueRow B 0 β
  | 4 => fieldValueRow B 1 β
  | 5 => fieldValueRow B 2 β
  | 6 => fieldWeightedRow B 0 β
  | 7 => fieldWeightedRow B 1 β
  | 8 => fieldWeightedRow B 2 β
  | 9 => fieldDθRow B 0 β
  | 10 => fieldDθRow B 1 β
  | 11 => fieldDθRow B 2 β
  | 12 => fieldQuotRow B β
  | 13 => profU A 0 β
  | 14 => profU A 1 β
  | 15 => profU A 2 β
  | 16 => profW A 0 β
  | 17 => profW A 1 β
  | 18 => profW A 2 β
  | 19 => profDθ A 0 β
  | 20 => profDθ A 1 β
  | 21 => profDθ A 2 β
  | 22 => profQ A β
  | 23 => twoCosRow
  | 24 => B.scale ^ 2 • (lam • massRow B 0 β + pressureGradientRow B 0 β)
  | 25 => B.scale ^ 2 • (lam • massRow B 1 β + pressureGradientRow B 1 β)
  | 26 => B.scale ^ 2 • (lam • massRow B 2 β + pressureGradientRow B 2 β)
  | _ => 0

end NavierStokes.Nonuniqueness.Exact.OddPrograms
