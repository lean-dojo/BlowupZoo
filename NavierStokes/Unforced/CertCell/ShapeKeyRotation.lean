/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeStatements
public import PDE.Analysis.Complex.Exponential

/-!
# The key fields under rotations about the axis

A rotation about the third axis keeps `‖y‖` and `y₂`, hence the chart coordinates, and off the axis
it adds `φ` to the angle `θ`. `Breakdown.CertCell.GivenShape.keyRotation` proves `KeyRotation`: for
a key `κ` of valid field data, `keyVector P κ (D.amp κ) σ (axialRot φ y)` is `exp(i k φ)` times
`rotateVec φ (keyVector P κ (D.amp κ) σ y)`, with `k = labelAzimuth P.azimuthOrder κ.label`. On the
axis it is checked by hand, with `lowOrder ≥ 1` when `κ.label.1 ≠ 0`.
`NavierStokes.Unforced.CertCell.ShapeFieldClass`, `NavierStokes.Unforced.CertCell.ShapeFieldModes`
and three other modules use it.

## Motivation

The modes of the cell layer are Fourier coefficients in the angle of rotation about the third
axis. To compute them for a field given by shape data, one needs the behaviour of each key
field under such a rotation. This module proves that a key field is an eigenfunction: the
rotation multiplies it by a phase. It serves the shape step of the cell layer
(question `unforced`).

## The idea

Let `ρ_φ` be the rotation by the angle `φ` about the third axis (`axialRot φ`). It keeps `‖y‖`
and `y₂`, so it keeps the chart coordinates `(t, x)` and the reduced components. Off the axis
it adds `φ` to the angle `θ`, so the phase `exp(i k θ)` of a key gains the factor `exp(i k φ)`,
with `k` the angular wavenumber of the key. The three frame vectors at `ρ_φ y` are the rotated
frame vectors at `y`. Hence `keyVector(ρ_φ y) = exp(i k φ) ρ_φ keyVector(y)`. On the axis the
angle is not defined and the point is fixed, so the case is checked by hand: there the first
two components of every frame vector vanish, and for a key with `k ≠ 0` the third component of
the field vanishes, because the factor `(1 - x²)²` is zero at `x = ±1` and the weight
`t ^ lowOrder` is zero at the origin when `lowOrder ≥ 1`.

## Main results

* **all** `Breakdown.CertCell.GivenShape.keyRotation`: the proposition `KeyRotation`. For all
  shape parameters `P`, valid field data `D`, `κ` in `D.keys`, real `σ`, `φ` and points `y`:
  `keyVector P κ (D.amp κ) σ (axialRot φ y)` equals `exp(i k φ)` times
  `rotateVec φ (keyVector P κ (D.amp κ) σ y)`, with `k = labelAzimuth P.azimuthOrder κ.label`.
* **all** `Breakdown.CertCell.GivenShape.Internal.keyRotation_of_lowOrder_pos`: the same for
  any amplitude `A` with `1 ≤ A.lowOrder` when `κ.label.1 ≠ 0`.
* **all** `Breakdown.CertCell.GivenShape.Internal.rot_keyPhase`: off the axis,
  `keyPhase P κ σ (axialRot φ y) = exp(i k φ) · keyPhase P κ σ y`.
* **all** `Breakdown.CertCell.GivenShape.Internal.axis_third_zero`: on the axis, for a key with
  `κ.label.1 ≠ 0` and `1 ≤ A.lowOrder`, the radial and polar terms of the third component of
  the key field add up to zero.

And 7 further lemmas: the rotation keeps the norm, the height ratio and the chart time, fixes
the points of the axis, acts on `y 0 + i y 1` as the multiplication by `exp(i φ)`, and two
identities for exponentials of arguments.

## Relations

The module uses only the definitions of `NavierStokes.Unforced.CertCell.ShapeStatements`. The
theorem `keyRotation` is the field `key_rotation` of
`Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`. It and the coordinate lemmas are used by
`NavierStokes.Unforced.CertCell.ShapeFieldClass`,
`NavierStokes.Unforced.CertCell.ShapeFieldModes`,
`NavierStokes.Unforced.CertCell.ShapeFieldExpandGrad` and
`NavierStokes.Unforced.CertCell.ShapeFieldExpansion`.

The module uses the shared lemmas `Breakdown.rot_coord0`, `Breakdown.rot_coord1` and
`Breakdown.rot_coord2` of `NavierStokes.Unforced.Cert.CoerciveStatementLemmas`.

## What stays open

Nothing: the identity is proved for all valid field data. It uses only the clause
`lowOrder_ge` of `IsTimeFieldData`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (weightPoly heightRatio radialVec polarVecQ azimVecQ qOf)

namespace Internal

theorem rot_chartCoord (P : ShapeParams) (φ : ℝ) (y : Space) :
    chartCoord P (axialRot φ y) = chartCoord P y := by
  simp only [chartCoord, rot_norm]

theorem rot_of_axis (φ : ℝ) (y : Space) (h0 : y 0 = 0) (h1 : y 1 = 0) : axialRot φ y = y := by
  ext i
  fin_cases i
  · simp [rot_coord0, h0, h1]
  · simp [rot_coord1, h0, h1]
  · simp [rot_coord2]

theorem rot_plane (φ : ℝ) (y : Space) :
    ((axialRot φ y 0 : ℂ) + (axialRot φ y 1 : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) * ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I) := by
  rw [rot_coord0, rot_coord1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  linear_combination (-(Complex.sin (φ : ℂ) * (y 1 : ℂ))) * Complex.I_sq

/-- Off the axis, `keyPhase P κ σ (axialRot φ y) = exp(i k φ) · keyPhase P κ σ y`, with
`k = labelAzimuth P.azimuthOrder κ.label`. -/
theorem rot_keyPhase (P : ShapeParams) (κ : FieldKey) (σ φ : ℝ) (y : Space) (hz : ¬ (y 0 = 0 ∧ y 1 = 0)) :
    keyPhase P κ σ (axialRot φ y) =
      Complex.exp ((((labelAzimuth P.azimuthOrder κ.label : ℝ) * φ : ℝ) : ℂ) * Complex.I) * keyPhase P κ σ y := by
  have hz' : ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I) ≠ 0 := by
    intro h
    apply hz
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp at h0 h1
    exact ⟨h0, h1⟩
  unfold keyPhase pointAngle
  rw [rot_norm, exp_add_int_mul_add_mul_I, exp_add_int_mul_add_mul_I, rot_plane, exp_arg_exp_mul_mul_I _ hz', mul_zpow,
    show ((((labelAzimuth P.azimuthOrder κ.label : ℤ) : ℝ) * φ : ℝ) : ℂ) * Complex.I =
      ((labelAzimuth P.azimuthOrder κ.label : ℤ) : ℂ) * ((φ : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_int_mul]
  ring

/-- On the axis, for a key with `κ.label.1 ≠ 0` and `1 ≤ A.lowOrder`, the radial and polar terms of
the third component of the key field add up to zero. -/
theorem axis_third_zero (P : ShapeParams) (κ : FieldKey) (A : KeyAmp) (y : Space)
    (h0 : y 0 = 0) (h1 : y 1 = 0) (hl : κ.label.1 ≠ 0) (hA : 1 ≤ A.lowOrder) :
    reducedComps P κ A (chartCoord P y) (heightRatio y) 0 * (radialVec y 2 : ℂ) +
      reducedComps P κ A (chartCoord P y) (heightRatio y) 1 * (polarVecQ y 2 : ℂ) = 0 := by
  have hAx : axisFactor (heightRatio y) = 0 ∨ weightPoly A.lowOrder A.highOrder (chartCoord P y) = 0 := by
    by_cases hy : y = 0
    · right
      subst hy
      have : (A.lowOrder) ≠ 0 := by omega
      simp [weightPoly, chartCoord, zero_pow this]
    · left
      have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      have hsq : ‖y‖ ^ 2 = y 2 ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
        simp [Fin.sum_univ_three, h0, h1]
      have hx : heightRatio y ^ 2 = 1 := by
        rw [heightRatio, div_pow, ← hsq, div_self (pow_ne_zero 2 hn)]
      simp [axisFactor, hx]
  simp only [reducedComps, ite_eq_right hl, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases hAx with h | h <;> simp [h]

/-- If `1 ≤ A.lowOrder` when `κ.label.1 ≠ 0`, `keyVector P κ A σ (axialRot φ y)` is `exp(i k φ)`
times `rotateVec φ (keyVector P κ A σ y)`. Here `A` is any amplitude and
`k = labelAzimuth P.azimuthOrder κ.label`. -/
theorem keyRotation_of_lowOrder_pos (P : ShapeParams) (κ : FieldKey) (A : KeyAmp) (σ φ : ℝ) (y : Space)
    (hA : κ.label.1 ≠ 0 → 1 ≤ A.lowOrder) :
    keyVector P κ A σ (axialRot φ y) =
      fun i => Complex.exp ((((labelAzimuth P.azimuthOrder κ.label : ℝ) * φ : ℝ) : ℂ) * Complex.I) *
        rotateVec φ (keyVector P κ A σ y) i := by
  by_cases hz : y 0 = 0 ∧ y 1 = 0
  · rw [rot_of_axis φ y hz.1 hz.2]
    funext i
    fin_cases i
    · simp [keyVector, rotateVec, radialVec, polarVecQ, azimVecQ, hz.1, hz.2]
    · simp [keyVector, rotateVec, radialVec, polarVecQ, azimVecQ, hz.1, hz.2]
    · simp only [rotateVec, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Fin.reduceFinMk]
      by_cases hl : κ.label.1 = 0
      · simp [labelAzimuth, hl]
      · have hv := axis_third_zero P κ A y hz.1 hz.2 hl (hA hl)
        have hk : keyVector P κ A σ y 2 = 0 := by
          simp only [keyVector]
          rw [show (azimVecQ y 2 : ℂ) = 0 by simp [azimVecQ], mul_zero, add_zero, hv, mul_zero]
        rw [hk, mul_zero]
  · unfold keyVector
    rw [rot_keyPhase P κ σ φ y hz, rot_chartCoord, CellCert.GivenFields.rot_heightRatio]
    generalize reducedComps P κ A (chartCoord P y) (heightRatio y) = R
    funext i
    fin_cases i <;>
      simp [rotateVec, radialVec, polarVecQ, azimVecQ, qOf, rot_coord0, rot_coord1, rot_coord2,
        rot_norm, CellCert.GivenFields.rot_heightRatio] <;>
      ring

end Internal

/-- The proposition `KeyRotation`. For all shape parameters `P`, valid field data `D`, `κ` in
`D.keys`, real `σ`, `φ` and points `y`: `keyVector P κ (D.amp κ) σ (axialRot φ y)` equals
`exp(i k φ)` times `rotateVec φ (keyVector P κ (D.amp κ) σ y)`, with
`k = labelAzimuth P.azimuthOrder κ.label`. -/
theorem keyRotation : KeyRotation := by
  intro P D κ σ φ y hD hκ
  exact Internal.keyRotation_of_lowOrder_pos P κ (D.amp κ) σ φ y
    (fun hl => le_trans (by norm_num) (hD.lowOrder_ge κ hκ hl))

end GivenShape

end CertCell

end Breakdown
