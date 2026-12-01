/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.InstanceStatements
public import NavierStokes.Unforced.CertCell.CellLayerClosed

/-!
# The weak second derivative of the profile defined by shape data

An affine combination of shape fields has the same combination of their second derivative fields as
its weak second derivative. `Breakdown.CellReduction.Instantiation.affineFieldWeakSecondDeriv_holds`
says, for valid shape data: every partial derivative `∂ⱼ` of the affine field at a time `σ` has the
weak gradient given by the affine second derivative field. The proof uses that weak gradients are
closed under sums and scalar multiples.
`Breakdown.CellReduction.Instantiation.instantiation_holds_of_open` uses the result for the clause
`profileSecondDeriv_weak`.

## Motivation

An extended certificate asks only for a weak second derivative of the profile: a field
`profileSecondDeriv` such that each partial derivative of the profile has it as its weak
gradient. In a cell system the profile is an affine combination of shape fields. This module
proves that the combination of the second derivative fields of the shape data is the weak
second derivative of the combination. It serves the cell chain, in the step from a cell
system to an extended certificate (question `unforced`).

## The idea

For a single shape field the second derivative field of the shape data is the weak gradient
of each partial derivative; this is a closed part of the shape calculus. Weak gradients are
closed under sums and scalar multiples, because the defining identity is linear. Each shape
field is differentiable in space, so the derivative of the combination is the combination of
the derivatives.

## Main results

* **all** `Breakdown.CellReduction.Instantiation.affineFieldWeakSecondDeriv_holds`:
  `AffineFieldWeakSecondDerivHolds`. For valid shape parameters, origin profiles and field
  data, every `q`, every time `σ` and every direction `j`, the partial derivative in the
  direction `j` of the affine field has the weak gradient given by the affine second
  derivative field.
* **general lemma** `Breakdown.CellReduction.Instantiation.Internal.shapeField_differentiableAt`,
  `Breakdown.CertCell.Internal.ActuatorPairingDensity.slice_differentiableAt` (in
  `NavierStokes.Unforced.CertCell.ActuatorPairingDensity`): a shape field with valid data, and any
  time slice of a jointly `C¹` field, is differentiable in space.

## Relations

`Breakdown.CellReduction.Instantiation.AffineFieldWeakSecondDerivHolds` is defined in
`NavierStokes.Unforced.CellReduction.InstanceStatements`. The weak second derivative of a
single shape field comes from `Breakdown.CertCell.GivenShape.shapeParts_closed`.
`Breakdown.CellReduction.Instantiation.instantiation_holds_of_open` uses the result for the
clause `profileSecondDeriv_weak`.

The module uses the shared lemmas `Breakdown.isWeakGradient_add`, `Breakdown.weak_smul` and
`Breakdown.weak_finsetSum` of `NavierStokes.Unforced.Space.Coord`.

The module uses the shared lemmas `Breakdown.CellReduction.Instantiation.withOrigin_valid` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`.

## What stays open

Nothing: the proposition is proved for all valid data.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellReduction

namespace Instantiation

open CertCell CertCell.GivenShape

namespace Internal

theorem shapeField_differentiableAt (Q : ShapeParams) (D : TimeFieldData) (hQ : IsShapeParams Q)
    (hD : IsTimeFieldData D) (σ : ℝ) (y : Space) : DifferentiableAt ℝ (shapeInfoField Q D σ) y :=
  CertCell.Internal.ActuatorPairingDensity.slice_differentiableAt (ψ := shapeInfoField Q D) (shapeParts_closed.field_smooth Q D hQ hD).1 σ y

end Internal

/-- The affine second derivative field is the weak second derivative of the affine field
(`AffineFieldWeakSecondDerivHolds`). For valid shape parameters `P`, origin profiles `g`, `gt i` and
time field data `centre`, `tangent i`, and every `q`, `σ`, `j`, the function `y ↦ (affineSecondDeriv
P g centre gt tangent q σ y).flip e_j` is the weak gradient of
`y ↦ fderiv ℝ (affineField P g centre gt tangent q σ) y e_j`. -/
theorem affineFieldWeakSecondDeriv_holds : AffineFieldWeakSecondDerivHolds := by
  intro k P g centre gt tangent q hP hg hgt hc ht σ j
  have hPg := withOrigin_valid hP hg
  have hPi : ∀ i, IsShapeParams (withOrigin P (gt i)) := fun i => withOrigin_valid hP (hgt i)
  have hfd : ∀ y, fderiv ℝ (affineField P g centre gt tangent q σ) y =
      fderiv ℝ (shapeInfoField (withOrigin P g) centre σ) y +
        ∑ i, q i • fderiv ℝ (shapeInfoField (withOrigin P (gt i)) (tangent i) σ) y := by
    intro y
    have H : HasFDerivAt (fun y => shapeInfoField (withOrigin P g) centre σ y +
        ∑ i, q i • shapeInfoField (withOrigin P (gt i)) (tangent i) σ y)
        (fderiv ℝ (shapeInfoField (withOrigin P g) centre σ) y +
          ∑ i, q i • fderiv ℝ (shapeInfoField (withOrigin P (gt i)) (tangent i) σ) y) y :=
      (Internal.shapeField_differentiableAt _ _ hPg hc σ y).hasFDerivAt.fun_add
        (HasFDerivAt.fun_sum fun i _ =>
          (Internal.shapeField_differentiableAt _ _ (hPi i) (ht i) σ y).hasFDerivAt.fun_const_smul (q i))
    exact H.fderiv
  have hsum := isWeakGradient_add (shapeParts_closed.field_weak_hessian _ _ hPg hc σ j)
    (weak_finsetSum Finset.univ fun i _ =>
      weak_smul (q i) (shapeParts_closed.field_weak_hessian _ _ (hPi i) (ht i) σ j))
  convert hsum using 1
  · funext y
    rw [hfd y]
    simp
  · funext y
    ext v : 1
    simp [affineSecondDeriv]

end Instantiation

end CellReduction

end Breakdown
