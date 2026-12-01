/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.CellDensityModesParts

/-!
# Statements for the density of a cell on one circle

## Motivation

The identity between the integral of the density of a cell over a circle and the sum over the
angular modes is proved in three parts. What does each part say, and what regularity of the
fields on a circle do the parts need? This module holds the definitions. It serves the
analogue with fractional dissipation, in the bound of one cell (question `unforced`).

## The idea

A function of the angle is regular on a circle if it is square integrable on `(0, 2π]` and
invariant under the shift by `2π/m` almost everywhere. The data on the circle through a point
`(r, z)` are regular if the components in the moving frame of the velocity, of its gradient
and of its second derivative are regular, the components of the model strain and of the model
curl gradient are measurable and bounded, the components of the model actuator gradients and
of the model pin fields are square integrable, and the weight is constant on the circle. The
density splits into a quadratic part, a coupling form and linear terms. One statement says
that almost every circle of a cell has regular data. Two statements give the identity with
the modes for the quadratic part and for the coupling form.

## Main results

The module has only definitions.

* **definition** `Breakdown.CellCert.CellAnalysis.IsCircleSliceRegular`: `f` is square
  integrable on `(0, 2π]` and `f(θ + 2π/m) = f(θ)` for almost every `θ`.
* **definition** `Breakdown.CellCert.CellAnalysis.IsCircleSliceData`: the data of a field
  tuple and of the cell data on the circle through `p` are regular in the sense above.
* **definition** `Breakdown.CellCert.CellAnalysis.CircleSliceRegularStatement`: for
  `1 < α < 5/4`, form data, a cell box with an axisymmetric weight and mirror symmetric model
  fields, whose solid lies in the cell region, and an admissible field, almost every point of
  the rectangle has regular data.
* **definition** `Breakdown.CellCert.CellAnalysis.quadraticDensity`: the part of the local
  density made of squares: of the second derivatives, of the gradient of the curl, of the curl
  and of the gradient, with the weights of the cell data.
* **definition** `Breakdown.CellCert.CellAnalysis.CircleSliceQuadraticStatement`: for order
  at least 3 and regular data at `p`, the quadratic density is integrable on the circle and
  the sum over all modes of the mode densities is its mean over the circle.
* **definition** `Breakdown.CellCert.CellAnalysis.CircleSliceCouplingStatement`: for order at
  least 3 and regular data at `p`, the coupling form is integrable on the circle and its
  integral is `2π` times the mode coupling.

## Relations

The mode density, the mode coupling and the conditions on the weight and on the model fields
are defined in `NavierStokes.Unforced.FracCell.StCellBound`. The statements are proved in
`NavierStokes.Unforced.FracCell.CircleSliceRegular`, in
`NavierStokes.Unforced.FracCell.DensitySlice` (the quadratic part) and in
`NavierStokes.Unforced.FracCell.CircleSliceCoupling`.

## What stays open

Nothing is proved here: the module has definitions only. The folder proves the three
statements in the modules named above.
-/

@[expose] public section

open MeasureTheory Real

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

def IsCircleSliceRegular (m : ℕ) (f : ℝ → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * π))) ∧ ∀ᵐ θ ∂volume, f (θ + 2 * π / m) = f θ

def IsCircleSliceData {k N : ℕ} (c : FracCellData k N) (x : FieldTuple k) (p : ℝ × ℝ) : Prop :=
  (∀ a, IsCircleSliceRegular c.order (fun θ => frameVec θ (x.1 (cylPoint p.1 θ p.2)) a)) ∧
  (∀ a b, IsCircleSliceRegular c.order (fun θ => frameMat θ (x.2.1 (cylPoint p.1 θ p.2)) a b)) ∧
  (∀ a b d, IsCircleSliceRegular c.order (fun θ => frameThird θ (x.2.2.1 (cylPoint p.1 θ p.2)) a b d)) ∧
  (∀ a b, AEStronglyMeasurable (fun θ => frameMat θ (c.modelStrain (cylPoint p.1 θ p.2)) a b)
      (volume.restrict (Set.Ioc 0 (2 * π))) ∧
    AEStronglyMeasurable (fun θ => frameMat θ (c.modelCurlGrad (cylPoint p.1 θ p.2)) a b)
      (volume.restrict (Set.Ioc 0 (2 * π)))) ∧
  (∃ C : ℝ, ∀ θ a b, |frameMat θ (c.modelStrain (cylPoint p.1 θ p.2)) a b| ≤ C ∧
    |frameMat θ (c.modelCurlGrad (cylPoint p.1 θ p.2)) a b| ≤ C) ∧
  (∀ i a b, MemLp (fun θ => frameMat θ (c.modelActuatorGrad i (cylPoint p.1 θ p.2)) a b) 2
      (volume.restrict (Set.Ioc 0 (2 * π))) ∧
    MemLp (fun θ => frameMat θ (c.modelPinField i (cylPoint p.1 θ p.2)) a b) 2
      (volume.restrict (Set.Ioc 0 (2 * π)))) ∧
  ∀ θ, c.weight (cylPoint p.1 θ p.2) = CellScalars.sampleWeight c p

def CircleSliceRegularStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox), IsCellBox K → IsAxisymmetricWeight c K → IsModelMirror c K → K.solid ⊆ c.cellRegion →
    ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ᵐ p ∂(volume.restrict K.rect), IsCircleSliceData c x p

def quadraticDensity {k N : ℕ} (c : FracCellData k N) (α : ℝ) (x : FieldTuple k) (y : Space) : ℝ :=
  (c.innerWeight - c.coercivity) * CellCert.fullSecondSq (x.2.2.1 y)
    + (c.splitVisc - c.innerWeight) * CellCert.curlGradSq (x.2.2.1 y)
    + ((1 - 3 / (4 * α) - c.curlWeight) * ‖curlOf (x.2.1 y)‖ ^ 2
      + (c.curlWeight - c.coercivity * c.weight y) * entrySq (x.2.1 y))

def CircleSliceQuadraticStatement : Prop :=
  ∀ (α : ℝ) {k N : ℕ} (c : FracCellData k N), 3 ≤ c.order → ∀ x : FieldTuple k, ∀ p : ℝ × ℝ,
    IsCircleSliceData c x p →
      IntervalIntegrable (fun θ => quadraticDensity c α x (cylPoint p.1 θ p.2)) volume 0 (2 * π) ∧
      HasSum (fun n : ℤ => modeLocalDensity c α x n p)
        ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), quadraticDensity c α x (cylPoint p.1 θ p.2))

def CircleSliceCouplingStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N), 3 ≤ c.order → ∀ x : FieldTuple k, ∀ p : ℝ × ℝ,
    IsCircleSliceData c x p →
      IntervalIntegrable (fun θ => jForm (c.modelStrain (cylPoint p.1 θ p.2)) (c.modelCurlGrad (cylPoint p.1 θ p.2))
        (x.2.1 (cylPoint p.1 θ p.2)) (x.1 (cylPoint p.1 θ p.2))) volume 0 (2 * π) ∧
      (∫ θ in (0 : ℝ)..(2 * π), jForm (c.modelStrain (cylPoint p.1 θ p.2)) (c.modelCurlGrad (cylPoint p.1 θ p.2))
        (x.2.1 (cylPoint p.1 θ p.2)) (x.1 (cylPoint p.1 θ p.2))) = 2 * π * modeCoupling c x p

end CellAnalysis

end CellCert

end Breakdown
