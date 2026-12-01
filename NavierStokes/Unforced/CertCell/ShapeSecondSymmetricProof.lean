/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeSecondSymmetric

/-!
# The second derivative of a field given by shape data is symmetric

The second derivative `shapeHess` of a field given by shape data is the sum over the keys of the
real part of the derivative of the derivative of a key field.
`Breakdown.CertCell.GivenShape.fieldSecondSymmetric_of_smooth` shows that it is symmetric in its two
directions, the proposition `FieldSecondSymmetric`, if `TypeOneKeySmooth` and `TypeTwoKeySmooth`
hold. The general step is
`Breakdown.CertCell.GivenShape.Internal.secondDeriv_symmetric_of_contDiff_one`: for a `C¹` map `f`
from `ℝ³` to `ℂ³`, `fderiv ℝ (fun x => fderiv ℝ f x) y` is symmetric at every `y`.
`NavierStokes.Unforced.CertCell.CellLayerJunctions` uses the theorem.

## Motivation

Is the second derivative of a field given by shape data symmetric in its two directions? The
assembly of the cell layer asks this of the model. This module proves it for the tensor
`shapeHess`. It serves the shape step of the cell layer (question `unforced`).

## The idea

`shapeHess` is the sum over the keys of the real part of `keyHess`, the derivative of the
derivative of the key field. A key field is continuously differentiable. At a point where its
derivative is differentiable, the second derivative is symmetric by the theorem on the
symmetry of second derivatives. At a point where its derivative is not differentiable, the
derivative of the derivative is zero by the convention of Mathlib, and zero is symmetric. So
`keyHess` is symmetric at every point, and the sum inherits the symmetry.

## Main results

* **general lemma** `Breakdown.CertCell.GivenShape.Internal.secondDeriv_symmetric_of_contDiff_one`:
  for a continuously differentiable `f` from `ℝ³` to `ℂ³`, the map
  `fderiv ℝ (fun x => fderiv ℝ f x) y` is symmetric in its two arguments, at every `y`.
* **all** `Breakdown.CertCell.GivenShape.Internal.keySecondDeriv_symmetric_of_smooth`: under
  `TypeOneKeySmooth` and `TypeTwoKeySmooth`, for valid shape parameters and field data and a
  key `κ` in `D.keys`: `keyHess P κ (D.amp κ) σ y u w = keyHess P κ (D.amp κ) σ y w u`.
* **all** `Breakdown.CertCell.GivenShape.fieldSecondSymmetric_of_smooth`: under
  `TypeOneKeySmooth` and `TypeTwoKeySmooth`, the proposition `FieldSecondSymmetric`.

## Relations

`Breakdown.CertCell.GivenShape.FieldSecondSymmetric` is defined in
`NavierStokes.Unforced.CertCell.ShapeSecondSymmetric`. The theorem is closed in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`
(`Breakdown.CertCell.GivenShape.fieldSecondSymmetric_closed`) with the smoothness of the key
fields of both types.

## What stays open

The smoothness of the key fields is a hypothesis of the theorem. The library proves it
(`Breakdown.CertCell.GivenShape.typeOneKeySmooth_closed`,
`Breakdown.CertCell.GivenShape.typeTwoKeySmooth_closed`).
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

namespace Internal

/-- For a continuously differentiable `f` from `ℝ³` to `ℂ³`, the map
`fderiv ℝ (fun x => fderiv ℝ f x) y` is symmetric in its two arguments, at every `y`. -/
theorem secondDeriv_symmetric_of_contDiff_one {f : Space → Fin 3 → ℂ} (hf : ContDiff ℝ 1 f) (y u w : Space) :
    fderiv ℝ (fun x => fderiv ℝ f x) y u w = fderiv ℝ (fun x => fderiv ℝ f x) y w u := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  by_cases h : DifferentiableAt ℝ (fun x => fderiv ℝ f x) y
  · exact second_derivative_symmetric (fun x => (hd x).hasFDerivAt) h.hasFDerivAt u w
  · rw [fderiv_zero_of_not_differentiableAt h]
    rfl

/-- If `TypeOneKeySmooth` and `TypeTwoKeySmooth` hold, the second derivative `keyHess` of a key
field is symmetric in its two arguments. For valid shape parameters `P`, valid field data `D` and a
key `κ` in `D.keys`, `keyHess P κ (D.amp κ) σ y u w = keyHess P κ (D.amp κ) σ y w u`. -/
theorem keySecondDeriv_symmetric_of_smooth (h1 : TypeOneKeySmooth) (h2 : TypeTwoKeySmooth) (P : ShapeParams)
    (D : TimeFieldData) (hP : IsShapeParams P) (hD : IsTimeFieldData D) (κ : FieldKey) (hκ : κ ∈ D.keys)
    (σ : ℝ) (y u w : Space) :
    keyHess P κ (D.amp κ) σ y u w = keyHess P κ (D.amp κ) σ y w u := by
  have hs : IsKeyFieldSmooth (keyVector P κ (D.amp κ) σ) := by
    by_cases hl : κ.label.1 = 0
    · exact h2 P D κ σ hP hD hκ hl
    · exact h1 P D κ σ hP hD hκ hl
  exact secondDeriv_symmetric_of_contDiff_one hs.smooth y u w

end Internal

/-- If `TypeOneKeySmooth` and `TypeTwoKeySmooth` hold, the proposition `FieldSecondSymmetric` holds.
It says that for valid shape parameters `P` and valid field data `D`,
`shapeHess P D σ y u w = shapeHess P D σ y w u` for all `σ`, `y`, `u`, `w`. The two hypotheses say
that every key field `keyVector P κ (D.amp κ) σ` satisfies `IsKeyFieldSmooth`, for the keys with
`κ.label.1 ≠ 0` and for those with `κ.label.1 = 0`. -/
theorem fieldSecondSymmetric_of_smooth (h1 : TypeOneKeySmooth) (h2 : TypeTwoKeySmooth) :
    FieldSecondSymmetric := by
  intro P D hP hD σ y u w
  simp only [shapeHess, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  rw [Internal.keySecondDeriv_symmetric_of_smooth h1 h2 P D hP hD κ hκ σ y u w]

end GivenShape

end CertCell

end Breakdown
