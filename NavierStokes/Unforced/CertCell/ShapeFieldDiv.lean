/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeStatements

/-!
# A shape field is divergence free

A shape field is the real part of a finite sum of key vectors, so its divergence is the real part of
the sum of their complex divergences `∑ᵢ ∂ᵢ fᵢ`.
`Breakdown.CertCell.GivenShape.fieldDivergenceFree_of` deduces `FieldDivergenceFree`, that is
`divergenceAt (shapeInfoField P D σ) y = 0`, from `KeyDivergenceFree`, `TypeOneKeySmooth` and
`TypeTwoKeySmooth`. The two smoothness statements make the key vectors differentiable, so that the
derivative commutes with the sum. `Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` applies the theorem.

## Motivation

The model of an extended certificate is divergence free. In a cell system it is a field
defined from shape data. This module derives the zero divergence of the field from that of
its key vectors. It serves the given field of the cell layer (question `unforced`).

## The idea

Each key vector is a complex vector field whose complex divergence `∑ᵢ ∂ᵢ fᵢ` vanishes
(`KeyDivergenceFree`); the reduced components are built so that this holds, from a stream
function for angular index zero and by solving for the angular component otherwise. The
key vectors are differentiable. The field is the real part of their sum, the derivative
commutes with the sum and with the real part, so the divergence of the field is the real
part of the sum of the complex divergences, which is zero.

## Main results

* **all** `Breakdown.CertCell.GivenShape.fieldDivergenceFree_of`: from `TypeOneKeySmooth`,
  `TypeTwoKeySmooth` and `KeyDivergenceFree`, the statement `FieldDivergenceFree`: for valid
  shape parameters `P` and valid time field data `D`,
  `divergenceAt (shapeInfoField P D σ) y = 0` for all `σ`, `y`.
* **all** `Breakdown.CertCell.GivenShape.Internal.keyVector_differentiable`: under the two
  smoothness statements, the key vector of every key of valid data is differentiable in `y`
  at every time.

There is 1 further public declaration.

## Relations

The statements are defined in `NavierStokes.Unforced.CertCell.ShapeStatements`.
`fieldDivergenceFree_of` is used by `NavierStokes.Unforced.CertCell.CellLayerJunctions`,
and `keyVector_differentiable` by
`NavierStokes.Unforced.CellReduction.InstFieldDecayOrder`.

## What stays open

The smoothness and the zero divergence of the key vectors are hypotheses here; other
modules of the family prove them.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

namespace Internal

theorem realPartVec_apply (w : Fin 3 → ℂ) (i : Fin 3) : realPartVec w i = (w i).re := rfl

/-- If `TypeOneKeySmooth` and `TypeTwoKeySmooth`, then the key vector of every key of valid data is
differentiable in `y` at every time. That is, `Differentiable ℝ (keyVector P κ (D.amp κ) σ)` for
`IsShapeParams P`, `IsTimeFieldData D`, `κ ∈ D.keys` and every `σ`. -/
theorem keyVector_differentiable (h1 : TypeOneKeySmooth) (h2 : TypeTwoKeySmooth) (P : ShapeParams)
    (D : TimeFieldData) (hP : IsShapeParams P) (hD : IsTimeFieldData D) (σ : ℝ) (κ : FieldKey)
    (hκ : κ ∈ D.keys) : Differentiable ℝ (keyVector P κ (D.amp κ) σ) := by
  by_cases h0 : κ.label.1 = 0
  · exact (h2 P D κ σ hP hD hκ h0).smooth.differentiable one_ne_zero
  · exact (h1 P D κ σ hP hD hκ h0).smooth.differentiable one_ne_zero

end Internal

/-- If `TypeOneKeySmooth`, `TypeTwoKeySmooth` and `KeyDivergenceFree`, then a shape field is
divergence free. That is, `FieldDivergenceFree` holds: `divergenceAt (shapeInfoField P D σ) y = 0`
for all `σ`, `y`, for valid shape parameters `P` and valid time field data `D`. The first two
hypotheses say that the key vectors are smooth, the third that their complex divergence vanishes. -/
theorem fieldDivergenceFree_of (h1 : TypeOneKeySmooth) (h2 : TypeTwoKeySmooth) (hdiv : KeyDivergenceFree) :
    FieldDivergenceFree := by
  intro P D hP hD σ y
  have hsum : HasFDerivAt (complexField P D σ)
      (∑ κ ∈ D.keys, fderiv ℝ (keyVector P κ (D.amp κ) σ) y) y := by
    have := HasFDerivAt.fun_sum (u := D.keys) (A := fun κ => keyVector P κ (D.amp κ) σ)
      (A' := fun κ => fderiv ℝ (keyVector P κ (D.amp κ) σ) y) (x := y)
      (fun κ hκ => (Internal.keyVector_differentiable h1 h2 P D hP hD σ κ hκ y).hasFDerivAt)
    exact this
  have hcomp : HasFDerivAt (shapeInfoField P D σ)
      (realPartVec.comp (∑ κ ∈ D.keys, fderiv ℝ (keyVector P κ (D.amp κ) σ) y)) y :=
    realPartVec.hasFDerivAt.comp y hsum
  unfold divergenceAt
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Internal.realPartVec_apply, FunLike.coe_sum,
    Finset.sum_apply]
  have hre : ∀ i : Fin 3, (∑ κ ∈ D.keys, fderiv ℝ (keyVector P κ (D.amp κ) σ) y (unitVector i) i).re =
      ∑ κ ∈ D.keys, (fderiv ℝ (keyVector P κ (D.amp κ) σ) y (unitVector i) i).re := fun i => Complex.re_sum _ _
  simp only [hre]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun κ hκ => ?_
  have h := hdiv P D κ σ y hP hD hκ
  unfold complexDivergence at h
  rw [← Complex.re_sum, h, Complex.zero_re]

end GivenShape

end CertCell

end Breakdown
