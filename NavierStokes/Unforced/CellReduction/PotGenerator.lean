/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.PotentialShape
public import NavierStokes.Unforced.CertCell.CellLayerClosed

/-!
# A shape field has a bounded second derivative almost everywhere, equal to the weak one

Among the pin data are generators, shape fields with compact support, and the bridge needs their
classical second derivative. `Breakdown.PotentialShape.compactFieldSecondRegular_holds` shows that,
for valid data and at each time, the gradient of the shape field is differentiable almost
everywhere, with a derivative that is the weak second derivative and is bounded. The proof
identifies this derivative with the field `shapeHess` almost everywhere.
`NavierStokes.Unforced.CellReduction.PotentialPartsClosed` puts the result into the field
`generator` of `Breakdown.PotentialShape.PotentialPieces`.

## Motivation

The pin data of the adjoint defect bridge contain generator fields, shape fields with compact
support. The bridge asks that the classical second derivative of a generator exist almost
everywhere, be its weak second derivative, and be bounded. This module proves it. It serves
the potentials of the adjoint defect in the cell layer, for the clause `adjoint_defect` of
the extended certificate (question `unforced`).

## The idea

The gradient of a shape field is the sum over the keys of the real parts of the gradients of
the key vectors. The gradient of each key vector is Lipschitz on balls, hence differentiable
almost everywhere. At such points the second derivative of the field is the field `shapeHess`
of the shape modules. That field is the weak second derivative and is at most
`B/(1 + |y|)³`, hence at most `B`. Both statements pass to the classical second derivative,
because the two fields agree almost everywhere.

## Main results

* **all** `Breakdown.PotentialShape.compactFieldSecondRegular_holds`: the proposition
  `CompactFieldSecondRegular`: for valid shape parameters and compact field data, at each
  time the gradient of the shape field is differentiable almost everywhere, the classical
  second derivative is the weak second derivative, and there is `C` that bounds it almost
  everywhere, at all times.
* **all** `Breakdown.PotentialShape.Internal.secondDeriv_ae_eq_givenSecond`: if every key
  vector satisfies `IsKeyFieldSmooth`, then at almost every point the gradient of the shape
  field is differentiable and its derivative is `shapeHess`.
* **all** `Breakdown.PotentialShape.Internal.fieldGradient_eq_keySum`: under the same
  hypothesis the gradient of the shape field is the sum over the keys of the real parts of
  the gradients of the key vectors.
* **all** `Breakdown.PotentialShape.Internal.keysSmooth_of_data`: for valid shape parameters
  and field data every key vector satisfies `IsKeyFieldSmooth`.

## Relations

The proposition is stated in `NavierStokes.Unforced.CellReduction.PotentialShape`. The module
uses `Breakdown.CertCell.GivenShape.shapeParts_closed` (weak second derivative and decay of a
shape field) and the smoothness of the key vectors,
`Breakdown.CertCell.GivenShape.typeOneKeySmooth_closed` and
`Breakdown.CertCell.GivenShape.typeTwoKeySmooth_closed`.
`NavierStokes.Unforced.CellReduction.PotentialPartsClosed` puts the result into the field
`generator` of `Breakdown.PotentialShape.PotentialPieces`, and
`NavierStokes.Unforced.CellReduction.InstAdjointField` uses three of the lemmas.

The module uses the shared lemma `Breakdown.weakGradient_congr_ae` of
`NavierStokes.Unforced.Space.Measure`.

## What stays open

Nothing: the statement is proved for all valid field data. The proof does not use the
compact support.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace PotentialShape

open CertCell CertCell.GivenShape AdjointDefect

namespace Internal

/-- If every key vector satisfies `IsKeyFieldSmooth`, the gradient of the shape field is the sum
over the keys of the real parts of their gradients. In symbols, `fderiv ℝ (shapeInfoField P D σ) y`
is the sum over `κ ∈ D.keys` of `realPartVec` composed with
`fderiv ℝ (keyVector P κ (D.amp κ) σ) y`. `IsKeyFieldSmooth f` says that `f` is of class `C¹` and
that its derivative is Lipschitz on every closed ball about the origin. -/
theorem fieldGradient_eq_keySum (P : ShapeParams) (D : TimeFieldData) (σ : ℝ)
    (hf : ∀ κ ∈ D.keys, IsKeyFieldSmooth (keyVector P κ (D.amp κ) σ)) (y : Space) :
    fderiv ℝ (shapeInfoField P D σ) y =
      ∑ κ ∈ D.keys, ContinuousLinearMap.compL ℝ Space (Fin 3 → ℂ) Space realPartVec
        (fderiv ℝ (keyVector P κ (D.amp κ) σ) y) := by
  have hs : HasFDerivAt (fun x => ∑ κ ∈ D.keys, keyVector P κ (D.amp κ) σ x)
      (∑ κ ∈ D.keys, fderiv ℝ (keyVector P κ (D.amp κ) σ) y) y :=
    HasFDerivAt.fun_sum fun κ hκ => (((hf κ hκ).smooth.differentiable one_ne_zero) y).hasFDerivAt
  have hc : HasFDerivAt (shapeInfoField P D σ)
      (realPartVec.comp (∑ κ ∈ D.keys, fderiv ℝ (keyVector P κ (D.amp κ) σ) y)) y :=
    realPartVec.hasFDerivAt.comp y hs
  rw [hc.fderiv, ← map_sum]
  rfl

/-- If every key vector satisfies `IsKeyFieldSmooth`, the gradient of the shape field is
differentiable at almost every point, with the derivative `shapeHess`. In symbols, for almost every
`y`, `fderiv ℝ (shapeInfoField P D σ)` is differentiable at `y` and
`secondDeriv (shapeInfoField P D σ) y = shapeHess P D σ y`. The key vectors are
`keyVector P κ (D.amp κ) σ` for `κ ∈ D.keys`. -/
theorem secondDeriv_ae_eq_givenSecond (P : ShapeParams) (D : TimeFieldData) (σ : ℝ)
    (hf : ∀ κ ∈ D.keys, IsKeyFieldSmooth (keyVector P κ (D.amp κ) σ)) :
    ∀ᵐ y, DifferentiableAt ℝ (fun x => fderiv ℝ (shapeInfoField P D σ) x) y ∧
      secondDeriv (shapeInfoField P D σ) y = shapeHess P D σ y := by
  have hG : (fun x => fderiv ℝ (shapeInfoField P D σ) x) = fun x =>
      ∑ κ ∈ D.keys, ContinuousLinearMap.compL ℝ Space (Fin 3 → ℂ) Space realPartVec
        (fderiv ℝ (keyVector P κ (D.amp κ) σ) x) :=
    funext (fieldGradient_eq_keySum P D σ hf)
  have hall : ∀ᵐ y ∂(volume : Measure Space), ∀ κ ∈ D.keys,
      DifferentiableAt ℝ (fderiv ℝ (keyVector P κ (D.amp κ) σ)) y :=
    (Filter.eventually_all_finset D.keys).2 fun κ hκ =>
      ae_differentiableAt_of_slopeOn (hf κ hκ).gradient_slope_bound
  filter_upwards [hall] with y hy
  have hd : HasFDerivAt (fun x => ∑ κ ∈ D.keys, ContinuousLinearMap.compL ℝ Space (Fin 3 → ℂ) Space realPartVec
        (fderiv ℝ (keyVector P κ (D.amp κ) σ) x))
      (∑ κ ∈ D.keys, (ContinuousLinearMap.compL ℝ Space (Fin 3 → ℂ) Space realPartVec).comp
        (keyHess P κ (D.amp κ) σ y)) y :=
    HasFDerivAt.fun_sum fun κ hκ =>
      (ContinuousLinearMap.compL ℝ Space (Fin 3 → ℂ) Space realPartVec).hasFDerivAt.comp y (hy κ hκ).hasFDerivAt
  refine ⟨?_, ?_⟩
  · rw [hG]
    exact hd.differentiableAt
  · show fderiv ℝ (fun x => fderiv ℝ (shapeInfoField P D σ) x) y = shapeHess P D σ y
    rw [hG, hd.fderiv]
    rfl

/-- For valid shape parameters and field data every key vector satisfies `IsKeyFieldSmooth`. That
is, each `keyVector P κ (D.amp κ) σ` with `κ ∈ D.keys` is of class `C¹` and its derivative is
Lipschitz on every closed ball about the origin. -/
theorem keysSmooth_of_data (P : ShapeParams) (D : TimeFieldData) (σ : ℝ) (hP : IsShapeParams P)
    (hD : IsTimeFieldData D) : ∀ κ ∈ D.keys, IsKeyFieldSmooth (keyVector P κ (D.amp κ) σ) := by
  intro κ hκ
  by_cases h0 : κ.label.1 = 0
  · exact typeTwoKeySmooth_closed P D κ σ hP hD hκ h0
  · exact typeOneKeySmooth_closed P D κ σ hP hD hκ h0

end Internal

/-- For valid shape parameters and compact field data, the second derivative of the shape field
exists almost everywhere, is the weak one and is bounded. Precisely, at each time `σ` the gradient
of `shapeInfoField P D σ` is differentiable almost everywhere, `secondDeriv (shapeInfoField P D σ)`
is its weak second derivative, and one `C` bounds `‖secondDeriv (shapeInfoField P D σ) y‖` for
almost every `y`, at all times. This is the proposition `CompactFieldSecondRegular`, proved with no
hypothesis. -/
theorem compactFieldSecondRegular_holds : CompactFieldSecondRegular := by
  intro P D tb hP hD
  have hT : IsTimeFieldData D := hD.field
  have hae := fun σ => Internal.secondDeriv_ae_eq_givenSecond P D σ (Internal.keysSmooth_of_data P D σ hP hT)
  obtain ⟨B, hB⟩ := shapeParts_closed.field_decay P D hP hT
  have hB0 : 0 ≤ B := by
    have h := (hB 0 0).1
    rw [norm_zero, add_zero, div_one] at h
    exact (norm_nonneg _).trans h
  refine ⟨fun σ j => ?_, fun σ => ?_, B, fun σ => ?_⟩
  · refine weakGradient_congr_ae (shapeParts_closed.field_weak_hessian P D hP hT σ j) ?_
    filter_upwards [hae σ] with y hy
    rw [hy.2]
  · filter_upwards [hae σ] with y hy
    exact hy.1
  · filter_upwards [hae σ] with y hy
    rw [hy.2]
    refine (hB σ y).2.2.trans ?_
    exact div_le_self hB0 (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg y)))

end PotentialShape

end Breakdown
