/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeKeyTime

/-!
# A shape field is continuously differentiable in time and space and has period one

The time enters a key vector only through the factor `keyTimeFactor κ σ = e^{2πi ν σ}` with an
integer `ν`, which is smooth and has period one. `Breakdown.CertCell.GivenShape.fieldJointSmooth_of`
derives `FieldJointSmooth` from `TypeOneKeySmooth` and `TypeTwoKeySmooth`: a shape field is
continuously differentiable in `(σ, y)` with period one, and `shapeHess P D` is measurable with
period one. `Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` and
`NavierStokes.Unforced.CellReduction.PotentialPartsClosed` apply it, and
`NavierStokes.Unforced.CellReduction.InstMovedSmooth` uses the time factor.

## Motivation

The model of an extended certificate is once continuously differentiable jointly in time
and space, of period one in time, with a measurable periodic second derivative. In a cell
system the model is a field defined from shape data. This module derives these properties
from the smoothness of the key vectors (`FieldJointSmooth`). It serves the given field of
the cell layer (question `unforced`).

## The idea

The time enters a key vector only through the factor
`keyTimeFactor κ σ = e^{2πi ν σ}`, with `ν` the integer time frequency of the label:
`keyVector P κ A σ = keyTimeFactor κ σ • keyVector P κ A 0`. The factor is smooth in `σ`
and has period one. If each key vector at time zero is continuously differentiable in
space, the product is continuously differentiable in `(σ, y)`; the field is the real part
of a finite sum of such products. The second derivative of a key vector has the same time
factor, so `shapeHess` is a finite sum of products of a continuous function of time and a
measurable function of space, hence measurable, and it has period one.

## Main results

* **all** `Breakdown.CertCell.GivenShape.fieldJointSmooth_of`: from `TypeOneKeySmooth` and
  `TypeTwoKeySmooth`, the statement `FieldJointSmooth`: for valid shape parameters `P` and
  valid time field data `D`, the map `(σ, y) ↦ shapeInfoField P D σ y` is continuously
  differentiable, `shapeInfoField P D` and `shapeHess P D` have period one in time, and
  `(σ, y) ↦ shapeHess P D σ y` is almost everywhere strongly measurable.
* **definition** `Breakdown.CertCell.GivenShape.Internal.keyTimeFactor`: the time factor of
  a key; it is smooth (`Breakdown.CertCell.GivenShape.Internal.contDiff_keyTimeFactor`).
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.keyVector_eq_timeFactor`:
  `keyVector P κ A σ = keyTimeFactor κ σ • keyVector P κ A 0`.

There are 4 further public declarations: the factor is nonzero and has period one, the
same factorization for the second derivative, and the period of a key vector.

## Relations

The statements are defined in `NavierStokes.Unforced.CertCell.ShapeStatements`; the module
imports `NavierStokes.Unforced.CertCell.ShapeKeyTime`. `fieldJointSmooth_of` is used by
`NavierStokes.Unforced.CertCell.CellLayerJunctions` and
`NavierStokes.Unforced.CellReduction.PotentialPartsClosed`; the time factor is used by
`NavierStokes.Unforced.CellReduction.InstMovedSmooth`.

## What stays open

The smoothness of the key vectors of both types is a hypothesis here. It is proved in
`NavierStokes.Unforced.CertCell.ShapeTypeOneSmooth` and
`NavierStokes.Unforced.CertCell.ShapeTypeTwoSmooth` and closed in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

namespace Internal

/-- The time factor `e^{2πi ν σ}` of a key `κ`, with `ν = labelTime κ.label` the integer time
frequency of its label. It is smooth in `σ`
(`Breakdown.CertCell.GivenShape.Internal.contDiff_keyTimeFactor`). -/
def keyTimeFactor (κ : FieldKey) (σ : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (labelTime κ.label : ℝ) * σ : ℝ) : ℂ) * Complex.I)

theorem keyTimeFactor_ne_zero (κ : FieldKey) (σ : ℝ) : keyTimeFactor κ σ ≠ 0 :=
  Complex.exp_ne_zero _

theorem keyTimeFactor_add_one (κ : FieldKey) (σ : ℝ) : keyTimeFactor κ (σ + 1) = keyTimeFactor κ σ := by
  unfold keyTimeFactor
  have h : (((2 * Real.pi * (labelTime κ.label : ℝ) * (σ + 1) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * (labelTime κ.label : ℝ) * σ : ℝ) : ℂ) * Complex.I) +
        ((labelTime κ.label : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem contDiff_keyTimeFactor (κ : FieldKey) {n : WithTop ℕ∞} : ContDiff ℝ n (keyTimeFactor κ) := by
  unfold keyTimeFactor
  refine Complex.contDiff_exp.comp ?_
  refine ContDiff.mul ?_ contDiff_const
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)

/-- `keyVector P κ A σ = keyTimeFactor κ σ • keyVector P κ A 0`. -/
theorem keyVector_eq_timeFactor (P : ShapeParams) (κ : FieldKey) (A : KeyAmp) (σ : ℝ) :
    keyVector P κ A σ = keyTimeFactor κ σ • keyVector P κ A 0 := by
  funext y i
  have h := keyPhase_add_time P κ 0 σ y
  rw [zero_add] at h
  simp only [keyVector, Pi.smul_apply, smul_eq_mul, h, keyTimeFactor]
  ring

theorem keySecondDeriv_eq_timeFactor (P : ShapeParams) (κ : FieldKey) (A : KeyAmp) (σ : ℝ) (y : Space) :
    keyHess P κ A σ y = keyTimeFactor κ σ • keyHess P κ A 0 y := by
  have := invertibleOfNonzero (keyTimeFactor_ne_zero κ σ)
  unfold keyHess
  rw [keyVector_eq_timeFactor]
  have h : (fun x => fderiv ℝ (keyTimeFactor κ σ • keyVector P κ A 0) x) =
      keyTimeFactor κ σ • fun x => fderiv ℝ (keyVector P κ A 0) x :=
    funext fun x => fderiv_const_smul_of_invertible (keyTimeFactor κ σ)
  rw [h, fderiv_const_smul_of_invertible]

theorem keyVector_add_one (P : ShapeParams) (κ : FieldKey) (A : KeyAmp) (σ : ℝ) :
    keyVector P κ A (σ + 1) = keyVector P κ A σ := by
  rw [keyVector_eq_timeFactor, keyTimeFactor_add_one, ← keyVector_eq_timeFactor]

end Internal

open Internal in
/-- If `TypeOneKeySmooth` and `TypeTwoKeySmooth` hold, then `FieldJointSmooth` holds. It says that,
for valid shape parameters `P` and valid time field data `D`, the map
`(σ, y) ↦ shapeInfoField P D σ y` is continuously differentiable, `shapeInfoField P D` and
`shapeHess P D` have period one in time, and `(σ, y) ↦ shapeHess P D σ y` is almost everywhere
strongly measurable. The two hypotheses say that the key vectors of valid data satisfy
`IsKeyFieldSmooth`, for keys with `κ.label.1 ≠ 0` and with `κ.label.1 = 0`. -/
theorem fieldJointSmooth_of (h1 : TypeOneKeySmooth) (h2 : TypeTwoKeySmooth) : FieldJointSmooth := by
  intro P D hP hD
  have hsm : ∀ κ ∈ D.keys, ContDiff ℝ 1 (keyVector P κ (D.amp κ) 0) := by
    intro κ hκ
    by_cases h : κ.label.1 = 0
    · exact (h2 P D κ 0 hP hD hκ h).smooth
    · exact (h1 P D κ 0 hP hD hκ h).smooth
  have hfield : (fun z : ℝ × Space => shapeInfoField P D z.1 z.2) =
      fun z => realPartVec (∑ κ ∈ D.keys, keyTimeFactor κ z.1 • keyVector P κ (D.amp κ) 0 z.2) := by
    funext z
    simp only [shapeInfoField, complexField]
    congr 1
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [keyVector_eq_timeFactor]
    rfl
  have hhess : (fun z : ℝ × Space => shapeHess P D z.1 z.2) =
      fun z => ∑ κ ∈ D.keys, (ContinuousLinearMap.compL ℝ Space (Space →L[ℝ] (Fin 3 → ℂ)) (Space →L[ℝ] Space)
        (ContinuousLinearMap.compL ℝ Space (Fin 3 → ℂ) Space realPartVec))
          (keyTimeFactor κ z.1 • keyHess P κ (D.amp κ) 0 z.2) := by
    funext z
    simp only [shapeHess]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [keySecondDeriv_eq_timeFactor P κ (D.amp κ) z.1 z.2]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfield]
    refine realPartVec.contDiff.comp (ContDiff.sum fun κ hκ => ?_)
    exact ((contDiff_keyTimeFactor κ).comp contDiff_fst).smul ((hsm κ hκ).comp contDiff_snd)
  · intro σ y
    simp only [shapeInfoField, complexField, keyVector_add_one]
  · rw [hhess]
    refine (Finset.measurable_sum _ fun κ _ => ?_).aestronglyMeasurable
    refine (ContinuousLinearMap.continuous _).measurable.comp ?_
    exact ((contDiff_keyTimeFactor κ (n := 0)).continuous.measurable.comp measurable_fst).smul
      ((measurable_fderiv ℝ _).comp measurable_snd)
  · intro σ y
    simp only [shapeHess, keyHess, keyVector_add_one]

end GivenShape

end CertCell

end Breakdown
