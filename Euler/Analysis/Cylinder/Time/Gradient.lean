/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Time.Words

/-!
# Time regularity of the full cylinder derivative

A derivative on the cover is determined by its values on the four standard directions. The full
derivative of the point field of a path with smooth orbit is therefore jointly continuous in time
and position, since each of its four directional derivatives is.

## Main definitions

* `tangentCoordinate`: the `i`-th Euclidean coordinate of a tangent vector
* `fromCoordinates`: the linear map on tangent vectors with prescribed values on the standard
  directions

## Main results

* `tangent_sum_coordinates`: a tangent vector is the sum of its coordinates times the standard
  directions
* `fromCoordinates_eq`: a linear map is recovered from its values on the standard directions
* `pointField_fderiv_joint_continuous`: the full derivative of the point field is jointly continuous
  in time and position

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.CylinderCoordinates
  Euler.CylinderSobolev Euler.LpCylinderTranslation Euler.LiftedWeakDerivative
open scoped ContDiff

/-- The `i`-th Euclidean coordinate of a tangent vector. -/
def tangentCoordinate (i : Fin 4) : LiftTangent →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp coordinateEquiv.symm.toContinuousLinearMap

/-- The linear map on tangent vectors with prescribed values on the standard directions. -/
def fromCoordinates : (Fin 4 → ℝ^3) →L[ℝ] (LiftTangent →L[ℝ] ℝ^3) :=
  ∑ i : Fin 4, (ContinuousLinearMap.smulRightL ℝ ℝ ℝ LiftTangent ℝ^3 (tangentCoordinate i)).comp
    (ContinuousLinearMap.proj i)

/-- Formula for `fromCoordinates` in Euclidean coordinates. -/
private theorem fromCoordinates_apply (u : Fin 4 → ℝ^3) (v : LiftTangent) :
    fromCoordinates u v = ∑ i : Fin 4, (coordinateEquiv.symm v i) • u i := by rfl

/-- A tangent vector is the sum of its coordinates times the standard directions. -/
private theorem tangent_sum_coordinates (v : LiftTangent) :
    (∑ i : Fin 4, (coordinateEquiv.symm v i) • standardDirection i) = v := by
  have he : (∑ i : Fin 4, (coordinateEquiv.symm v i) • EuclideanSpace.single i (1 : ℝ)) =
      coordinateEquiv.symm v := by
    ext i
    simp [Pi.single_apply, mul_ite]
  change (∑ i : Fin 4, (coordinateEquiv.symm v i) •
      coordinateEquiv (EuclideanSpace.single i (1 : ℝ))) = v
  simp_rw [← map_smul]
  rw [← map_sum, he, ContinuousLinearEquiv.apply_symm_apply]

/-- A linear map is recovered from its values on the standard directions. -/
private theorem fromCoordinates_eq (D : LiftTangent →L[ℝ] ℝ^3) :
    fromCoordinates (fun i ↦ D (standardDirection i)) = D := by
  apply ContinuousLinearMap.ext
  intro v
  rw [fromCoordinates_apply]
  calc
    _ = D (∑ i : Fin 4, (coordinateEquiv.symm v i) • standardDirection i) := by norm_num
    _ = D v := congrArg D (tangent_sum_coordinates v)

variable (P : ℝ) [Fact (0 < P)]

/-- The full derivative of the point field is jointly continuous in time and position. -/
theorem pointField_fderiv_joint_continuous {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (p : C(K, LiftL2 P)) (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p)) :
    Continuous (fun z : K × LiftDomain P ↦ fieldFDeriv P (pointField P p hp z.1) z.2) := by
  have hc : Continuous (fun z : K × LiftDomain P ↦
      fun i : Fin 4 ↦ fieldFDeriv P (pointField P p hp z.1) z.2 (standardDirection i)) := by
    apply continuous_pi
    intro i
    exact pointField_word_joint_continuous P p hp 1 (fun _ ↦ i)
  simpa only [Function.comp_def, fromCoordinates_eq] using fromCoordinates.continuous.comp hc

end Euler.CylinderSmoothOrbit
