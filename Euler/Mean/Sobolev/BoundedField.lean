/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Reconstruction.Spatial.Evaluation
public import Euler.Analysis.Lp.Smooth.Field.Algebra

/-!
# Bounded representatives of smooth L² fields

Sobolev point evaluation `H³ ⊂ C_b` on ℝ³ gives a bounded linear map from smooth L² fields to
bounded continuous fields. Coordinates in a basis extend it to any finite-dimensional real
target. The map is used for qualitative closure, such as continuity in time; the sharp word
estimates use their own direct bounds.

## Main definitions

* `sobolevMap`: Sobolev evaluation into bounded continuous fields.
* `spaceField`: the bounded field of a smooth L² vector field.
* `finiteField`: the same for finite-dimensional values.

## Main results

* `continuous_finiteField`: continuity in time of the jets gives continuity in sup norm.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace EulerMeanSobolevBoundedField

open MeasureTheory Set ContinuousLinearMap EulerMeanSolenoidal Euler.MeanSmoothRepresentative
  Euler.CylinderSobolevSpace Euler.SobolevPointEvaluation EulerLpTranslation.SmoothL2Field
  Euler.LpDerivative
open scoped BoundedContinuousFunction ContDiff

/-- The cylinder Sobolev representative, restricted to ordinary space. -/
def sobolevField (u : SobolevSpace 1 3) : ℝ^3 →ᵇ ℝ^3 :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ pointEvaluation 1 (x,0) u)
    ((Euler.SobolevPointEvaluation.representative_continuous 1 u).comp
      (continuous_id.prodMk continuous_const))
    (sobolevEmbeddingConstant 1 3*‖u‖)
        (fun x ↦ Euler.SobolevPointEvaluation.representative_bound 1 u (x,0))

/-- The bounded field has sup norm at most the Sobolev embedding constant times the `H³` norm. -/
theorem sobolevField_norm (u : SobolevSpace 1 3) :
    ‖sobolevField u‖ ≤ sobolevEmbeddingConstant 1 3*‖u‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (mul_nonneg (sobolevEmbeddingConstant_nonneg 1 3) (norm_nonneg u)) _

/-- Sobolev evaluation as a linear map from `H³` to bounded continuous fields. -/
def sobolevLinear : SobolevSpace 1 3 →ₗ[ℝ] (ℝ^3 →ᵇ ℝ^3) where
  toFun := sobolevField
  map_add' u v := by
    apply BoundedContinuousFunction.ext
    intro x
    exact (pointEvaluation 1 (x,0)).map_add u v
  map_smul' c u := by
    apply BoundedContinuousFunction.ext
    intro x
    exact (pointEvaluation 1 (x,0)).map_smul c u

/-- Sobolev evaluation as a bounded linear map from `H³` to bounded continuous fields. -/
def sobolevMap : SobolevSpace 1 3 →L[ℝ] (ℝ^3 →ᵇ ℝ^3) :=
  sobolevLinear.mkContinuous (sobolevEmbeddingConstant 1 3) sobolevField_norm

/-- The bounded continuous field of a smooth L² vector field. -/
def spaceField (A : EulerLpTranslation.SmoothL2Field ℝ^3) : ℝ^3 →ᵇ ℝ^3 :=
  sobolevMap (ordinarySobolev 3 A.toLp A.translation_contDiff)

/-- Evaluation of the bounded vector field. -/
@[simp] private theorem spaceField_apply (A : EulerLpTranslation.SmoothL2Field ℝ^3) (x : ℝ^3) :
    spaceField A x = A.field x := by
  have he :=
      representative_unique A.toLp A.translation_contDiff A.field A.smooth.continuous A.toLp_ae
  exact (pointEvaluation_ordinary A.toLp A.translation_contDiff x).trans (congrFun he x)

/-- Continuity of the jets in L² gives continuity of the bounded field in sup norm. -/
private theorem continuous_spaceField {K : Type*} [TopologicalSpace K]
    (A : K → EulerLpTranslation.SmoothL2Field ℝ^3)
    (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) : Continuous (fun t ↦ spaceField (A t)) := by
  apply sobolevMap.continuous.comp
  apply ordinarySobolev_continuous 3 (fun t ↦ (A t).toLp) (fun t ↦ (A t).translation_contDiff)
  intro n _
  have he : (fun t ↦ iteratedFDeriv ℝ n (fun a : ℝ^3 ↦ translation a (A t).toLp) 0) =
      fun t ↦ multilinearBundling (P := ℝ^3) (V := ℝ^3) volume n ((A t).jetLp n) := by
    funext t
    have h := (A t).iteratedFDeriv_translation_eq n 0
    rw [EulerLpTranslation.translation_zero] at h
    simpa only [EulerLpTranslation.translation, EulerMeanSolenoidal.translation] using h
  rw [he]
  exact (multilinearBundling (P := ℝ^3) (V := ℝ^3) volume n).continuous.comp (hA n)

/-- The embedding of ℝ as the first coordinate axis of ℝ³. -/
def scalarEmbedding : ℝ →L[ℝ] ℝ^3 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 3) 1)

/-- The bounded continuous field of a smooth L² scalar field. -/
@[expose] def scalarField (A : EulerLpTranslation.SmoothL2Field ℝ) : ℝ^3 →ᵇ ℝ :=
  (EuclideanSpace.proj (0 : Fin 3) : ℝ^3 →L[ℝ] ℝ).compLeftContinuousBounded ℝ^3
    (spaceField (mapField scalarEmbedding A))

/-- Evaluation of the bounded scalar field. -/
@[simp] private theorem scalarField_apply (A : EulerLpTranslation.SmoothL2Field ℝ) (x : ℝ^3) :
    scalarField A x = A.field x := by
  change (spaceField (mapField scalarEmbedding A) x) (0 : Fin 3) = _
  rw [spaceField_apply]
  simp [scalarEmbedding]

/-- Continuity of the jets in L² gives continuity of the bounded scalar field in sup norm. -/
private theorem continuous_scalarField {K : Type*} [TopologicalSpace K]
    (A : K → EulerLpTranslation.SmoothL2Field ℝ)
    (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) : Continuous (fun t ↦ scalarField (A t)) :=
  ((EuclideanSpace.proj (0 : Fin 3) : ℝ^3 →L[ℝ] ℝ).compLeftContinuousBounded
    ℝ^3).continuous.comp
    (continuous_spaceField (fun t ↦ mapField scalarEmbedding (A t))
      (continuous_jetLp_mapField scalarEmbedding A hA))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The `i`th coordinate functional of a finite-dimensional space, in its standard basis. -/
def coordinate (i : Fin (Module.finrank ℝ V)) : V →L[ℝ] ℝ :=
  ((Module.finBasis ℝ V).coord i).toContinuousLinearMap

/-- The `i`th basis vector as a map from ℝ. -/
@[expose] def coordinateVector (i : Fin (Module.finrank ℝ V)) : ℝ →L[ℝ] V :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (Module.finBasis ℝ V i)

/-- The bounded continuous field of a smooth L² field with finite-dimensional values, assembled
from its scalar coordinates. -/
@[expose] def finiteField (A : EulerLpTranslation.SmoothL2Field V) : ℝ^3 →ᵇ V :=
  ∑ i : Fin (Module.finrank ℝ V), (coordinateVector i).compLeftContinuousBounded ℝ^3
    (scalarField (mapField (coordinate i) A))

/-- Evaluation of the bounded field with finite-dimensional values. -/
@[simp] theorem finiteField_apply (A : EulerLpTranslation.SmoothL2Field V) (x : ℝ^3) :
    finiteField A x = A.field x := by
  simp only [finiteField, BoundedContinuousFunction.sum_apply]
  change (∑ i : Fin (Module.finrank ℝ V), coordinateVector i
      (scalarField (mapField (coordinate i) A) x)) = _
  simp only [scalarField_apply, mapField_field]
  exact (Module.finBasis ℝ V).sum_repr (A.field x)

/-- Continuity of the real L² spatial jets implies continuity in the uniform field norm. -/
theorem continuous_finiteField {K : Type*} [TopologicalSpace K]
    (A : K → EulerLpTranslation.SmoothL2Field V)
    (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) : Continuous (fun t ↦ finiteField (A t)) := by
  apply continuous_finsetSum
  intro i _
  exact ((coordinateVector (V := V) i).compLeftContinuousBounded ℝ^3).continuous.comp
    (continuous_scalarField (fun t ↦ mapField (coordinate i) (A t))
      (continuous_jetLp_mapField (coordinate i) A hA))

end EulerMeanSobolevBoundedField
