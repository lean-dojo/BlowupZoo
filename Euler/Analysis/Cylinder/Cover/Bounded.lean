/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Sobolev.Words.WordBounds

/-!
# The periodic cover of an H³ cylinder field

Composing the continuous representative of an H³ cylinder field with the covering map
`ℝ³ × ℝ → ℝ³ × T` gives a bounded continuous function on the cover, with sup norm bounded by the
cylinder embedding constant times the H³ norm. The bound uses the cylinder norm; the periodic lift
is not square integrable on the whole cover. Paths and translation orbits with smooth orbits lift
the same way.

## Main definitions

* `cover`: the periodic lift of an H³ field, as a bounded continuous function on the cover
* `coverLinear`: the cover as a linear map
* `coverMap`: the cover as a bounded linear map from H³ to bounded continuous functions
* `coverPathMap`: the cover acting pointwise on continuous paths in H³
* `coverPath`: the cover of a path with smooth orbit, through its Sobolev path
* `coverOrbit`: the cover of the translated Sobolev path, as a function of the translation

## Main results

* `coverOrbit_contDiff`: the cover orbit is smooth in the translation

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderBoundedCover

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CylinderSmoothOrbit Euler.LpCylinderTranslation
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (SobolevSpace P 3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (SobolevSpace P 3) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (LiftTangent →ᵇ ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (LiftTangent →ᵇ ℝ^3) := inferInstance

/-- The periodic lift of an H³ field, as a bounded continuous function on the cover. -/
@[expose] def cover (u : SobolevSpace P 3) : LiftTangent →ᵇ ℝ^3 :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ Euler.SobolevPointEvaluation.pointEvaluation P (coveringMap P x) u)
    ((Euler.SobolevPointEvaluation.representative_continuous P u).comp
      (coveringMap_isOpenQuotient P).continuous)
    (sobolevEmbeddingConstant P 3 * ‖u‖)
    (fun x ↦ Euler.SobolevPointEvaluation.representative_bound P u (coveringMap P x))

/-- The cover evaluates the continuous representative at the covering point. -/
@[simp] theorem cover_apply (u : SobolevSpace P 3) (x : LiftTangent) :
    cover P u x = Euler.SobolevPointEvaluation.pointEvaluation P (coveringMap P x) u := by rfl

/-- The cover is bounded by the embedding constant times the H³ norm. -/
private theorem cover_norm_le (u : SobolevSpace P 3) :
    ‖cover P u‖ ≤ sobolevEmbeddingConstant P 3 * ‖u‖ := by
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (sobolevEmbeddingConstant_nonneg P 3) (norm_nonneg u))).2
  intro x
  exact Euler.SobolevPointEvaluation.representative_bound P u (coveringMap P x)

/-- The cover as a linear map. -/
@[expose] def coverLinear : SobolevSpace P 3 →ₗ[ℝ] (LiftTangent →ᵇ ℝ^3) where
  toFun := cover P
  map_add' u v := by
    apply BoundedContinuousFunction.ext
    intro x
    exact (Euler.SobolevPointEvaluation.pointEvaluation P (coveringMap P x)).map_add u v
  map_smul' c u := by
    apply BoundedContinuousFunction.ext
    intro x
    exact (Euler.SobolevPointEvaluation.pointEvaluation P (coveringMap P x)).map_smul c u

/-- The cover as a bounded linear map from H³ to bounded continuous functions. -/
@[expose] def coverMap : SobolevSpace P 3 →L[ℝ] (LiftTangent →ᵇ ℝ^3) where
  toLinearMap := coverLinear P
  cont := by
    exact AddMonoidHomClass.continuous_of_bound (coverLinear P)
      (sobolevEmbeddingConstant P 3) (cover_norm_le P)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K, SobolevSpace P 3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K, SobolevSpace P 3) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K, LiftTangent →ᵇ ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K, LiftTangent →ᵇ ℝ^3) := inferInstance

/-- The cover acting pointwise on continuous paths in H³. -/
@[expose] def coverPathMap : C(K, SobolevSpace P 3) →L[ℝ] C(K, LiftTangent →ᵇ ℝ^3) :=
  (coverMap P).compLeftContinuous ℝ K

/-- The cover of a path with smooth orbit, through its Sobolev path. -/
@[expose] def coverPath (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p)) :
    C(K, LiftTangent →ᵇ ℝ^3) := coverPathMap P (sobolevPath P 3 p hp)

/-- Pointwise formula for the cover of a path. -/
@[simp] theorem coverPath_apply (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
    (t : K) (x : LiftTangent) :
    coverPath P p hp t x = pointField P p hp t (coveringMap P x) := by rfl

/-- The cover of the translated Sobolev path, as a function of the translation. -/
@[expose] def coverOrbit (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
    (a : LiftTangent) : C(K, LiftTangent →ᵇ ℝ^3) :=
  coverPathMap P (sobolevOrbit P 3 p hp a)

/-- The cover orbit is smooth in the translation. -/
theorem coverOrbit_contDiff (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p)) :
    ContDiff ℝ ∞ (coverOrbit P p hp) :=
  (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(K, SobolevSpace P 3)) (F := C(K, LiftTangent →ᵇ ℝ^3))
    (coverPathMap (K := K) P)).comp (sobolevOrbit_contDiff P 3 p hp)

/-- The cover orbit evaluates the translated representative. -/
theorem coverOrbit_apply (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
    (a : LiftTangent) (t : K) (x : LiftTangent) :
    coverOrbit P p hp a t x = coverPath P p hp t (x+a) := by
  have hc : Continuous (pointField P p hp t) :=
    Euler.SobolevPointEvaluation.representative_continuous P (sobolevPath P 3 p hp t)
  have he := Euler.SobolevPointEvaluation.pointEvaluation_eq P (coveringMap P x)
    (sobolevOrbit P 3 p hp a t)
    (fun y ↦ pointField P p hp t (y + coveringMap P a))
    (hc.comp (continuous_id.add continuous_const))
    (by
      rw [sobolevOrbit_value]
      exact (translate_ae P a (p t)).trans
        ((measurePreserving_translation P (coveringMap P a)).quasiMeasurePreserving.ae
          (pointField_ae P p hp t)))
  change Euler.SobolevPointEvaluation.pointEvaluation P (coveringMap P x)
    (sobolevOrbit P 3 p hp a t) = pointField P p hp t (coveringMap P (x+a))
  rw [coveringMap_add]
  exact he

end Euler.CylinderBoundedCover
