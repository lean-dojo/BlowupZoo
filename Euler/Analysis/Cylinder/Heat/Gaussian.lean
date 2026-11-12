/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Lifted.GradientSpace
import Euler.Analysis.Cylinder.Lifted.WeakDerivative
import Euler.Analysis.Mollification.Cylinder.Basic
public import Euler.Analysis.Pressure.Regularity.SpatialRegularity
import Euler.Analysis.Sobolev.Pressure.SpatialInverse
public import Mathlib.Probability.Distributions.Gaussian.Real
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Gaussian averaging along a cylinder direction

`lineHeat a v f` averages the translation orbit `x ↦ τ_(x a) f` against the centered Gaussian of
variance `v`. It is a linear contraction, equal to the identity at variance zero, and variances add
under composition.

## Main definitions

* `lineOrbit`: the one-parameter translation orbit `x ↦ τ_(x a) f`
* `lineHeat`: Gaussian averaging with variance v along a cylinder direction
* `lineHeatOperator`: Gaussian averaging as a bounded operator

## Main results

* `lineOrbit_integrable`: the orbit is integrable against every finite measure
* `lineHeat_add`: Gaussian averaging is additive
* `lineHeat_smul`: Gaussian averaging is homogeneous
* `lineHeat_translation`: the heat average commutes with every cylinder translation
* `lineHeat_semigroup`: Gaussian variances add under composition
* `lineHeat_commute`: different coordinate heat averages commute, since all cylinder translations
  commute
* `lineHeat_eq_standardGaussian`: fixed standard-Gaussian representation of every
  nonnegative-variance average
* `lineHeat_continuous`: the Gaussian operators are strongly continuous in their nonnegative
  variance parameter

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.GaussianCylinderHeat

open MeasureTheory ProbabilityTheory Euler.LiftedGradientSpace Euler.PressureSpatialRegularity
  Euler.LiftedWeakDerivative Euler.CylinderMollifier
open scoped ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The one-parameter translation orbit `x ↦ τ_(x a) f`. -/
@[expose] def lineOrbit (a : LiftTangent) (f : LiftL2 period) (x : ℝ) : LiftL2 period :=
  translation period (translationPath period a x) f

/-- The translation orbit is continuous. -/
theorem lineOrbit_continuous (a : LiftTangent) (f : LiftL2 period) :
    Continuous (lineOrbit period a f) :=
  (translation_continuous period f).comp (translationPath_continuous period a)

/-- Translation preserves the L² norm along the orbit. -/
@[simp] theorem lineOrbit_norm (a : LiftTangent) (f : LiftL2 period) (x : ℝ) :
    ‖lineOrbit period a f x‖ = ‖f‖ := translation_norm period _ f

/-- The orbit starts at `f`. -/
@[simp] private theorem lineOrbit_zero (a : LiftTangent) (f : LiftL2 period) :
    lineOrbit period a f 0 = f := by
  rw [lineOrbit, translationPath_zero, translation_zero]

/-- The orbit is integrable against every finite measure. -/
theorem lineOrbit_integrable (a : LiftTangent) (f : LiftL2 period) (μ : Measure ℝ)
    [IsFiniteMeasure μ] :
    Integrable (lineOrbit period a f) μ :=
  Integrable.of_bound (lineOrbit_continuous period a f).aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall (fun x ↦ (lineOrbit_norm period a f x).le))

/-- Gaussian averaging with variance v along a cylinder direction. -/
@[expose] def lineHeat (a : LiftTangent) (v : ℝ≥0) (f : LiftL2 period) : LiftL2 period :=
  ∫ x, lineOrbit period a f x ∂gaussianReal 0 v

/-- At variance zero Gaussian averaging is the identity. -/
@[simp] theorem lineHeat_zero (a : LiftTangent) (f : LiftL2 period) :
    lineHeat period a 0 f = f := by
  simp [lineHeat]

/-- Gaussian averaging is contractive, including variance zero. -/
theorem lineHeat_norm_le (a : LiftTangent) (v : ℝ≥0) (f : LiftL2 period) :
    ‖lineHeat period a v f‖ ≤ ‖f‖ := by
  have h := norm_integral_le_of_norm_le
    (integrable_const ‖f‖ : Integrable (fun _ : ℝ ↦ ‖f‖) (gaussianReal 0 v))
    (f := lineOrbit period a f)
        (Filter.Eventually.of_forall (fun x ↦ (lineOrbit_norm period a f x).le))
  simpa [lineHeat, measureReal_def] using h

/-- Gaussian averaging is additive. -/
theorem lineHeat_add (a : LiftTangent) (v : ℝ≥0) (f g : LiftL2 period) :
    lineHeat period a v (f+g) = lineHeat period a v f + lineHeat period a v g := by
  simp only [lineHeat, lineOrbit, map_add]
  exact integral_add (lineOrbit_integrable period a f _) (lineOrbit_integrable period a g _)

/-- Gaussian averaging is homogeneous. -/
theorem lineHeat_smul (a : LiftTangent) (v : ℝ≥0) (c : ℝ) (f : LiftL2 period) :
    lineHeat period a v (c • f) = c • lineHeat period a v f := by
  simp only [lineHeat, lineOrbit, map_smul, integral_smul]

/-- Gaussian averaging as a bounded operator. -/
@[expose] def lineHeatOperator (a : LiftTangent) (v : ℝ≥0) : LiftL2 period →L[ℝ] LiftL2 period :=
  LinearMap.mkContinuous
    { toFun := lineHeat period a v
      map_add' := lineHeat_add period a v
      map_smul' := lineHeat_smul period a v }
    1 (fun f ↦ by simpa using lineHeat_norm_le period a v f)

/-- The operator form agrees with the Bochner integral. -/
@[simp] theorem lineHeatOperator_apply (a : LiftTangent) (v : ℝ≥0) (f : LiftL2 period) :
    lineHeatOperator period a v f = lineHeat period a v f := by rfl

/-- The heat average commutes with every cylinder translation. -/
theorem lineHeat_translation (a : LiftTangent) (v : ℝ≥0) (b : LiftDomain period)
    (f : LiftL2 period) :
    translation period b (lineHeat period a v f) =
      lineHeat period a v (translation period b f) := by
  change (translation period b).toContinuousLinearMap
      (∫ x, lineOrbit period a f x ∂gaussianReal 0 v) = _
  rw [← (translation period b).toContinuousLinearMap.integral_comp_comm
      (lineOrbit_integrable period a f _)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change translation period b (translation period (translationPath period a x) f) =
    translation period (translationPath period a x) (translation period b f)
  rw [translation_add, translation_add, add_comm b]

/-- A joint translation orbit is integrable against the product of two finite measures. -/
private theorem jointOrbit_integrable (a : LiftTangent) (f : LiftL2 period)
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun p : ℝ × ℝ ↦ lineOrbit period a f (p.1 + p.2)) (μ.prod ν) := by
  apply Integrable.of_bound ((lineOrbit_continuous period a f).comp
    (continuous_fst.add continuous_snd)).aestronglyMeasurable ‖f‖
  exact Filter.Eventually.of_forall (fun p ↦ (lineOrbit_norm period a f (p.1+p.2)).le)

/-- Gaussian variances add under composition. -/
theorem lineHeat_semigroup (a : LiftTangent) (v w : ℝ≥0) (f : LiftL2 period) :
    lineHeat period a v (lineHeat period a w f) = lineHeat period a (v+w) f := by
  have hconv : (gaussianReal 0 v) ∗ (gaussianReal 0 w) = gaussianReal 0 (v+w) := by
    simpa using (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v) (v₂ := w))
  calc
    _ = ∫ x, ∫ y, lineOrbit period a f (x+y) ∂gaussianReal 0 w ∂gaussianReal 0 v := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      rw [lineOrbit, lineHeat_translation]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro y
      simp only [lineOrbit, translationPath_add, translation_add]
      rw [add_comm (translationPath period a y)]
    _ = ∫ p : ℝ × ℝ, lineOrbit period a f (p.1+p.2) ∂(gaussianReal 0 v).prod (gaussianReal 0 w) :=
      (integral_prod _ (jointOrbit_integrable period a f _ _)).symm
    _ = ∫ x, lineOrbit period a f x ∂(gaussianReal 0 v ∗ gaussianReal 0 w) := by
      rw [Measure.conv]
      exact (integral_map_of_stronglyMeasurable
        (show Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) by fun_prop)
        (lineOrbit_continuous period a f).stronglyMeasurable).symm
    _ = _ := by rw [hconv]; rfl

/-- Different coordinate heat averages commute, since all cylinder translations commute. -/
theorem lineHeat_commute (a b : LiftTangent) (v w : ℝ≥0) (f : LiftL2 period) :
    lineHeat period a v (lineHeat period b w f) = lineHeat period b w (lineHeat period a v f) := by
  change (lineHeatOperator period a v) (∫ x, lineOrbit period b f x ∂gaussianReal 0 w) = _
  rw [← (lineHeatOperator period a v).integral_comp_comm (lineOrbit_integrable period b f _)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  exact (lineHeat_translation period a v (translationPath period b x) f).symm

/-- Fixed standard-Gaussian representation of every nonnegative-variance average. -/
theorem lineHeat_eq_standardGaussian (a : LiftTangent) (v : ℝ≥0) (f : LiftL2 period) :
    lineHeat period a v f =
      ∫ x, lineOrbit period a f (Real.sqrt (v : ℝ) * x) ∂gaussianReal 0 1 := by
  have hvar : (⟨Real.sqrt (v : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) * 1 = v := by
    ext
    simp [Real.sq_sqrt v.coe_nonneg]
  have hmap := gaussianReal_map_const_mul (μ := 0) (v := (1 : ℝ≥0)) (Real.sqrt (v : ℝ))
  have hmap' : Measure.map (fun x ↦ Real.sqrt (v : ℝ) * x) (gaussianReal 0 1) =
      gaussianReal 0 v := by cas
  clear hmap hvar
  rw [lineHeat, ← hmap', integral_map_of_stronglyMeasurable (by fun_prop)
    (lineOrbit_continuous period a f).stronglyMeasurable]

/-- The Gaussian operators are strongly continuous in their nonnegative variance parameter. -/
theorem lineHeat_continuous (a : LiftTangent) (f : LiftL2 period) :
    Continuous (fun v : ℝ≥0 ↦ lineHeat period a v f) := by
  simp_rw [lineHeat_eq_standardGaussian]
  apply continuous_of_dominated
    (bound := fun _ : ℝ ↦ ‖f‖)
  · intro v
    exact ((lineOrbit_continuous period a f).comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable
  · intro v
    exact Filter.Eventually.of_forall (fun x ↦ (lineOrbit_norm period a f _).le)
  · exact integrable_const _
  · apply Filter.Eventually.of_forall
    intro x
    exact (lineOrbit_continuous period a f).comp
      ((Real.continuous_sqrt.comp continuous_subtype_val).mul_const x)

end Euler.GaussianCylinderHeat
