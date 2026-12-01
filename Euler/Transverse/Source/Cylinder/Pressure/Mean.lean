/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Angle.Average.Evolution
public import Euler.Transverse.Source.Cylinder.Pressure.Source
public import Euler.Transverse.Source.Cylinder.Classical.Equation
import Euler.Analysis.Cylinder.Scalar.Average

/-!
# The solved normal pressure source has zero angular mean

The transverse solve preserves the angular zero mode: mean-zero forcing and initial
coordinates give mean-zero projected forcing, coordinates and physical velocity. The zero mode
is then transferred from the Duhamel solution to the continuous scalar representative of the
pressure source.

## Main results

* `Euler.SourceCylinderEquation.coordinates_average_zero`
* `Euler.SourceCylinderEquation.pressureSource_average_zero`
* `Euler.SourceCylinderClassical.normalResidual_mean_zero`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.SourceCylinderEquation

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.LpCylinderRectangular Euler.SourceForwardCoefficient
  Euler.SourceCylinderForcing Euler.SourceCylinderForward Euler.CylinderAngleAverage
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (S : Set ℝ^3) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Q.field t x v‖ ^ 2)
  (f : C(Icc (0 : ℝ) T, Supported P E S hS)) (a₀ : Supported P U S hS)

/-- Forcing with zero angular mean has projected forcing with zero angular mean. -/
private theorem projectedForcing_average_zero
    (hf : ∀ t, average P (f t : CylinderL2 P E) = 0) (t : Icc (0 : ℝ) T) :
    average P (projectedForcing P S hS Q c hc hQ f t : CylinderL2 P U) = 0 := by
  change average P (fullOperatorMap P (sourceForcing Q c hc hQ t) (f t : CylinderL2 P E)) = 0
  rw [average_fullOperator, hf t, map_zero]

/-- The Gram-projected Duhamel coordinate solution has zero angular mean. -/
private theorem coordinates_average_zero
    (hf : ∀ t, average P (f t : CylinderL2 P E) = 0)
    (ha₀ : average P (a₀ : CylinderL2 P U) = 0) (t : Icc (0 : ℝ) T) :
    average P (coordinates P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P U) = 0 :=
  solution_full_average_zero P S hS T hT (sourceGenerator Q Q₁ c hc hQ)
    (evolution P T hT Q Q₁ c hc hQ S hS)
    (projectedForcing P S hS Q c hc hQ f) a₀
    (projectedForcing_average_zero P S hS T Q c hc hQ f hf) ha₀ t

/-- Reconstruction by the frame preserves the zero mode. -/
theorem velocity_average_zero
    (hf : ∀ t, average P (f t : CylinderL2 P E) = 0)
    (ha₀ : average P (a₀ : CylinderL2 P U) = 0) (t : Icc (0 : ℝ) T) :
    average P (velocity P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P E) = 0 := by
  change average P (fullOperatorMap P (Q.field t)
    (coordinates P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P U)) = 0
  rw [average_fullOperator, coordinates_average_zero P S hS T hT Q Q₁ c hc hQ f a₀ hf ha₀ t,
    map_zero]

end Euler.SourceCylinderEquation

end

/-! ### The pressure source -/

noncomputable section

namespace Euler.SourceCylinderEquation

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.LpCylinderRectangular Euler.SourceNormalCoefficient
  Euler.CylinderAngleAverage
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (S : Set ℝ^3) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (U →L[ℝ] ℝ^3))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Q.field t x v‖ ^ 2)
  (f : C(Icc (0 : ℝ) T, Supported P ℝ^3 S hS)) (a₀ : Supported P U S hS)
  (M : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3))
  (m : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 ℝ^3)
  (cm : ℝ) (hcm : 0 < cm) (hm : ∀ t x, cm ≤ ‖m.field t x‖ ^ 2)

/-- With mean-zero forcing and initial data, the pressure source has zero angular mean. -/
private theorem pressureSource_average_zero
    (hf₀ : ∀ t, average P (f t : CylinderL2 P ℝ^3) = 0)
    (ha₀ : average P (a₀ : CylinderL2 P U) = 0) (t : Icc (0 : ℝ) T) :
    average P (pressureSource P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm t :
      CylinderL2 P ℝ) = 0 := by
  change average P (fullOperatorMap P (normalFunctional m cm hcm hm t)
    ((f t : CylinderL2 P ℝ^3) - (2 : ℝ) • fullOperatorMap P (M.field t)
      (velocity P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P ℝ^3))) = 0
  rw [average_fullOperator, map_sub, map_smul, average_fullOperator,
    velocity_average_zero P S hS T hT Q Q₁ c hc hQ f a₀ hf₀ ha₀ t,
    hf₀ t, map_zero, smul_zero, sub_self, map_zero]

/-- Each slice of the pressure source has a smooth translation orbit. -/
theorem pressureSource_slice_contDiff (hSc : IsCompact S)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (includePath P S hS f)))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate P a (a₀ : CylinderL2 P U)))
    (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate P a
      (pressureSource P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm t : CylinderL2 P ℝ)) := by
  exact (ContinuousMap.evalCLM ℝ t : C(Icc (0 : ℝ) T,CylinderL2 P ℝ) →L[ℝ]
    CylinderL2 P ℝ).contDiff.comp
      (pressureSource_contDiff P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm hSc hf ha₀)

end Euler.SourceCylinderEquation

namespace Euler.SourceCylinderClassical

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.SourceCylinderEquation Euler.CylinderSmoothOrbit
  Euler.CylinderAngleAverage
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (S : Set ℝ^3) (hS : MeasurableSet S) (hSc : IsCompact S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (U →L[ℝ] ℝ^3))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Q.field t x v‖ ^ 2)
  (f : C(Icc (0 : ℝ) T, Supported P ℝ^3 S hS)) (a₀ : Supported P U S hS)
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (includePath P S hS f)))
  (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate P a (a₀ : CylinderL2 P U)))
  (M : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3))
  (m : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 ℝ^3)
  (cm : ℝ) (hcm : 0 < cm) (hm : ∀ t x, cm ≤ ‖m.field t x‖ ^ 2)

omit [Fact (0 < P)] in
include hcm hm in
/-- The positive lower bound keeps the normal field away from zero. -/
theorem normal_ne_zero_of_lower (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    m.field t x ≠ 0 := by
  intro he
  have h := hm t x
  rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  exact (not_le_of_gt hcm) h

/-- The scalar L² class represents the normal quotient. -/
theorem pressureSource_ae_normalResidual (t : Icc (0 : ℝ) T) :
    (pressureSource P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm t : CylinderL2 P ℝ)
    =ᵐ[liftMeasure P]
      normalResidual P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m t := by
  filter_upwards [pressureSource_ae P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm t,
    field_ae P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t,
    pointField_ae P (includePath P S hS f) hf t] with x hs hv hforce
  change (f t : CylinderL2 P ℝ^3) x = pointField P (includePath P S hS f) hf t x at hforce
  rw [hs, hv, hforce]
  rfl

include hcm hm in
/-- Zero mean of the forcing and initial coordinate implies zero mean of the
pressure source of the constructed solution. -/
theorem normalResidual_mean_zero
    (hf₀ : ∀ t, average P (f t : CylinderL2 P ℝ^3) = 0)
    (ha₀zero : average P (a₀ : CylinderL2 P U) = 0)
    (t : Icc (0 : ℝ) T) (y : ℝ^3) :
    (∫ s in (0 : ℝ)..P,
      normalResidual P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m t (y,(s : AddCircle P))) = 0 := by
  exact Euler.CylinderScalarPrimitive.scalar_mean_zero P
    (pressureSource P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm t)
    (pressureSource_slice_contDiff P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm hSc hf ha₀ t)
    (normalResidual P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m t)
    (normalResidual_continuous P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m
      (normal_ne_zero_of_lower T m cm hcm hm) t)
    (pressureSource_ae_normalResidual P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm t)
    (pressureSource_average_zero P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm hf₀ ha₀zero t) y

end Euler.SourceCylinderClassical

end
