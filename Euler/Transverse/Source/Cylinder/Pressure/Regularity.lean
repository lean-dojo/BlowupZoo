/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Source.Cylinder.Pressure.Field
public import Euler.Analysis.Cylinder.Scalar.Time

/-!
# The pointwise pressure as a path representative

The pressure integral is the bounded point evaluation of the L² pressure path, so it is the
jointly continuous scalar representative of that path.

## Main results

* `pressureField_eq_pointField`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.SourceCylinderClassical

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.SourceCylinderEquation Euler.CylinderScalarPrimitive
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
  (hf₀ : ∀ t, average P (f t : CylinderL2 P ℝ^3) = 0)
  (ha₀zero : average P (a₀ : CylinderL2 P U) = 0)

/-- The pointwise pressure is the bounded point evaluation of the pressure path. -/
theorem pressureField_eq_pointField (t : Icc (0 : ℝ) T) :
    pressureField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t =
      scalarPointField P (pressurePath P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm)
        (pressurePath_contDiff P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm hSc hf ha₀) t :=
  (scalarPointField_eq P _ _ t _
    (pressureField_continuous P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t)
    (pressureField_ae P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t)).symm

end Euler.SourceCylinderClassical
