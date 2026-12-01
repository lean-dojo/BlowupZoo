/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Scalar.Representative
import Euler.Analysis.Cylinder.Support.Raw

public import Euler.Transverse.Source.Cylinder.Pressure.Mean
public import Euler.Analysis.Cylinder.Scalar.Classical
public import Euler.Analysis.Cylinder.Scalar.Primitive

/-!
# The normalized pressure in the transverse forward equation

The scalar L² primitive and the periodic integral are identified.
Its angular derivative closes equation (3.29) for the constructed physical
field. The pressure is smooth in the cylinder variables, has zero angular
mean, and retains the same spatial support.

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

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.LpCylinderPaths Euler.CylinderScalarPrimitive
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

/-- The bounded angular inverse applied to the solved scalar source. -/
@[expose] def pressurePath : C(Icc (0 : ℝ) T,CylinderL2 P ℝ) :=
  pathPrimitive P (includePath P S hS
    (pressureSource P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm))

/-- The pressure path has a smooth translation orbit. -/
theorem pressurePath_contDiff (hSc : IsCompact S)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (includePath P S hS f)))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate P a (a₀ : CylinderL2 P U))) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a
      (pressurePath P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm)) :=
  pathPrimitive_orbit_contDiff P _
    (pressureSource_contDiff P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm hSc hf ha₀)

end Euler.SourceCylinderEquation

namespace Euler.SourceCylinderClassical

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.LpCylinderPaths Euler.SourceCylinderEquation
  Euler.CylinderSmoothOrbit Euler.CylinderAngleAverage Euler.CylinderScalarPrimitive
  Euler.MetricTransport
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

/-- The normalized periodic pressure for the forward solution. -/
@[expose] def pressureField (t : Icc (0 : ℝ) T) : LiftDomain P → ℝ :=
  classicalPrimitive P
    (normalResidual P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m t)
    (normalResidual_continuous P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m
      (normal_ne_zero_of_lower T m cm hcm hm) t)
    (normalResidual_mean_zero P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t)

/-- The pointwise pressure represents the L² pressure path. -/
theorem pressureField_ae (t : Icc (0 : ℝ) T) :
    (pressurePath P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm t : LiftDomain P → ℝ)
    =ᵐ[liftMeasure P]
      pressureField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t :=
  primitive_ae_constructed P _
    (pressureSource_slice_contDiff P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm hSc hf ha₀ t)
    _ (normalResidual_continuous P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m
      (normal_ne_zero_of_lower T m cm hcm hm) t)
    (pressureSource_ae_normalResidual P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm t)
    (normalResidual_mean_zero P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t)

/-- The angular derivative holds at every real angle, including the period endpoints. -/
theorem pressureField_angle (t : Icc (0 : ℝ) T) (y : ℝ^3) (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦
      pressureField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t
        (y, (s : AddCircle P)))
      (normalResidual P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m t (y,(θ : AddCircle P))) θ :=
  classicalPrimitive_angle P _ _ _ y θ

/-- Each slice of the pointwise pressure is locally smooth. -/
theorem pressureField_smooth (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P
      (pressureField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t) x) :=
  classicalPrimitive_smooth P _ _ _
    (normalResidual_smooth P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m
      (normal_ne_zero_of_lower T m cm hcm hm) t) x

/-- Each slice of the pointwise pressure is continuous. -/
theorem pressureField_continuous (t : Icc (0 : ℝ) T) :
    Continuous
      (pressureField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t) :=
  smoothField_continuous P _
    (pressureField_smooth P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t)

/-- The normal residual vanishes outside the spatial support. -/
theorem normalResidual_zero_outside (t : Icc (0 : ℝ) T) (y : ℝ^3) (hy : y ∉ S)
    (θ : AddCircle P) :
    normalResidual P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m t (y,θ) = 0 := by
  have hforce : pointField P (includePath P S hS f) hf t (y,θ) = 0 := by
    rw [pointField_eq_representative]
    exact representative_zero_outside P S hS hSc.isClosed _ _ (f t).property (y,θ) hy
  have hv : field P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t (y,θ) = 0 := by
    by_contra h
    exact hy (field_tsupport_subset P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t (subset_closure h))
  simp only [normalResidual, hforce, hv, map_zero, inner_zero_right, mul_zero, sub_self, zero_div]

/-- The pointwise pressure vanishes outside the spatial support. -/
theorem pressureField_zero_outside (t : Icc (0 : ℝ) T) (y : ℝ^3) (hy : y ∉ S)
    (θ : AddCircle P) :
    pressureField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t (y,θ) = 0 :=
  classicalPrimitive_zero P _ _ _ y
    (normalResidual_zero_outside P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m t y hy) θ

/-- Equation (3.29) with the angular derivative of the normalized pressure. -/
theorem field_pressure_equation
    (hTangent : ∀ t x v, ⟪m.field t x, Q.field t x v⟫_ℝ = 0)
    (hRange : ∀ t x η, ⟪m.field t x, η⟫_ℝ = 0 → ∃ v, Q.field t x v = η)
    (hFlow : ∀ t x, Q₁.field t x = (M.field t x).comp (Q.field t x))
    (t : Icc (0 : ℝ) T) (y : ℝ^3) (θ : ℝ) :
    derivativeField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t (y,(θ : AddCircle P)) +
      M.field t y (field P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t (y,(θ : AddCircle P))) +
      deriv (fun s : ℝ ↦ pressureField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm
        hf₀ ha₀zero t (y,(s : AddCircle P))) θ • m.field t y =
      pointField P (includePath P S hS f) hf t (y,(θ : AddCircle P)) := by
  rw [(pressureField_angle P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀
          ha₀zero t y θ).deriv]
  exact field_balance P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m
    (normal_ne_zero_of_lower T m cm hcm hm) hTangent hRange hFlow t (y,(θ : AddCircle P))

end Euler.SourceCylinderClassical
