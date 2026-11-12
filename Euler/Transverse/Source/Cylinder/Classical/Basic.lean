/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Source.Cylinder.Regularity
public import Euler.Analysis.Cylinder.Time.Regularity
import Euler.Analysis.Cylinder.Support.Raw

/-!
# The solved forward field as a smooth cylinder field

The representative is recovered by bounded H3 evaluation of the
L² solution. It is jointly continuous, spatially and angularly smooth,
compactly supported, and has the pointwise time derivative within the closed interval.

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

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.LpCylinderTranslation Euler.LpCylinderPaths Euler.SourceCylinderEquation
  Euler.CylinderSmoothOrbit Euler.VolterraConvolution
open scoped ContDiff BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (S : Set ℝ^3) (hS : MeasurableSet S) (hSc : IsCompact S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (U →L[ℝ] ℝ^3))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Q.field t x v‖ ^ 2)
  (f : C(Icc (0 : ℝ) T, Supported period ℝ^3 S hS)) (a₀ : Supported period U S hS)
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a (includePath period S hS f)))
  (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate period a (a₀ : CylinderL2 period U)))

/-- The physical field, reconstructed from the solved L² class. -/
@[expose] def field (t : Icc (0 : ℝ) T) (x : LiftDomain period) : ℝ^3 :=
  pointField period (includePath period S hS (velocity period S hS T hT Q Q₁ c hc hQ f a₀))
    (velocity_contDiff period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀) t x

/-- The reconstructed product-rule time derivative. -/
@[expose] def derivativeField (t : Icc (0 : ℝ) T) (x : LiftDomain period) : ℝ^3 :=
  pointField period
      (includePath period S hS (velocityDerivative period S hS T hT Q Q₁ c hc hQ f a₀))
    (velocityDerivative_contDiff period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀) t x

/-- Each slice of the reconstructed field is locally smooth. -/
theorem field_smooth (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    ContDiff ℝ ∞
      (localFieldLift period (field period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t) x) :=
  pointField_smooth period _ _ t x

/-- Each slice of the reconstructed time derivative is locally smooth. -/
theorem derivativeField_smooth (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    ContDiff ℝ ∞
      (localFieldLift period (derivativeField period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t) x) :=
  pointField_smooth period _ _ t x

/-- The reconstructed field represents the L² velocity. -/
theorem field_ae (t : Icc (0 : ℝ) T) :
    (velocity period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period ℝ^3) =ᵐ[liftMeasure period]
      field period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t :=
  pointField_ae period (includePath period S hS (velocity period S hS T hT Q Q₁ c hc hQ f a₀))
    (velocity_contDiff period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀) t

/-- The reconstructed time derivative represents the L² velocity derivative. -/
theorem derivativeField_ae (t : Icc (0 : ℝ) T) :
    (velocityDerivative period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period ℝ^3)
    =ᵐ[liftMeasure period]
      derivativeField period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t :=
  pointField_ae period
      (includePath period S hS (velocityDerivative period S hS T hT Q Q₁ c hc hQ f a₀))
    (velocityDerivative_contDiff period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀) t

/-- The reconstructed field is supported in the spatial support set. -/
theorem field_tsupport_subset (t : Icc (0 : ℝ) T) :
    tsupport (field period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t) ⊆ spatialSet period S := by
  change tsupport (pointField period _ _ t) ⊆ _
  rw [pointField_eq_representative]
  exact representative_tsupport_subset period S hS hSc.isClosed _ _
    (velocity period S hS T hT Q Q₁ c hc hQ f a₀ t).property

/-- Inclusion in full cylinder L² preserves the time derivative. -/
private theorem fullVelocity_hasDerivWithinAt
    (hQt : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3,
      HasDerivWithinAt (fun s ↦ extendPath T hT Q.field s x)
        (extendPath T hT Q₁.field t x) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (includePath period S hS
      (velocity period S hS T hT Q Q₁ c hc hQ f a₀)))
      (includePath period S hS (velocityDerivative period S hS T hT Q Q₁ c hc hQ f a₀) t)
      (Icc (0 : ℝ) T) t := by
  let L : Supported period ℝ^3 S hS →L[ℝ] LiftL2 period := (Supported period ℝ^3 S hS).subtypeL
  exact L.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ)
    (velocity_hasDerivWithinAt period S hS T hT Q Q₁ c hc hQ f a₀ hQt t)

/-- At every cylinder point the field has its time derivative within the closed interval
`[0, T]`. -/
theorem field_hasDerivWithinAt
    (hQt : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3,
      HasDerivWithinAt (fun s ↦ extendPath T hT Q.field s x)
        (extendPath T hT Q₁.field t x) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    HasDerivWithinAt
      (fun s ↦ field period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ (projIcc 0 T hT s) x)
      (derivativeField period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t x) (Icc (0 : ℝ) T) t :=
  pointField_hasDerivWithinAt period T hT
    (includePath period S hS (velocity period S hS T hT Q Q₁ c hc hQ f a₀))
    (includePath period S hS (velocityDerivative period S hS T hT Q Q₁ c hc hQ f a₀))
    (velocity_contDiff period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀)
    (velocityDerivative_contDiff period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀)
    (fullVelocity_hasDerivWithinAt period S hS T hT Q Q₁ c hc hQ f a₀ hQt) t x

end Euler.SourceCylinderClassical
