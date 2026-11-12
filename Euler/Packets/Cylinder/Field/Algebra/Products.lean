/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Field.Algebra.Basic
public import Euler.Analysis.Cylinder.Paths.Advection
public import Euler.Analysis.Cylinder.Lp.Rectangular.Regularity
public import Euler.Analysis.Cylinder.Algebra.ConstantMap

/-!
# Products and coefficient maps of field witnesses

Field witnesses are closed under a fixed linear map, spatial and angular derivatives, scalar
products through a norm-one functional, bilinear maps, spatial advection, and multiplication by a
smooth coefficient path.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.CylinderSmoothOrbit
  Euler.LpCylinderTranslation Euler.CylinderPathProduct Euler.CylinderConstantMap
  Euler.LpCylinderRectangular Euler.MeanCoefficients Euler.MetricTransport Euler.CylinderSobolev
  Euler.PacketProfileRecursion
open scoped ContDiff BoundedContinuousFunction

variable {P T : ℝ} [Fact (0 < P)] {raw raw' : VectorField}

/-- The witness of `L ∘ raw` for a fixed linear map `L`. -/
@[expose] def map (G : Field P T raw) (L : ℝ^3 →L[ℝ] ℝ^3) :
    Field P T (fun z ↦ L (raw z)) :=
  ofLifted (pathMap P L G.path) (pathMap_orbit_contDiff P L G.path G.orbit)
    (fun t x ↦ L (pointField P G.path G.orbit t x))
    (fun t ↦ L.continuous.comp (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t)))
    (fun t ↦ by
      filter_upwards [map_ae P L (G.path t), pointField_ae P G.path G.orbit t] with x hL hG
      exact hL.trans (congrArg L hG))
    (fun t x θ ↦ congrArg L (G.raw_eq t x θ))

/-- The derivative of the raw field in the direction `i` of `(x, θ)`, with the derivative path. -/
@[expose] def derivative (G : Field P T raw) (i : Fin 4) :
    Field P T (fun z ↦ fderiv ℝ (fun y ↦ raw (z.1, y)) z.2 (standardDirection i)) where
  path := derivativePath P G.path i
  orbit := derivativePath_orbit P G.path G.orbit i
  raw_eq t x θ := by
    rw [G.raw_fderiv]
    exact (pointField_derivativePath P G.path G.orbit i t (x, (θ : AddCircle P))).symm

/-- The witness of `L(raw) raw'` for a norm-one functional `L`. -/
@[expose] def scalarProduct (G : Field P T raw) (H : Field P T raw')
    (L : ℝ^3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) : Field P T (fun z ↦ L (raw z) • raw' z) where
  path := scalarProductPath P L hL G.path H.path G.orbit H.orbit
  orbit := scalarProductPath_orbit P L hL G.path H.path G.orbit H.orbit
  raw_eq t x θ := by
    rw [G.raw_eq, H.raw_eq]
    exact (pointField_scalarProductPath P L hL G.path H.path G.orbit H.orbit t
        (x, (θ : AddCircle P))).symm

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance

/-- A smooth coefficient path multiplies a raw field without a new regularity premise. -/
@[expose] def multiply (G : Field P T raw) (A : C(Icc (0 : ℝ) T, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A))
    (coef : Euler.PacketPointJets.Domain → ℝ^3 →L[ℝ] ℝ^3)
    (hcoef : ∀ (t : Icc (0 : ℝ) T) x θ, coef (t, (x, θ)) = A t x) :
    Field P T (fun z ↦ coef z (raw z)) :=
  ofLifted (fullMultiplierMap P A G.path) (product_orbit_contDiff P A hA G.path G.orbit)
    (fun t x ↦ A t x.1 (pointField P G.path G.orbit t x))
    (fun t ↦ ((A t).continuous.comp continuous_fst).clm_apply
      (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t)))
    (fun t ↦ by
      filter_upwards [Euler.LpOperatorField.full_ae (liftMeasure P) (fieldLift P (A t)) (G.path t),
        pointField_ae P G.path G.orbit t] with x hM hG
      exact hM.trans (congrArg (A t x.1) hG))
    (fun t x θ ↦ by rw [hcoef, G.raw_eq])

end Euler.PacketCylinderField.Field
