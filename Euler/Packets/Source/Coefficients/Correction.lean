/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Coefficients.Operators.Tower
public import Euler.Packets.Coefficients.Algebra
public import Euler.Transverse.Packets.Forcing

/-!
# Correction coefficients of the source packet

The correction equation (3.51) has the coefficients `G = F⁻¹F⁻ᵀ`, `2F⁻¹Fₜ` and `κF⁻¹∂ᵢF` built from
the parent deformation `F`, its time derivative `Fₜ` and its inverse, with `K = FᵀF` as in (3.46).
Each of these matrices is read off the transverse packet data as a `Coefficient` on the source time
interval and lifted to a `CoefficientTower` on the periodic lift. The order-zero terms carry the
positive sign of the transformed equation; the correction source applies the negative pressure
projection afterwards. The evaluation lemmas such as `metricTower_apply` unfold every coefficient to
the underlying frame fields.

## Main definitions

* `metricCoefficient`, `inverseMetricCoefficient`: the pressure metric `G` and its inverse `K`.
* `linearCoefficient`, `quadraticCoefficient`: the coefficients `2F⁻¹Fₜ` and `κF⁻¹∂ᵢF`.
* `metricTower`, `inverseMetricTower`, `linearTower`, `quadraticTower`: the same coefficients as
  towers on the periodic lift.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketCorrectionCoefficients

open Set ContinuousLinearMap Euler.PacketPointJets Euler.PacketCylinderField
  Euler.LiftedGradientSpace Euler.AllOrderCorrectionData

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U)

/-- The deformation `F` at a clamped time and a spatial point. -/
@[expose] def rawFrame (z : Domain) : ℝ^3 →L[ℝ] ℝ^3 :=
  D.F.field (D.clamp z.1) z.2.1

/-- The time derivative `Fₜ` at a clamped time and a spatial point. -/
@[expose] def rawFrameTime (z : Domain) : ℝ^3 →L[ℝ] ℝ^3 :=
  D.F₁.field (D.clamp z.1) z.2.1

/-- The inverse deformation `F⁻¹` at a clamped time and a spatial point. -/
@[expose] def rawInverse (z : Domain) : ℝ^3 →L[ℝ] ℝ^3 :=
  D.FInv.field (D.clamp z.1) z.2.1

/-- The deformation `F` as a smooth coefficient on the source interval. -/
@[expose] def frameCoefficient : Coefficient D.T (rawFrame D) where
  path := D.F.field
  orbit := D.F.translation_contDiff
  raw_eq t x θ := by simp only [rawFrame, Euler.TransversePacketProvider.Data.clamp_coe]

/-- The time derivative `Fₜ` as a smooth coefficient on the source interval. -/
@[expose] def frameTimeCoefficient : Coefficient D.T (rawFrameTime D) where
  path := D.F₁.field
  orbit := D.F₁.translation_contDiff
  raw_eq t x θ := by simp only [rawFrameTime, Euler.TransversePacketProvider.Data.clamp_coe]

/-- The inverse deformation `F⁻¹` as a smooth coefficient on the source interval. -/
@[expose] def inverseCoefficient : Coefficient D.T (rawInverse D) where
  path := D.FInv.field
  orbit := D.FInv.translation_contDiff
  raw_eq t x θ := by simp only [rawInverse, Euler.TransversePacketProvider.Data.clamp_coe]

/-- The pressure metric `G = F⁻¹F⁻ᵀ` of (3.46), pointwise. -/
@[expose] def rawMetric (z : Domain) : ℝ^3 →L[ℝ] ℝ^3 :=
  (rawInverse D z).comp (rawInverse D z).adjoint

/-- The inverse pressure metric `K = FᵀF` of (3.46), pointwise. -/
@[expose] def rawInverseMetric (z : Domain) : ℝ^3 →L[ℝ] ℝ^3 :=
  (rawFrame D z).adjoint.comp (rawFrame D z)

/-- The linear coefficient `2F⁻¹Fₜ` of the correction equation (3.51), pointwise. -/
@[expose] def rawLinear (z : Domain) : ℝ^3 →L[ℝ] ℝ^3 :=
  (2 : ℝ) • (rawInverse D z).comp (rawFrameTime D z)

/-- The quadratic coefficient `κF⁻¹∂ᵢF` of the correction equation (3.51) in direction `i`,
pointwise. -/
@[expose] def rawQuadratic (κ : ℝ) (i : Fin 3) (z : Domain) : ℝ^3 →L[ℝ] ℝ^3 :=
  κ • (rawInverse D z).comp
    (fderiv ℝ (fun x ↦ rawFrame D (z.1, (x, z.2.2))) z.2.1
      (EuclideanSpace.single i 1))

/-- The pressure metric `G` as a coefficient, built from `F⁻¹` and its adjoint. -/
@[expose] def metricCoefficient : Coefficient D.T (rawMetric D) :=
  (inverseCoefficient D).comp (inverseCoefficient D).adjoint

/-- The inverse metric `K` as a coefficient, built from `F` and its adjoint. -/
@[expose] def inverseMetricCoefficient : Coefficient D.T (rawInverseMetric D) :=
  (frameCoefficient D).adjoint.comp (frameCoefficient D)

/-- The linear coefficient `2F⁻¹Fₜ` as a coefficient. -/
@[expose] def linearCoefficient : Coefficient D.T (rawLinear D) :=
  ((inverseCoefficient D).comp (frameTimeCoefficient D)).smul 2

/-- The quadratic coefficient `κF⁻¹∂ᵢF` as a coefficient, using the spatial derivative of `F`. -/
@[expose] def quadraticCoefficient (κ : ℝ) (i : Fin 3) : Coefficient D.T (rawQuadratic D κ i) :=
  ((inverseCoefficient D).comp
    ((frameCoefficient D).spatialDerivative (EuclideanSpace.single i 1))).smul κ

/-- The metric coefficient path is `F⁻¹(F⁻¹)*`. -/
@[simp] theorem metricCoefficient_apply (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    (metricCoefficient D).path t x =
      (D.FInv.field t x).comp (D.FInv.field t x).adjoint := by rfl

/-- The inverse metric coefficient path is `F*F`. -/
@[simp] theorem inverseMetricCoefficient_apply (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    (inverseMetricCoefficient D).path t x =
      (D.F.field t x).adjoint.comp (D.F.field t x) := by rfl

/-- The linear coefficient path is `2F⁻¹Fₜ`. -/
@[simp] theorem linearCoefficient_apply (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    (linearCoefficient D).path t x =
      (2 : ℝ) • (D.FInv.field t x).comp (D.F₁.field t x) := by rfl

/-- The quadratic coefficient path is `κF⁻¹` composed with the `i`-th spatial derivative of `F`. -/
private theorem quadraticCoefficient_apply (κ : ℝ) (i : Fin 3)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    (quadraticCoefficient D κ i).path t x =
      κ • (D.FInv.field t x).comp
        (fderiv ℝ (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x
          (EuclideanSpace.single i 1)) := by
  change κ • (D.FInv.field t x).comp
    (((frameCoefficient D).spatialDerivative (EuclideanSpace.single i 1)).path t x) = _
  rw [Coefficient.spatialDerivative_path_apply]
  rfl

variable (P : ℝ) [Fact (0 < P)]

/-- The metric `G` as a coefficient tower on the periodic lift. -/
@[expose] def metricTower : CoefficientTower P D.T :=
  (metricCoefficient D).toCoefficientTower P

/-- The inverse metric `K` as a coefficient tower on the periodic lift. -/
@[expose] def inverseMetricTower : CoefficientTower P D.T :=
  (inverseMetricCoefficient D).toCoefficientTower P

/-- The linear coefficient `2F⁻¹Fₜ` as a coefficient tower on the periodic lift. -/
@[expose] def linearTower : CoefficientTower P D.T :=
  (linearCoefficient D).toCoefficientTower P

/-- The quadratic coefficient `κF⁻¹∂ᵢF` as a coefficient tower on the periodic lift. -/
@[expose] def quadraticTower (κ : ℝ) (i : Fin 3) : CoefficientTower P D.T :=
  (quadraticCoefficient D κ i).toCoefficientTower P

/-- The metric tower evaluates to `F⁻¹(F⁻¹)*` at the spatial component of a lifted point. -/
@[simp] theorem metricTower_apply (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ((metricTower D P).coefficient t).coefficient x =
      (D.FInv.field t x.1).comp (D.FInv.field t x.1).adjoint := by rfl

/-- The inverse metric tower evaluates to `F*F` at the spatial component of a lifted point. -/
@[simp] theorem inverseMetricTower_apply (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ((inverseMetricTower D P).coefficient t).coefficient x =
      (D.F.field t x.1).adjoint.comp (D.F.field t x.1) := by rfl

/-- The linear tower evaluates to `2F⁻¹Fₜ` at the spatial component of a lifted point. -/
@[simp] theorem linearTower_apply (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ((linearTower D P).coefficient t).coefficient x =
      (2 : ℝ) • (D.FInv.field t x.1).comp (D.F₁.field t x.1) := by rfl

/-- The quadratic tower evaluates to `κF⁻¹∂ᵢF` at the spatial component of a lifted point. -/
theorem quadraticTower_apply (κ : ℝ) (i : Fin 3)
    (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ((quadraticTower D P κ i).coefficient t).coefficient x =
      κ • (D.FInv.field t x.1).comp
        (fderiv ℝ (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x.1
          (EuclideanSpace.single i 1)) :=
  quadraticCoefficient_apply D κ i t x.1

end Euler.PacketCorrectionCoefficients
