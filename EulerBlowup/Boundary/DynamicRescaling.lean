/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.RescaledSystem
public import PDE.Fluid.Boussinesq.VorticityStream.DynamicRescaling.Basic
import PDE.Fluid.Boussinesq.VorticityStream.DynamicRescaling.Calculus
import PDE.Fluid.Boussinesq.VorticityStream.DynamicRescaling.Equations
import PDE.Representations.Similarity.Calculus
import PDE.FDeriv.Calculus
import PDE.FDeriv.Laplacian.Congruence
import PDE.Analysis.Calculus.LocalExtension

/-!
# Dynamic rescaling in wall coordinates

## Motivation

For the inviscid, unforced 3D axisymmetric Euler equations with swirl in a periodic cylinder
with a solid wall, if fields solve the wall system in physical variables, do the dynamically
rescaled fields solve the two transport equations of the rescaled system (6.13) of Part I, and
with which term for the vorticity rate? (the rescaling of the Euler part, used in step 1 of the
Euler outline; question `bb-steps`)

## The idea

In the wall coordinates `w = (z, 1 - r)` the change of variables (6.8)-(6.10) of Chen and Hou,
Part I, is the pure dilation `w = C_l(τ) x` of the Boussinesq rescaling, with amplitudes `C_θ`,
`C_ω` and `C_ω C_l⁻²` for `θ`, `ω` and `φ`. So the rescaled fields are
`Boussinesq.dynamicallyRescaledFields data F` of the physical wall fields `F`, and the scale
laws are those of the Boussinesq rescaling: `C_ω' = c_ω C_ω`, `C_l' = -c_l C_l`,
`C_θ' = c_θ C_θ` and `t' = C_ω` (`Boussinesq.SatisfiesDynamicScaleODEsAt`), with
`C_θ C_l = C_ω²` for the source of the vorticity equation.

The residual of an equation is its left side minus its right side. The chain rule gives the
time derivative of a rescaled field, the dilation term `c_l x · ∇`, the advection by the
Boussinesq part `(-φ_y, φ_x)` of the velocity and the wall correction `(C_l / r) φ ∂ₓ`, each as
a multiple of the same term of the physical fields. At every rescaled point the rescaled
residuals of (6.13) are therefore fixed multiples of the physical residuals at the physical
point `C_l x` and time `t(τ)`:

```text
temperature:  C_θ C_ω,     vorticity:  C_ω².
```

The vorticity identity includes the term `c_ω ω` of (6.13), which the version of 9 December 2026
prints: the time derivative of the amplitude `C_ω` produces it, exactly as in the Boussinesq
equation (2.8). The radius is invariant, `1 - C_l y = 1 - (C_l x)_y`, so the cylindrical
coefficients `C_l / r` and `r⁻⁴` of the two equations transform with the right powers of `C_l`.

## Main results

* `temperatureResidual_dynamicallyRescaledFields`: the rescaled temperature residual is
  `C_θ C_ω` times the physical residual (`C_l = 1`, zero rates) at `(C_l x, t(τ))`. It holds for
  **all** rescaling data and fields, at every point and time where the four scale laws hold,
  `C_l ≠ 0`, the temperature is jointly differentiable in space and time and the stream function
  is differentiable in space.
* `vorticityResidual_dynamicallyRescaledFields`: the rescaled vorticity residual, with the term
  `c_ω ω`, is `C_ω²` times the physical residual (**all** rescaling data and fields, with the
  same hypotheses for the vorticity, a differentiable temperature slice and `C_θ C_l = C_ω²`).
* `advectiveDerivative_congr_advecting`: the advective derivative at a point depends on the
  advecting field only through its value at the point (**all** fields, any dimension).

## Relations

The residuals `temperatureResidual` and `vorticityResidual` and the splitting
`advectiveDerivative_transportVelocity` of the transport term are from `RescaledSystem.lean`.
The derivatives of the rescaled fields in time and space and the velocity of the rescaled
stream function are the lemmas of the Boussinesq dynamic rescaling of PDEAtlas, which this
module reuses because the change of variables is the same dilation.

`Normalization/Rescaling.lean` applies the two identities to a solution near the wall and its
normalized rescaling: `IsWallNormalizationSetting.temperature_equation` and
`IsWallNormalizationSetting.vorticity_equation` conclude that the rescaled residuals vanish.

## What stays open

The scale laws are hypotheses at the time considered; `Normalization/Rescaling.lean` builds a
rescaling that satisfies them. The stream function equation and the velocity of the rescaled
fields are not treated here: `Normalization/Scaling.lean` has the dilation of the stream
function of the cell.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.8)-(6.13).
-/

@[expose] public section

open PDE (laplacian advectiveDerivative partialDeriv)

open PDE (gradient_apply_eq_partialDeriv)

namespace Euler.BoundaryBlowup

open EuclideanSpace Filter
open Boussinesq IncompressibleFlow PDE.Representations.Similarity
open scoped Topology

set_option linter.missingDocs true

noncomputable section

/-- The advective derivative only sees the advecting field at the evaluation point. -/
theorem advectiveDerivative_congr_advecting {n : ℕ} {u u' : ℝ^n → ℝ^n} (f : ℝ^n → ℝ)
    {x : ℝ^n} (h : u x = u' x) :
    advectiveDerivative u f x = advectiveDerivative u' f x := by
  simp [advectiveDerivative, h]

/-- Advection of a rescaled scalar with amplitude `A` by the Boussinesq part of the rescaled
velocity carries the factor `A C_ω`. -/
private theorem velocityAdvection_rescaled (data : DynamicRescalingData)
    (fields : VorticityStreamFields) (f : ℝ^2 → ℝ → ℝ) (A : ℝ) (x : ℝ^2) (τ : ℝ)
    (hscale : data.spatialScale τ ≠ 0)
    (hstream : DifferentiableAt ℝ (fun y ↦ fields.streamFunction y (data.physicalTime τ))
      (dynamicSimilarityPoint data x τ))
    (hf : DifferentiableAt ℝ (fun y ↦ f y (data.physicalTime τ))
      (dynamicSimilarityPoint data x τ)) :
    advectiveDerivative
        (fun y ↦ vorticityStreamVelocity (dynamicallyRescaledFields data fields) y τ)
        (fun y ↦ A * f (data.spatialScale τ • y) (data.physicalTime τ)) x =
      A * data.vorticityScale τ *
        advectiveDerivative (fun y ↦ vorticityStreamVelocity fields y (data.physicalTime τ))
          (fun y ↦ f y (data.physicalTime τ)) (dynamicSimilarityPoint data x τ) := by
  rw [advectiveDerivative_congr_advecting _
    (u' := fun y ↦ (data.vorticityScale τ / data.spatialScale τ) •
      (fun z ↦ vorticityStreamVelocity fields z (data.physicalTime τ))
        (centeredDilation (data.spatialScale τ) 0 y))
    (by simpa [centeredDilation, dynamicSimilarityPoint] using
      vorticityStreamVelocity_dynamicallyRescaledFields data fields x τ hstream)]
  rw [show (fun y ↦ A * f (data.spatialScale τ • y) (data.physicalTime τ)) =
      fun y ↦ A • (fun z ↦ f z (data.physicalTime τ))
        (centeredDilation (data.spatialScale τ) 0 y) by
    funext y
    simp [centeredDilation, smul_eq_mul]]
  rw [advectiveDerivative_smul_comp_centered_dilation
    (fun z ↦ vorticityStreamVelocity fields z (data.physicalTime τ))
    (fun z ↦ f z (data.physicalTime τ))
    (data.vorticityScale τ / data.spatialScale τ) A (data.spatialScale τ) 0 x
    (by simpa [dynamicSimilarityPoint, centeredDilation] using hf)]
  simp only [smul_eq_mul, centeredDilation, sub_zero, dynamicSimilarityPoint]
  field_simp

/-- **The temperature residual under the rescaling.** At a rescaled time where the scale laws
hold and `C_l ≠ 0`, the residual of the temperature equation of (6.13) for the rescaled fields
at `x` is `C_θ C_ω` times the residual of the physical equation (`C_l = 1`, zero rates) at the
physical point `C_l x` and time `t(τ)`. So the rescaled fields solve the rescaled equation where
the physical fields solve the physical one. Proof: the chain rule for the time derivative, the
dilation term, the advection by the Boussinesq part of the velocity and the wall correction,
then algebra. -/
theorem temperatureResidual_dynamicallyRescaledFields (data : DynamicRescalingData)
    (fields : VorticityStreamFields) (x : ℝ^2) (τ : ℝ)
    (hlaws : SatisfiesDynamicScaleODEsAt data τ) (hscale : data.spatialScale τ ≠ 0)
    (htemperature : DifferentiableAt ℝ (Function.uncurry fields.temperature)
      (dynamicSimilarityPoint data x τ, data.physicalTime τ))
    (hstream : DifferentiableAt ℝ (fun y ↦ fields.streamFunction y (data.physicalTime τ))
      (dynamicSimilarityPoint data x τ)) :
    temperatureResidual (dynamicallyRescaledFields data fields) data.spatialScale
        data.spatialRate data.temperatureRate x τ =
      data.temperatureScale τ * data.vorticityScale τ *
        temperatureResidual fields (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
          (dynamicSimilarityPoint data x τ) (data.physicalTime τ) := by
  have hspatial : DifferentiableAt ℝ (fun y ↦ fields.temperature y (data.physicalTime τ))
      (dynamicSimilarityPoint data x τ) := by
    have hslice : DifferentiableAt ℝ (fun y : ℝ^2 ↦ (y, data.physicalTime τ))
        (dynamicSimilarityPoint data x τ) := by fun_prop
    exact htemperature.comp (dynamicSimilarityPoint data x τ) hslice
  unfold temperatureResidual
  rw [advectiveDerivative_transportVelocity, advectiveDerivative_transportVelocity]
  change deriv (fun s ↦ rescaledTemperature data fields x s) τ +
      (advectiveDerivative (fun y ↦ data.spatialRate τ • y)
          (fun y ↦ rescaledTemperature data fields y τ) x +
        advectiveDerivative
          (fun y ↦ vorticityStreamVelocity (dynamicallyRescaledFields data fields) y τ)
          (fun y ↦ data.temperatureScale τ *
            fields.temperature (data.spatialScale τ • y) (data.physicalTime τ)) x +
        data.spatialScale τ / radius (data.spatialScale τ) x *
            rescaledStreamFunction data fields x τ *
          (∂[(0 : Fin 2)] (fun y ↦ rescaledTemperature data fields y τ)) x) -
      data.temperatureRate τ * rescaledTemperature data fields x τ = _
  rw [deriv_rescaledTemperature data fields x τ hlaws htemperature,
    dilationAdvection_rescaledTemperature data fields x τ hspatial,
    velocityAdvection_rescaled data fields fields.temperature _ x τ hscale hstream hspatial,
    partialDeriv_rescaledTemperature data fields 0 x τ hspatial]
  simp only [advectiveDerivative, zero_smul, map_zero, rescaledTemperature, dynamicPullback,
    rescaledStreamFunction, smul_eq_mul, partialDeriv, dynamicSimilarityPoint, radius,
    PiLp.smul_apply, one_mul]
  field_simp
  ring

/-- **The vorticity residual under the rescaling.** With the scale laws, `C_l ≠ 0` and
`C_θ C_l = C_ω²`, the residual of the vorticity equation of (6.13), with the term `c_ω ω`, for
the rescaled fields at `x` is `C_ω²` times the residual of the physical equation at `C_l x` and
`t(τ)`. The identity shows that the term `c_ω ω` belongs to the rescaled equation. Proof: as
for the temperature. The source `θ_x / r⁴` of the rescaled fields has the amplitude `C_θ C_l`,
which is `C_ω²` by the hypothesis, and the radius is the same at `x` and at `C_l x`. -/
theorem vorticityResidual_dynamicallyRescaledFields (data : DynamicRescalingData)
    (fields : VorticityStreamFields) (x : ℝ^2) (τ : ℝ)
    (hlaws : SatisfiesDynamicScaleODEsAt data τ) (hscale : data.spatialScale τ ≠ 0)
    (hsource : data.temperatureScale τ * data.spatialScale τ = data.vorticityScale τ ^ 2)
    (hvorticity : DifferentiableAt ℝ (Function.uncurry fields.vorticity)
      (dynamicSimilarityPoint data x τ, data.physicalTime τ))
    (htemperature : DifferentiableAt ℝ (fun y ↦ fields.temperature y (data.physicalTime τ))
      (dynamicSimilarityPoint data x τ))
    (hstream : DifferentiableAt ℝ (fun y ↦ fields.streamFunction y (data.physicalTime τ))
      (dynamicSimilarityPoint data x τ)) :
    vorticityResidual (dynamicallyRescaledFields data fields) data.spatialScale
        data.spatialRate data.vorticityRate x τ =
      data.vorticityScale τ ^ 2 *
        vorticityResidual fields (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
          (dynamicSimilarityPoint data x τ) (data.physicalTime τ) := by
  have hspatial : DifferentiableAt ℝ (fun y ↦ fields.vorticity y (data.physicalTime τ))
      (dynamicSimilarityPoint data x τ) := by
    have hslice : DifferentiableAt ℝ (fun y : ℝ^2 ↦ (y, data.physicalTime τ))
        (dynamicSimilarityPoint data x τ) := by fun_prop
    exact hvorticity.comp (dynamicSimilarityPoint data x τ) hslice
  unfold vorticityResidual
  rw [advectiveDerivative_transportVelocity, advectiveDerivative_transportVelocity]
  change deriv (fun s ↦ rescaledVorticity data fields x s) τ +
      (advectiveDerivative (fun y ↦ data.spatialRate τ • y)
          (fun y ↦ rescaledVorticity data fields y τ) x +
        advectiveDerivative
          (fun y ↦ vorticityStreamVelocity (dynamicallyRescaledFields data fields) y τ)
          (fun y ↦ data.vorticityScale τ *
            fields.vorticity (data.spatialScale τ • y) (data.physicalTime τ)) x +
        data.spatialScale τ / radius (data.spatialScale τ) x *
            rescaledStreamFunction data fields x τ *
          (∂[(0 : Fin 2)] (fun y ↦ rescaledVorticity data fields y τ)) x) -
      (data.vorticityRate τ * rescaledVorticity data fields x τ +
        (∂[(0 : Fin 2)] (fun y ↦ rescaledTemperature data fields y τ)) x /
          radius (data.spatialScale τ) x ^ 4) = _
  rw [deriv_rescaledVorticity data fields x τ hlaws hvorticity,
    dilationAdvection_rescaledVorticity data fields x τ hspatial,
    velocityAdvection_rescaled data fields fields.vorticity _ x τ hscale hstream hspatial,
    partialDeriv_rescaledVorticity data fields 0 x τ hspatial,
    partialDeriv_rescaledTemperature data fields 0 x τ htemperature]
  have hθ : data.temperatureScale τ = data.vorticityScale τ ^ 2 / data.spatialScale τ := by
    rw [← hsource]
    field_simp
  simp only [advectiveDerivative, zero_smul, map_zero, rescaledVorticity,
    dynamicPullback, rescaledStreamFunction, smul_eq_mul, partialDeriv, dynamicSimilarityPoint,
    radius, PiLp.smul_apply, one_mul]
  rw [hθ]
  field_simp
  ring

end

end Euler.BoundaryBlowup
