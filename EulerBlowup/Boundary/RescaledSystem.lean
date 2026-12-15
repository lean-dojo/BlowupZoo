/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Interfaces.Statements
public import PDE.Fluid.Boussinesq.VorticityStream.Model
import PDE.FDeriv.Calculus

/-!
# The rescaled transport equations in wall coordinates

## Motivation

For the inviscid, unforced 3D axisymmetric Euler equations with swirl in a periodic cylinder
with a solid wall, which equations do the angular vorticity over `r` and the square of the
angular momentum solve in rescaled wall coordinates? How do they differ from the rescaled,
inviscid, unforced 2D Boussinesq equations in the upper half-plane? (the equations of the
Euler part, used in step 1 of the Euler outline; question `bb-euler`)

## The idea

Chen and Hou, Part I (6.13), write the axisymmetric Euler equations near the point `r = 1`,
`z = 0` of the wall in the coordinates `x = z / C_l`, `y = (1 - r) / C_l`, with
`θ = C_θ (r u^θ)²`, `ω = C_ω ω^θ / r` and `φ = C_ω C_l⁻² φ̃` (see `DynamicRescaling.lean`). With
`r = 1 - C_l y` the system is

```text
θ_t + (c_l x + u) · ∇θ = c_θ θ,
ω_t + (c_l x + u) · ∇ω = c_ω ω + θ_x / r⁴,
-Δφ + (C_l / r) φ_y + (C_l² / r²) φ = r ω,     φ(x, 0) = 0,
u = -φ_y + (C_l / r) φ,   v = φ_x,
```

on the strip `0 < y < 1 / C_l`, as the version of 9 December 2026 prints it, with the term
`c_ω ω` that the change of variables produces (`DynamicRescaling.lean`). The source
`θ_x / r⁴ = θ_x + ((1 - r⁴) / r⁴) θ_x` is the Boussinesq source plus a perturbation that is small
when `C_l y` is small. The velocity is the Boussinesq velocity `(-φ_y, φ_x)` plus the wall
correction `(C_l / r) φ` in the first component. These two terms and the lower-order terms of
the stream function equation are what the cylinder adds.

The scale `C_l` and the rates are functions of time. With `C_l = 1` and zero rates the system is
the physical system (6.7) written in the wall coordinates `(z, 1 - r)`. The fields are
`Boussinesq.VorticityStreamFields`: Part I treats the Euler system as a perturbation of the
Boussinesq system in the same variables. This module defines the velocity and the defects of the
two transport equations; the radius `r = 1 - C_l y` is `radius` of `Interfaces/Statements.lean`.

## Main results

All items but the last are definitions.

* `velocity`, `transportVelocity`: `(u, v) = (-φ_y + (C_l / r) φ, φ_x)` and `c_l x + (u, v)`;
  `velocity_apply_zero` and `velocity_apply_one` give the two components.
* `temperatureResidual`, `vorticityResidual`: the defects of the two transport equations, left
  side minus right side, the second with the term `c_ω ω` and the source `θ_x / r⁴`.
* `advectiveDerivative_transportVelocity`: the derivative along the transport velocity is the
  sum of the dilation term, the advection by the Boussinesq velocity and the wall correction
  `(C_l / r) φ ∂ₓ` (**all** fields, scales and functions; an algebraic identity).

## Relations

The module rests on the vorticity-stream model of the Boussinesq equations of PDEAtlas
(`Boussinesq.VorticityStreamFields`, `Boussinesq.vorticityStreamVelocity`).

`DynamicRescaling.lean` proves that the two residuals of the rescaled fields are multiples of
the physical residuals, and `Normalization/Rescaling.lean` uses the residuals for the normalized
rescaling of a solution near the wall. `rescaledVelocity_eq_velocity`
(`Normalization/Scaling.lean`) identifies `velocity` with `rescaledVelocity` of
`Interfaces/Statements.lean`. Both are written with `radius` of that module, which is used in
most modules of `Localized`, `Velocity`, `LocalTheory` and `Stability`, and in
`IntegratingFactor.lean` for the factor `r^{1/2}`.

## What stays open

The stream function equation and the boundary condition are not defined here: they are the
class `IsRescaledStream` of `Interfaces/Statements.lean`, and the system with the scale law, the
support control and the normalization is `IsRescaledSolutionOn` there.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.13) and (6.73).
-/

@[expose] public section

open PDE (laplacian advectiveDerivative partialDeriv)

namespace Euler.BoundaryBlowup

open EuclideanSpace
open Boussinesq IncompressibleFlow

set_option linter.missingDocs true

noncomputable section

/-- The rescaled velocity `(u, v) = (-φ_y + (C_l / r) φ, φ_x)`. -/
def velocity (fields : VorticityStreamFields) (Cl : ℝ) (x : ℝ^2) (t : ℝ) : ℝ^2 :=
  vorticityStreamVelocity fields x t +
    (Cl / radius Cl x * fields.streamFunction x t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- The first velocity component is `u = -φ_y + (C_l / r) φ`. -/
@[simp]
theorem velocity_apply_zero (fields : VorticityStreamFields) (Cl : ℝ) (x : ℝ^2) (t : ℝ) :
    velocity fields Cl x t 0 =
      -(∂[(1 : Fin 2)] (fun y ↦ fields.streamFunction y t)) x +
        Cl / radius Cl x * fields.streamFunction x t := by
  simp [velocity, vorticityStreamVelocity]

/-- The second velocity component is `v = φ_x`. -/
@[simp]
theorem velocity_apply_one (fields : VorticityStreamFields) (Cl : ℝ) (x : ℝ^2) (t : ℝ) :
    velocity fields Cl x t 1 = (∂[(0 : Fin 2)] (fun y ↦ fields.streamFunction y t)) x := by
  simp [velocity, vorticityStreamVelocity]

/-- The transport velocity `c_l x + (u, v)`. -/
def transportVelocity (fields : VorticityStreamFields) (Cl cl : ℝ) (x : ℝ^2) (t : ℝ) : ℝ^2 :=
  cl • x + velocity fields Cl x t

/-- Defect of the temperature equation `θ_t + (c_l x + u) · ∇θ = c_θ θ`. -/
def temperatureResidual (fields : VorticityStreamFields) (Cl cl cθ : ℝ → ℝ)
    (x : ℝ^2) (t : ℝ) : ℝ :=
  deriv (fun s ↦ fields.temperature x s) t +
      advectiveDerivative (fun y ↦ transportVelocity fields (Cl t) (cl t) y t)
        (fun y ↦ fields.temperature y t) x -
    cθ t * fields.temperature x t

/-- Defect of the vorticity equation `ω_t + (c_l x + u) · ∇ω = c_ω ω + θ_x / r⁴`. -/
def vorticityResidual (fields : VorticityStreamFields) (Cl cl cω : ℝ → ℝ)
    (x : ℝ^2) (t : ℝ) : ℝ :=
  deriv (fun s ↦ fields.vorticity x s) t +
      advectiveDerivative (fun y ↦ transportVelocity fields (Cl t) (cl t) y t)
        (fun y ↦ fields.vorticity y t) x -
    (cω t * fields.vorticity x t +
      (∂[(0 : Fin 2)] (fun y ↦ fields.temperature y t)) x / radius (Cl t) x ^ 4)

/-- The advective derivative along the transport velocity splits into dilation, Boussinesq
velocity and wall correction. -/
theorem advectiveDerivative_transportVelocity (fields : VorticityStreamFields) (Cl cl : ℝ)
    (f : ℝ^2 → ℝ) (x : ℝ^2) (t : ℝ) :
    advectiveDerivative (fun y ↦ transportVelocity fields Cl cl y t) f x =
      advectiveDerivative (fun y ↦ cl • y) f x +
        advectiveDerivative (fun y ↦ vorticityStreamVelocity fields y t) f x +
        Cl / radius Cl x * fields.streamFunction x t * (∂[(0 : Fin 2)] f) x := by
  simp only [advectiveDerivative, transportVelocity, velocity, map_add, map_smul, smul_eq_mul,
    partialDeriv]
  ring

end

end Euler.BoundaryBlowup
