/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.FiniteRank

/-!
# The local profile residual and the local residual operator

## Motivation

The profile is approximate, so it leaves a residual in the steady equations. Which part of this
residual, and of the residual of the finite-rank part, enters the energy estimate as a forcing?
(question `bb-assumed`: the bounds of these terms are hypotheses)

## The idea

Chen and Hou estimate the profile residual through its essentially local part `F̄_loc,i` of
Part I (5.101): the exact velocity `ū` is replaced by `ū - u_A(ε̄₁)`, where `u_A` is the remainder
of the finite-rank velocity approximation (Part I (4.56a)) and `ε̄₁` the part of the Poisson
error that vanishes to third order (Part I (C.10)-(C.12), Part II (C.19)). By the decomposition
`u(f) = u_A(f) + u_x(f)(0)(x, -y) + û(f)` of Part I, Section 5.8, and `ū = ū^N + u(ε̄₁) + u(ε̄₂)`,

`ū - u_A(ε̄₁) = ū^N + u(ε̄₂) + c_ω(ε̄₁)(x, -y) + û(ε̄₁)`,

which depends only on the numerical stream, the field `u(ε̄₂) = ε̄_xy(0) ∇^⊥(-(x y³/6) χ_ε̄)` in
closed form and the finite-rank approximation of `ε̄₁`. `localVelocity P A f` is this field for
each of the five velocity quantities (`v_y` is `-u_x`), and

* `II₁ = -(c̄_l x + ū_loc)·∇ω̄ + θ̄_x + c̄_ω ω̄`,
* `II₂ = -(c̄_l x + ū_loc)·∇θ̄_x + 2 c̄_ω θ̄_x - (ū_x)_loc θ̄_x - (v̄_x)_loc θ̄_y`,
* `II₃ = -(c̄_l x + ū_loc)·∇θ̄_y + 2 c̄_ω θ̄_y - (ū_y)_loc θ̄_x + (ū_x)_loc θ̄_y`,

and `F̄_loc,i = IIᵢ - D²ᵢ IIᵢ(0) f_{χ,i}` with `D² = (∂_xy, ∂_xy, ∂_xx)`: the quadratic jet at the
origin is removed, so that the residual vanishes to the order that the weights of the energy
need. The rate in `IIᵢ` is the exact `c̄_ω = c̄_ω^N + u_x(ε̄₁)(0)`. In the third component the
derivative is `∂_y`, as in Part II (C.23). The derivatives of the profile
fields are taken within the closed upper half-plane (see `Interfaces/Profile.lean`); the
corrector `(x y³/6) χ_ε̄` is smooth and keeps ordinary derivatives.

The Poisson error also acts on the perturbation: `poissonErrorTerm G = B_op(u(ε̄), G)` is the
nonlocal error `R_ε̄` of Part I (5.86), and `localResidualOperator R Ŵ₂ = R + R_ε̄(Ŵ₂) -
D²R_ε̄(Ŵ₂)(0) f_χ` is the local residual operator `R_loc` of (5.102) for a residual `R` of the
finite-rank part `Ŵ₂`. It is the formulation with the exact stream functions of the modes, so no
term of `ε̂` appears in it; the Poisson errors of the modes with their numerical streams enter
through `FrozenProfile.numericalResidual` (`Interfaces/LocalEvolution.lean`).

## Main results

* `FrozenProfile.localVelocity`, `FrozenProfile.localTransport`: the essentially local velocity
  and the transport term with it (definitions).
* `FrozenProfile.localResidualRaw`, `FrozenProfile.localResidual`: the residual `II` and the
  local residual `F̄_loc` of Part I (5.101) (definitions).
* `FrozenProfile.poissonErrorTerm`, `FrozenProfile.localResidualOperator`: the nonlocal error
  `R_ε̄` of (5.86) and the local residual operator `R_loc` of (5.102) (definitions).

## Relations

The profile, its numerical velocity, its Poisson error and the corrector are defined in
`Interfaces/Profile.lean`; the velocity approximation in `Interfaces/Velocity.lean`; the ranges
`nonlinearRange` of the nonlinear modes in `Interfaces/FiniteRank.lean`.

`Interfaces/Certificates.lean` states the weighted bounds of `F̄_loc` (`ResidualCertificates`),
and `Interfaces/LocalEvolution.lean` the bounds of the local residuals of the modes, which are
`localResidualOperator` applied to the residual of one mode. `Stability/ModifiedSystem.lean`
proves that `F̄_loc` and `R_loc` are the forcing terms of the modified system (5.104), and
`FiniteRank/LocalResidualOperator.lean` bounds `R_loc`. About thirty modules of `Stability/` and
of `EulerBlowup/Boundary/Stability/` use these definitions.

## What stays open

This module has definitions only. Part I identifies `D²ᵢ IIᵢ(0)` with `D²ᵢ F̄ᵢ(0)` because
`u_A(ε̄₁)` vanishes to third order; that identification depends on the approximation and is not
part of the definitions.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The essentially local velocity `ū - u_A(ε̄₁) = ū^N + u(ε̄₂) + c_ω(ε̄₁)(x, -y) + û(ε̄₁)` of
Part I (5.101), for each of the five velocity quantities, with the approximation `A`. -/
def localVelocity (A : VelocityApproximation) : VelocityComponent → ℝ^2 → ℝ
  | .u => fun x ↦ P.numericalVelocity x 0 +
      mixedDerivAtOrigin P.poissonError * (∂[(1 : Fin 2)] poissonCorrector) x +
      strainAtOrigin P.poissonErrorRemainder * x 0 + A.approx P.poissonErrorRemainder .u x
  | .v => fun x ↦ P.numericalVelocity x 1 -
      mixedDerivAtOrigin P.poissonError * (∂[(0 : Fin 2)] poissonCorrector) x -
      strainAtOrigin P.poissonErrorRemainder * x 1 + A.approx P.poissonErrorRemainder .v x
  | .ux => fun x ↦ P.numericalVelocityDeriv 0 0 x +
      mixedDerivAtOrigin P.poissonError *
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] poissonCorrector)) x +
      strainAtOrigin P.poissonErrorRemainder + A.approx P.poissonErrorRemainder .ux x
  | .uy => fun x ↦ P.numericalVelocityDeriv 1 0 x +
      mixedDerivAtOrigin P.poissonError *
        (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] poissonCorrector)) x +
      A.approx P.poissonErrorRemainder .uy x
  | .vx => fun x ↦ P.numericalVelocityDeriv 0 1 x -
      mixedDerivAtOrigin P.poissonError *
        (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] poissonCorrector)) x +
      A.approx P.poissonErrorRemainder .vx x

/-- The transport term `(c̄_l x + ū_loc)·∇f` with the essentially local velocity, with the
derivatives of `f` within the closed upper half-plane. -/
def localTransport (A : VelocityApproximation) (f : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  transportTerm (fun y ↦ P.spatialRate * y 0 + P.localVelocity A .u y)
    (fun y ↦ P.spatialRate * y 1 + P.localVelocity A .v y) f x

/-- The residual `II` of Part I (5.101) with the essentially local velocity. -/
def localResidualRaw (A : VelocityApproximation) : PerturbationState where
  omega x := -P.localTransport A P.vorticity x + P.state.eta x + P.vorticityRate * P.vorticity x
  eta x := -P.localTransport A P.state.eta x + 2 * P.vorticityRate * P.state.eta x -
    P.localVelocity A .ux x * P.state.eta x - P.localVelocity A .vx x * P.state.xi x
  xi x := -P.localTransport A P.state.xi x + 2 * P.vorticityRate * P.state.xi x -
    P.localVelocity A .uy x * P.state.eta x + P.localVelocity A .ux x * P.state.xi x

/-- The local residual `F̄_loc,i = IIᵢ - D²ᵢ IIᵢ(0) f_{χ,i}` of Part I (5.101), with
`D² = (∂_xy, ∂_xy, ∂_xx)`. Part I identifies `D²ᵢ IIᵢ(0)` with `D²ᵢ F̄ᵢ(0)` because `u_A(ε̄₁)`
vanishes to third order; that identification depends on the approximation and is not part of the
definition. -/
def localResidual (A : VelocityApproximation) : PerturbationState where
  omega x := (P.localResidualRaw A).omega x -
    mixedDerivAtOrigin (P.localResidualRaw A).omega * (nonlinearRange 0).omega x
  eta x := (P.localResidualRaw A).eta x -
    mixedDerivAtOrigin (P.localResidualRaw A).eta * (nonlinearRange 1).eta x
  xi x := (P.localResidualRaw A).xi x -
    xxDerivAtOrigin (P.localResidualRaw A).xi * (nonlinearRange 2).xi x

/-- The nonlocal error `R_ε̄ = B_op(u(ε̄), G)` of Part I (5.86). -/
def poissonErrorTerm (G : PerturbationState) : PerturbationState :=
  velocityTerm (streamVelocity P.poissonErrorStream) (streamStrain P.poissonErrorStream) G

/-- The local residual operator of Part I (5.102) with the exact streams of the modes, where no
term of `ε̂` appears: `R_loc = 𝓡 + R_ε̄ - D²R_ε̄(0) f_χ` with `R_ε̄ = B_op(u(ε̄), Ŵ₂)` (5.86),
(5.88). -/
def localResidualOperator (R W₂ : PerturbationState) : PerturbationState :=
  R + P.poissonErrorTerm W₂ - ∑ k, (P.poissonErrorTerm W₂).originJet k • nonlinearRange k

end FrozenProfile

end Boussinesq.BoundaryBlowup
