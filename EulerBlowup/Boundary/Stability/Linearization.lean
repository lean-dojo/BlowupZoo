/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.MainTerms
public import BoussinesqBlowup.Boundary.Interfaces.FiniteRank

/-!
# The linearization of the rescaled Euler system and the modified finite-rank decomposition

## Motivation

Which linear operator, which residual and which coefficients of the modes does the Euler
stability argument work with? They are those of the Boussinesq argument with the 3D velocity of
the cylinder and the truncated profile in the place of the planar ones. This module defines them
(steps 3 and 4 of the Euler outline, the linearized equations of Part I, Section 6.4.3;
questions `bb-steps` and `bb-euler`).

## The idea

Chen and Hou, Part I, Section 6.4.3, linearize the rescaled system (6.13) around the truncated
profile `(ω̄₀, θ̄₀)` of (6.64) with the normalization (6.69): with `ū` the rescaled velocity of
the profile stream `Ψ̄` at the scale `C_l`, `c̄_ω = c̄_l/2 + ū_x(0)` and, for the perturbation,
`c_ω = u_x(0)` of its own rescaled velocity, the perturbation `W = (ω, η, ξ)` solves (6.73):

```text
∂ₜω = -(c̄_l x + ū)·∇ω + r⁻⁴ η + c̄_ω ω - u·∇ω̄₀ + c_ω ω̄₀ + N₁ + F̄₁,
∂ₜη = -(c̄_l x + ū)·∇η + (2c̄_ω - ū_x) η - v̄_x ξ - ∂ₓ(u·∇θ̄₀) + 2 c_ω ∂ₓθ̄₀ + N₂ + F̄₂,
∂ₜξ = -(c̄_l x + ū)·∇ξ + (2c̄_ω - v̄_y) ξ - ū_y η - ∂ᵧ(u·∇θ̄₀) + 2 c_ω ∂ᵧθ̄₀ + N₃ + F̄₃,
```

with the residual `F̄₁ = -(c̄_l x + ū)·∇ω̄₀ + r⁻⁴ ∂ₓθ̄₀ + c̄_ω ω̄₀`,
`(F̄₂, F̄₃) = ∇(-(c̄_l x + ū)·∇θ̄₀ + (c̄_l + 2c̄_ω) θ̄₀)` and `r = 1 - C_l y`.

The decomposition `W = W₁ + Ŵ₂` of (6.89) uses the modes `F̂_m` of the Boussinesq finite-rank
data with modified coefficients: the strain mode carries `c_ω(ω₁) = u_x(ω₁)(0)` of the rescaled
velocity of `ω₁`, the linear modes of the velocity approximation carry `aᵢ(Ω(ω₁))` with the main
source `Ω(ω₁)` of (6.40) built from the rescaled stream `φ₁` of `ω₁` ((6.90) and footnote 97),
and the nonlinear modes carry

```text
a^E_nl,k = c_ω D²ₖW(0) + D²ₖ(F̄ + (𝓛 - 𝓛_2D)(W - W₁))(0),   D² = (∂_xy, ∂_xy, ∂_xx),
```

where `Ŵ₂ = W - W₁` makes the definition explicit (Part I, after (6.90)).

## Main results

This module has definitions only.

* `rescaledStrain c φ`: the strain `u_x(0)` of the rescaled velocity of `φ` at the scale `c`.
* `profileTransport`, `profileVorticityRate`: `c̄_l x + ū` and `c̄_ω` at the scale `c`.
* `rescaledLinearization`: the linear operator `𝓛` of (6.73).
* `profileTemperatureResidual`, `rescaledResidual`: the temperature residual and the residual
  `F̄` of (6.73).
* `nonlinearCoefficient`: the coefficients `a^E_nl,k` of the nonlinear modes, (6.89) and (6.91).
* `modifiedCoefficient`: the coefficients of all modes, (6.89)-(6.90).

## Relations

The rescaled velocity `rescaledVelocity` and the wall radius `radius` are in
`Interfaces/Statements.lean`, the main source `mainSource` in `Velocity/MainTerms.lean`, the
Boussinesq operator `FrozenProfile.linearizedOperator` and the modes in the Boussinesq library.
`SplitHistory.lean` builds the coefficients, the finite-rank part and the energy of a history
from these definitions. Nearly every module of this folder uses `rescaledStrain`; the operator
and the residual are compared with the Boussinesq ones in `OperatorDifference.lean`,
`OperatorJets.lean`, `ResidualComparison.lean` and `ForcingComparison.lean`.

## What stays open

Nothing in this module: it has no theorem.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.40), (6.69), (6.73),
  (6.89)-(6.91).
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup
open PDE (advectiveDerivative)

set_option linter.missingDocs true

/-- The strain `u_x(0)` of the rescaled velocity `(u, v) = (-φ_y + (C_l/r) φ, φ_x)` of the stream
`φ` at the scale `c`: the rate `c_ω` of the normalization (6.69). -/
def rescaledStrain (c : ℝ) (φ : ℝ^2 → ℝ) : ℝ :=
  (∂[(0 : Fin 2)] (fun x ↦ rescaledVelocity c φ x 0)) 0

/-- The transport field `c̄_l x + ū` of the profile with the stream `Ψ̄` at the scale `c`. -/
def profileTransport (P : FrozenProfile) (c : ℝ) (Ψ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ^2 :=
  P.spatialRate • x + rescaledVelocity c Ψ x

/-- The rate `c̄_ω = c̄_l/2 + ū_x(0)` of the profile with the stream `Ψ̄` at the scale `c`,
Part I (6.69). It depends on the scale. -/
def profileVorticityRate (P : FrozenProfile) (c : ℝ) (Ψ : ℝ^2 → ℝ) : ℝ :=
  P.spatialRate / 2 + rescaledStrain c Ψ

/-- The linear operator `𝓛` of Part I (6.73) at the scale `c`, around the profile
`Q = (ω̄₀, θ̄₀)` with the stream `Ψ̄`, applied to a state `W` whose vorticity has the rescaled
stream `φ`. Derivatives are ordinary partial derivatives; the operator is used on the open upper
half-plane. -/
def rescaledLinearization (P : FrozenProfile) (Q : (ℝ^2 → ℝ) × (ℝ^2 → ℝ)) (c : ℝ)
    (Ψ φ : ℝ^2 → ℝ) (W : PerturbationState) : PerturbationState where
  omega x :=
    -advectiveDerivative (profileTransport P c Ψ) W.omega x + W.eta x / radius c x ^ 4 +
        profileVorticityRate P c Ψ * W.omega x -
      advectiveDerivative (rescaledVelocity c φ) Q.1 x + rescaledStrain c φ * Q.1 x
  eta x :=
    -advectiveDerivative (profileTransport P c Ψ) W.eta x +
        (2 * profileVorticityRate P c Ψ - (∂[(0 : Fin 2)] (fun y ↦ rescaledVelocity c Ψ y 0)) x) *
          W.eta x -
        (∂[(0 : Fin 2)] (fun y ↦ rescaledVelocity c Ψ y 1)) x * W.xi x -
      (∂[(0 : Fin 2)] (advectiveDerivative (rescaledVelocity c φ) Q.2)) x +
      2 * rescaledStrain c φ * (∂[(0 : Fin 2)] Q.2) x
  xi x :=
    -advectiveDerivative (profileTransport P c Ψ) W.xi x +
        (2 * profileVorticityRate P c Ψ - (∂[(1 : Fin 2)] (fun y ↦ rescaledVelocity c Ψ y 1)) x) *
          W.xi x -
        (∂[(1 : Fin 2)] (fun y ↦ rescaledVelocity c Ψ y 0)) x * W.eta x -
      (∂[(1 : Fin 2)] (advectiveDerivative (rescaledVelocity c φ) Q.2)) x +
      2 * rescaledStrain c φ * (∂[(1 : Fin 2)] Q.2) x

/-- The temperature residual `-(c̄_l x + ū)·∇θ̄₀ + (c̄_l + 2c̄_ω) θ̄₀` of the profile. -/
def profileTemperatureResidual (P : FrozenProfile) (Q : (ℝ^2 → ℝ) × (ℝ^2 → ℝ)) (c : ℝ)
    (Ψ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  -advectiveDerivative (profileTransport P c Ψ) Q.2 x +
    (P.spatialRate + 2 * profileVorticityRate P c Ψ) * Q.2 x

/-- The residual `F̄` of Part I (6.73) of the profile `Q = (ω̄₀, θ̄₀)` with the stream `Ψ̄` at the
scale `c`: `F̄₁ = -(c̄_l x + ū)·∇ω̄₀ + r⁻⁴ ∂ₓθ̄₀ + c̄_ω ω̄₀` and `(F̄₂, F̄₃)` the gradient of the
temperature residual. -/
def rescaledResidual (P : FrozenProfile) (Q : (ℝ^2 → ℝ) × (ℝ^2 → ℝ)) (c : ℝ) (Ψ : ℝ^2 → ℝ) :
    PerturbationState where
  omega x :=
    -advectiveDerivative (profileTransport P c Ψ) Q.1 x +
        (∂[(0 : Fin 2)] Q.2) x / radius c x ^ 4 + profileVorticityRate P c Ψ * Q.1 x
  eta := ∂[(0 : Fin 2)] (profileTemperatureResidual P Q c Ψ)
  xi := ∂[(1 : Fin 2)] (profileTemperatureResidual P Q c Ψ)

/-- **The coefficients of the nonlinear modes**, Part I (6.89) and (6.91):
`a^E_nl,k = c_ω D²ₖW(0) + D²ₖ(F̄ + (𝓛 - 𝓛_2D) W₂)(0)` for the perturbation `W` with the rescaled
stream `φ` (so `c_ω = u_x(0)` of its rescaled velocity) and the finite-rank part `W₂ = W - W₁`
with the rescaled stream `φ₂` and the half-plane stream `ψ₂`. `𝓛_2D` is the linear operator of the
Boussinesq profile. -/
def nonlinearCoefficient (P : FrozenProfile) (Q : (ℝ^2 → ℝ) × (ℝ^2 → ℝ)) (c : ℝ)
    (Ψ φ : ℝ^2 → ℝ) (W W₂ : PerturbationState) (φ₂ ψ₂ : ℝ^2 → ℝ) (k : Fin 3) : ℝ :=
  rescaledStrain c φ * W.originJet k +
    (rescaledResidual P Q c Ψ +
      (rescaledLinearization P Q c Ψ φ₂ W₂ - P.linearizedOperator W₂ ψ₂)).originJet k

/-- **The coefficients of the modified finite-rank decomposition**, Part I (6.89)-(6.90), for
`ω₁` with the rescaled stream `φ₁` at the scale `c` and the coefficients `a` of the nonlinear
modes: `c_ω(ω₁) = u_x(ω₁)(0)` for the strain mode, `aᵢ(Ω(ω₁))` with the main source `Ω` of (6.40)
for the modes of the velocity approximation, and `aₖ` for the nonlinear modes. -/
def modifiedCoefficient (D : FiniteRankData) (c : ℝ) (ω₁ φ₁ : ℝ^2 → ℝ) (a : Fin 3 → ℝ) :
    D.Mode → ℝ
  | .inl none => rescaledStrain c φ₁
  | .inl (some i) => D.approx.functional i (mainSource c ω₁ φ₁)
  | .inr k => a k

end Euler.BoundaryBlowup
