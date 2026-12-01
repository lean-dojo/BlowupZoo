/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.NearBounds

/-!
# The terms of the coupling comparison

## Motivation

Which terms make up the difference between the coupling terms of the Euler linearized operator
and those of the Boussinesq operator, when both act on the energy component `W₁`? This module
defines them (step 4 of the Euler outline, the comparison of Part I, Section 6.4.9; questions
`bb-steps` and `bb-euler`).

## The idea

The coupling difference `eulerCoupling - planarCoupling` of the inner comparisons (Part I,
Section 6.4.9 with Section 6.4.4) compares two sets of terms for the same state
`W₁ = (ω₁, η₁, ξ₁)`. The Euler terms use the 3D velocity of the rescaled stream `φ₁` of `ω₁`, the
truncated profile `Q = (ω̄₀, θ̄₀)` and the 3D velocity of the profile stream `Ψ̄`. The Boussinesq
terms use the planar velocity of a half-plane stream `ψ₁` of `ω₁`, the profile `(ω̄, θ̄)` and its
planar velocity. On the open quadrant, where the norms `Xᵢ` of the energy are taken, the
difference is

`𝓛_R(ω₁, η₁) - sourceAdvection Q ψ_D - couplingCross P c Ψ̄ W₁ + couplingTail P χ ν c φ₁ ψ₁`.

The first term is the lower order operator
`((r⁻⁴ - 1) η₁ - u_R·∇ω̄₀, -∂ₓ(u_R·∇θ̄₀), -∂ᵧ(u_R·∇θ̄₀))` of the velocity remainder `u_R`
(`lowerOperator`, the field `lower` of `InnerComparisons`). The three other terms are defined
here, one for each remaining change between the two sets of terms:

* the velocity of `ω₁`. `sourceAdvection Q ψ` is the transport of the truncated profile by the
  strain-free planar velocity `ũ(ψ)` of a stream `ψ`, `(ũ·∇ω̄₀, ∂ₓ(ũ·∇θ̄₀), ∂ᵧ(ũ·∇θ̄₀))`. With
  the half-plane stream `ψ_D` of the difference `D₁ = Ω(ω₁) - ω₁` of the main source and the
  vorticity of `W₁` (`couplingSource`) it is the part of `ũ^E(φ₁) - ũ(ψ₁)` beyond `u_R`, where
  `ũ^E(φ₁)` is the 3D velocity of `φ₁` without its strain part `c^E (x, -y)`;
* the velocity of the profile. `couplingCross P c Ψ W` holds the profile velocity differences in
  the couplings `η ↔ ξ`, `(0, ∂ₓδũ₁ ξ, ∂ᵧδũ₀ η)`, with `δũ = correctedVelocityDifference P c Ψ`;
* the truncation of the profile. `couplingTail P χ ν c φ ψ₁` holds the truncation tails
  `Δω = ω̄₀ - ω̄` and `Δθ = θ̄₀ - θ̄` (through `temperatureTail`, whose derivatives are those of
  `Δθ`), transported by the strain-free planar velocity `ũ(ψ₁)` of `ω₁` and multiplied by the 3D
  strain `c^E = u_x(φ)(0)`:
  `(-ũ·∇Δω + c^E L Δω, -∂ₓ(ũ·∇Δθ) + c^E L ∂ₓΔθ, -∂ᵧ(ũ·∇Δθ) + c^E L₃ ∂ᵧΔθ)`,
  `L = 1 - x ∂ₓ + y ∂ᵧ`, `L₃ = 3 - x ∂ₓ + y ∂ᵧ`.

## Main results

This module has definitions only.

* `couplingSource c ω φ`: the difference `D = Ω - ω` of the main source `Ω = mainSource c ω φ`
  of `ω` at the scale `c` with the rescaled stream `φ`, and `ω` (construction).
* `sourceAdvection Q ψ`: the state `(ũ·∇Q₁, ∂ₓ(ũ·∇Q₂), ∂ᵧ(ũ·∇Q₂))` for a pair `Q = (Q₁, Q₂)`
  and the strain-free velocity `ũ` of the stream `ψ` (construction).
* `couplingCross P c Ψ W`: the state `(0, ∂ₓδũ₁ ξ, ∂ᵧδũ₀ η)` for the components `η`, `ξ` of `W`
  and the stream `Ψ` at the scale `c` (construction).
* `couplingTail P χ ν c φ ψ₁`: the tails of the couplings for the truncation radius `ν`, the
  stream `ψ₁` and the strain of the stream `φ` at the scale `c` (construction).

## Relations

The compared objects `eulerCoupling`, `planarCoupling` and `lowerOperator` are definitions of
`InnerComparisons.lean`. The terms are built from the main source `mainSource`
(`Velocity/MainTerms.lean`), the strain-free velocity `strainFreeVelocity` and the transport
`transportTerm` (`BoussinesqBlowup/Boundary/Interfaces/Velocity.lean`), the velocity difference
`correctedVelocityDifference` (`NearBounds.lean`), the tails `vorticityTail` and `temperatureTail`
(`ResidualTailTerms.lean`) and the strain `rescaledStrain` (`Linearization.lean`).

Later modules use the definitions as follows. `CouplingIdentity.lean` proves the identity
(`couplingDifference_eqOn`, `exists_couplingDifference_eqOn`). `CouplingSource.lean` bounds
`couplingSource` in the norm `X₁` and `sourceAdvection` in the norms `Xᵢ`
(`exists_isSource_couplingSource`, `exists_isComponentBounded_sourceAdvection`).
`CouplingCross.lean` bounds `couplingCross` (`exists_isComponentBounded_couplingCross`) and
`CouplingTail.lean` bounds `couplingTail` (`exists_isComponentBounded_couplingTail`).
`CouplingEstimate.lean` adds these bounds to the bound of `𝓛_R` (`exists_lowerComparisons` of
`LowerComparison.lean`) and gets the field `coupling` of `InnerComparisons`
(`exists_couplingComparison`). `FiniteRankNonlocal.lean` and `FiniteRankEstimate.lean` use
`couplingTail` a second time, in the comparison on the finite-rank part `Ŵ₂`, with the stream of
a pure strain flow in place of `φ`.

## What stays open

Nothing in this module. It has no theorem: the identity between the terms and the bounds of the
terms are proved in the modules named under Relations.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Sections 6.4.4 and 6.4.9.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow

set_option linter.missingDocs true

/-- The difference `D = Ω - ω` of the main source of `ω` at the scale `c` with the rescaled stream
`φ` and `ω`. In the coupling comparison `ω = ω₁`. The planar velocity of the half-plane stream of
`D` is then the difference between the main part of the 3D velocity of `ω₁` and the planar
velocity of `ω₁`, and `sourceAdvection` is taken with this stream. -/
def couplingSource (c : ℝ) (ω φ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  mainSource c ω φ x - ω x

/-- **The transport of the truncated profile by a strain-free planar velocity**:
`(ũ·∇ω̄₀, ∂ₓ(ũ·∇θ̄₀), ∂ᵧ(ũ·∇θ̄₀))` with `ũ` the strain-free velocity of the stream `ψ`. The pair
`Q = (ω̄₀, θ̄₀)` is a parameter; the inner derivatives of `Q` are taken within the closed upper
half-plane (`transportTerm`), the outer ones are ordinary derivatives. With the stream of
`couplingSource` this is the second term of the coupling difference. -/
def sourceAdvection (Q : (ℝ^2 → ℝ) × (ℝ^2 → ℝ)) (ψ : ℝ^2 → ℝ) : PerturbationState where
  omega := transportTerm (strainFreeVelocity ψ .u) (strainFreeVelocity ψ .v) Q.1
  eta := ∂[(0 : Fin 2)] (transportTerm (strainFreeVelocity ψ .u) (strainFreeVelocity ψ .v) Q.2)
  xi := ∂[(1 : Fin 2)] (transportTerm (strainFreeVelocity ψ .u) (strainFreeVelocity ψ .v) Q.2)

/-- **The profile velocity differences in the couplings of `η` and `ξ`**:
`(0, ∂ₓδũ₁ ξ, ∂ᵧδũ₀ η)` with `δũ = correctedVelocityDifference P c Ψ`. The Euler operator has the
couplings `-v̄_x ξ` and `-ū_y η` with the 3D velocity of the profile stream `Ψ`, the Boussinesq
operator has them with the planar velocity of the profile. Where the velocities are
differentiable, the Euler couplings minus the Boussinesq couplings are minus this state: the
strain part of `δũ` is linear and has no off-diagonal derivative. -/
def couplingCross (P : FrozenProfile) (c : ℝ) (Ψ : ℝ^2 → ℝ) (W : PerturbationState) :
    PerturbationState where
  omega _ := 0
  eta x := (∂[(0 : Fin 2)] (correctedVelocityDifference P c Ψ 1)) x * W.xi x
  xi x := (∂[(1 : Fin 2)] (correctedVelocityDifference P c Ψ 0)) x * W.eta x

/-- **The truncation tails of the couplings**: with `Δω = ω̄₀ - ω̄` (`vorticityTail`), the
temperature tail `temperatureTail` (the derivatives of `θ̄₀ - θ̄`), the strain-free planar
velocity `ũ` of `ψ₁` and the 3D strain `c^E = u_x(φ)(0)`,
`(-ũ·∇Δω + c^E L Δω, -∂ₓ(ũ·∇Δθ) + c^E L ∂ₓΔθ, -∂ᵧ(ũ·∇Δθ) + c^E L₃ ∂ᵧΔθ)`,
`L = 1 - x ∂ₓ + y ∂ᵧ`, `L₃ = 3 - x ∂ₓ + y ∂ᵧ`. The stream `φ` and the scale `c` enter only
through the strain `c^E`. This state is what the truncation of the profile adds to the coupling
difference; for a truncation cutoff `χ` it vanishes at the points of the open upper half-plane
with `|x| < ν` (`couplingTail_component_eq_zero`). -/
def couplingTail (P : FrozenProfile) (χ : ℝ → ℝ) (ν c : ℝ) (φ ψ₁ : ℝ^2 → ℝ) :
    PerturbationState where
  omega x :=
    -transportTerm (strainFreeVelocity ψ₁ .u) (strainFreeVelocity ψ₁ .v) (vorticityTail P χ ν) x +
      rescaledStrain c φ * (vorticityTail P χ ν x -
        x 0 * (∂[(0 : Fin 2)] (vorticityTail P χ ν)) x +
        x 1 * (∂[(1 : Fin 2)] (vorticityTail P χ ν)) x)
  eta x :=
    -(∂[(0 : Fin 2)] (transportTerm (strainFreeVelocity ψ₁ .u) (strainFreeVelocity ψ₁ .v)
        (temperatureTail P χ ν))) x +
      rescaledStrain c φ * ((∂[(0 : Fin 2)] (temperatureTail P χ ν)) x -
        x 0 * (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] (temperatureTail P χ ν))) x +
        x 1 * (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] (temperatureTail P χ ν))) x)
  xi x :=
    -(∂[(1 : Fin 2)] (transportTerm (strainFreeVelocity ψ₁ .u) (strainFreeVelocity ψ₁ .v)
        (temperatureTail P χ ν))) x +
      rescaledStrain c φ * (3 * (∂[(1 : Fin 2)] (temperatureTail P χ ν)) x -
        x 0 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (temperatureTail P χ ν))) x +
        x 1 * (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] (temperatureTail P χ ν))) x)

end Euler.BoundaryBlowup
