/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.ProfileJets
public import BoussinesqBlowup.Boundary.Interfaces.Statements
public import PDE.Fluid.Boussinesq.VorticityStream.OriginJetEvolution
import PDE.FDeriv.Calculus
import PDE.FDeriv.SpaceTime
import PDE.FDeriv.PartialDeriv.OpenSet
import BoussinesqBlowup.Boundary.Stream.ProfileStream
import PDE.FDeriv.PartialDeriv.WithinVanishing
import PDE.Analysis.Calculus.HalfSpaceGluing
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets

/-!
# The linearized equations of the perturbation

## Motivation

Which equations does the perturbation `W = (ω - ω̄, θ_x - θ̄_x, θ_y - θ̄_y)` of a solution of the
rescaled equations from the profile solve? This module derives the perturbation system
`∂_t W = F̄ + 𝓛W + 𝓝(W)` from the rescaled equations and the normalization (step 3 of the
outline, the energy: the equations of the components of `E₄` start from this system; the
normalization identity is also used in step 5; question `bb-steps`).

## The idea

Chen and Hou write a solution of the dynamic rescaling equations (2.8) as the profile plus a
perturbation, `(ω_tot, θ_tot, c_ω,tot, c_l,tot) = (ω̄ + ω, θ̄ + θ, c̄_ω + c_ω, c̄_l + c_l)`, and
work with `W = (ω, η, ξ) = (ω, θ_x, θ_y)` (Part I (2.16)). The perturbed normalization (2.19) is
`c_l = 0`, `c_ω = u_x(0)` and `c_θ = 2 c_ω`; the perturbation then solves (2.17) and (2.21),

* `ω_t = -(c̄_l x + ū)·∇ω + θ_x + c̄_ω ω - u·∇ω̄ + c_ω ω̄ + F̄_ω + N(ω)`,
* `η_t = -(c̄_l x + ū)·∇η + (2 c̄_ω - ū_x) η - v̄_x ξ - u_x·∇θ̄ - u·∇θ̄_x + 2 c_ω θ̄_x`
  `+ 𝓝₂ + F̄₂`,
* `ξ_t = -(c̄_l x + ū)·∇ξ + (2 c̄_ω + ū_x) ξ - ū_y η - u_y·∇θ̄ - u·∇θ̄_y + 2 c_ω θ̄_y`
  `+ 𝓝₃ + F̄₃`,

with the nonlinear terms `𝓝` of (2.20). With the velocity `ũ = u - c_ω x`, `ṽ = v + c_ω y` of (4.8)
the terms `-u·∇ω̄ + c_ω ω̄` become `-ũ·∇ω̄ + c_ω f̄_{c_ω,1}` (4.9), and the right sides are
`𝓛W + 𝓝 + F̄` with the linearized operator of (4.10).

The terms that a velocity field `U` with strain `c` at the origin contributes to the equations of
`G = (ω, η, ξ)` are the bilinear operator `B_op(U, G)` of Part I (5.97)-(5.98)
(`velocityTerm`); `𝓝(W) = B_op(u, W)` (5.99) with `u = ∇^⊥ψ`.

The derivation has three parts. All derivatives in the definitions are taken within the closed
upper half-plane; at a point of the open upper half-plane they are ordinary derivatives, and the
identities are proved there.

1. Algebra. For fields `(ω, θ, ψ)` and the strain `c = u_x(0)` of the velocity of `ψ - ψ̄`, the
   right sides of the rescaled equations of `ω`, `θ_x` and `θ_y` with the rates `c̄_l`,
   `c̄_ω + c` and `c̄_θ + 2c` are the components of `F̄ + 𝓛W + 𝓝(W)`: the terms without the
   perturbation make the residual `F̄` of the profile, the linear terms make `𝓛W`, the quadratic
   terms make `𝓝(W)`.
2. The normalization. A solution with the normalization (2.9) and `c_l(t) = c̄_l` has the rates
   `c_ω(t) = c̄_ω + c` and `c_θ(t) = c̄_θ + 2c`, because `c_ω(t) - c̄_ω = u_x(t, 0) - ū_x(0)`.
3. The time derivative. For `ω` it is the vorticity equation. For `η` and `ξ` it is the gradient
   of the temperature equation, so `∂_t` and `∂ₖ` must commute on `θ`. The general statement
   takes the time derivative of `∇θ` at the point as a hypothesis; joint `C²` regularity of the
   temperature at the point gives it.

The vanishing (2.22) of `W` at the origin is Taylor's formula on the closed upper half-plane:
each component is `C²` up to the boundary, and its value and its first derivatives vanish at the
origin by the symmetry and because the traces `ω_x(0)`, `θ_xx(0)` are those of the profile.

The coefficients of `η` and `ξ` in (2.21) are `2 c̄_ω - ū_x` and `2 c̄_ω + ū_x`, and the algebra
of this module confirms them. Part I, Section 2.6.1 prints `ū_x(0) ≈ -2.5`, `c̄_ω ≈ -1`,
`(2 c̄_ω - ū_x) η ≈ 0.5 η` and `(2 c̄_ω + ū_x) ξ ≈ -5.5 ξ`. With the printed values of `c̄_ω` and
`ū_x(0)` the second coefficient is `2 · (-1) - 2.5` at the origin, not `-5.5`: the number `5.5`
is the rounded value of `c̄_l - ū_x(0)`, the rate of the vertical transport, which the paper
prints as `c̄_l y + v̄ ≈ 5.54 y` near the origin. The signs of the two printed coefficients, which
are what the paper uses, agree with the printed values of `c̄_ω` and `ū_x(0)`.

## Main results

* `nonlinearTerm W ψ`: the nonlinear terms `𝓝(W) = B_op(u, W)` of (2.20) and (5.99) for
  `u = ∇^⊥ψ` (construction).
* `FrozenProfile.localOperator W`: the local part of (2.17), (2.21):
  `(-b·∇ω + c̄_ω ω + η, -b·∇η + (2 c̄_ω - ū_x) η - v̄_x ξ, -b·∇ξ + (2 c̄_ω + ū_x) ξ - ū_y η)` with
  `b = c̄_l x + ū` (construction).
* `perturbationStream P sol t`: the stream function `ψ - ψ̄` of the perturbation (construction).
* `velocityTerm_state_eq`: (4.9) for the three components (all profiles, stream functions and
  points).
* `FrozenProfile.linearizedOperator_eq_add`: `𝓛W = localOperator W + B_op(u, W̄)`, the passage
  from (2.17), (2.21) to (4.10) (all profiles, states and stream functions).
* `FrozenProfile.Spec.residual_add_linearizedOperator_add_nonlinearTerm_omega`,
  `FrozenProfile.Spec.residual_add_linearizedOperator_add_nonlinearTerm_eta` and
  `FrozenProfile.Spec.residual_add_linearizedOperator_add_nonlinearTerm_xi`: the algebra of the
  linearization: the right sides of the rescaled equations for the total fields are
  `F̄ + 𝓛W + 𝓝(W)` (all profiles with `P.Spec`, all fields with `ω ∈ C¹` and `θ, ψ ∈ C²` on the
  open upper half-plane, all its points).
* `FrozenProfile.Spec.vorticityRate_eq_add_streamStrain`: the perturbed normalization (2.19)
  (all profiles with `P.Spec`, all fields with the normalization (2.9) at one time,
  `c_l(t) = c̄_l` and a `C²` stream function).
* `FrozenProfile.Spec.hasDerivAt_perturbation_of_hasDerivAt_partialDeriv`: **the perturbation
  system** (2.17)-(2.21) in the form (4.10), `∂_t W = F̄ + 𝓛W + 𝓝(W)` at a point of the open
  upper half-plane, from the time derivatives of the temperature gradient (all profiles with
  `P.Spec`, all fields that solve the rescaled vorticity equation at the time with the rates
  (2.19)).
* `vanishesToOrder_two_of_partialDerivWithin`: a function `C²` on the closed upper half-plane
  whose value and first derivatives vanish at the origin is `O(|x|²)` there (all such functions).
* `FrozenProfile.Spec.vanishesToOrder_perturbation`: (2.22), `W = O(|x|²)` at the origin (all
  profiles with `P.Spec`, all symmetric fields with a vorticity `C²` and a temperature `C³` up to
  the boundary and with the traces `ω_x(0)`, `θ_xx(0)` of the profile).

## Relations

The velocity quantities `streamVelocity ψ` of `∇^⊥ψ`, the quantities `strainFreeVelocity ψ` of
(4.8) and the bilinear operator `velocityTerm U c G` (`B_op(U, G)` of (5.97) with `M = ∇U`,
`v_y = -u_x` and `M₁₁(0) = c`) are definitions of `Interfaces/Velocity.lean`. The operator
`FrozenProfile.linearizedOperator` and the range `FrozenProfile.strainRange` are defined in
`Interfaces/FiniteRank.lean`, the residual `FrozenProfile.residual` and the rates in
`Interfaces/Profile.lean`, the perturbation `perturbation P sol t` and the class
`IsNormalizedRescaledSolutionOn` in `Interfaces/Statements.lean`. The proofs use the residual and
the traces of the profile on the open upper half-plane (`FrozenProfile.Spec.eqOn_residual_eta`,
`FrozenProfile.Spec.tendsto_strain` and their companions in `FiniteRank/ProfileJets.lean`), the
right sides `Boussinesq.rescaledVorticityTendency`, `Boussinesq.rescaledEtaTendency` and
`Boussinesq.rescaledXiTendency` of the rescaled equations of PDEAtlas, and the lemmas
`PDE.hasDerivAt_partialDeriv_timeSlice_of_contDiffAt_two` (the time derivative of a spatial
derivative) and `PDE.isBigO_sq_of_contDiffOn` (Taylor's formula on a convex set) of PDEAtlas.

Later modules use the results as follows. `Stability/StateEvolution.lean` proves the hypothesis
on the temperature gradient along an admissible history and obtains
`IsAdmissibleHistory.hasDerivAt_perturbation` from the general form.
`Stability/ModifiedSystem.lean` turns the equation of the energy component `W₁` of the split
`W = W₁ + Ŵ₂` into the modified system of the energy estimates: it starts from
`FrozenProfile.localOperator`, `FrozenProfile.linearizedOperator_eq_add` and
`velocityTerm_state_eq`.
`FiniteRank/LocalResidualOperator.lean` uses `FrozenProfile.linearizedOperator_eq_add` for the
operator with the numerical velocity. `Stability/StrainRegularity.lean` uses the algebra of the
`ω` and `η` components to bound the forcing of the strain equations
(`SplitHistory.IsSplit.exists_strainForcing_le`). `IsAdmissibleHistory.staysNearProfile` in
`Stability/FiniteRankStability.lean` uses
`FrozenProfile.Spec.vorticityRate_eq_add_streamStrain` for the closeness of `c_ω(t)` to `c̄_ω`.
`WellPosedness/PerturbationVanishing.lean` applies
`FrozenProfile.Spec.vanishesToOrder_perturbation` to solutions that keep the traces of their
data. `Stability/NonlinearJets.lean` and `Stability/NonlinearVanishing.lean` use
`vanishesToOrder_two_of_partialDerivWithin`. The identities `strainFreeVelocity_u_eq` to
`strainFreeVelocity_vx_eq` and `streamVelocity_eqOn` are used in `Stability/CombinedVelocity.lean`,
`Stability/NonlinearTables.lean`, `Stability/JetDefect.lean` and
`Stability/FiniteRankStability.lean`, and for 3D Euler in
`EulerBlowup/Boundary/Stability/OperatorDifference.lean`,
`EulerBlowup/Boundary/Stability/PlanarJets.lean` and
`EulerBlowup/Boundary/Stability/FiniteRankVelocityComparison.lean`. For 3D Euler `nonlinearTerm`
is used in `EulerBlowup/Boundary/Stability/ForcingComparison.lean` and
`EulerBlowup/Boundary/Stability/StrainForcingIdentity.lean`. No other module uses
`FrozenProfile.Spec.residual_add_linearizedOperator_add_nonlinearTerm_xi`.

## What stays open

The properties `P.Spec` of the profile (`FrozenProfile.Spec`) are a hypothesis. The system is
proved at the points of the open upper half-plane, not on the boundary. In the general form the
time derivative of the gradient of the temperature is a hypothesis;
`Stability/StateEvolution.lean` proves it along an admissible history. In (2.22) the agreement of
the traces `ω_x(0)`, `θ_xx(0)` with those of the profile is a hypothesis. The values of the
coefficients `2 c̄_ω ∓ ū_x` for a profile are not computed here.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (2.16)-(2.22), (4.8)-(4.10),
  (5.97)-(5.99).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set Filter IncompressibleFlow PDE PDE.Common
open PDE (advectiveDerivative advectiveDerivativeWithin partialDerivWithin)
open Boussinesq (rescaledVorticityTendency rescaledTemperatureTendency rescaledEtaTendency
  rescaledXiTendency)
open scoped Topology

set_option linter.missingDocs true

/-! ### The nonlinear terms -/

/-- The nonlinear terms `𝓝(W) = B_op(u, W)` of Part I (2.20) and (5.99), for a state `W` whose
vorticity component has the stream function `ψ`: `𝓝₁ = -u·∇ω + u_x(0) ω`,
`𝓝₂ = -u·∇η - u_x η - v_x ξ + 2 u_x(0) η` and `𝓝₃ = -u·∇ξ - u_y η - v_y ξ + 2 u_x(0) ξ`. -/
def nonlinearTerm (W : PerturbationState) (ψ : ℝ^2 → ℝ) : PerturbationState :=
  velocityTerm (streamVelocity ψ) (streamStrain ψ) W

section VelocityIdentities

variable (ψ : ℝ^2 → ℝ) (x : ℝ^2)

/-- The strain-free `ũ` is the velocity `u` of the stream function minus `u_x(0) x₁`. True by
definition. -/
theorem strainFreeVelocity_u_eq : strainFreeVelocity ψ .u x =
    streamVelocity ψ .u x - streamStrain ψ * x 0 := rfl

/-- The strain-free `ṽ` is the velocity `v` of the stream function plus `u_x(0) x₂`. True by
definition. -/
theorem strainFreeVelocity_v_eq : strainFreeVelocity ψ .v x =
    streamVelocity ψ .v x + streamStrain ψ * x 1 := rfl

/-- The strain-free `ũ_x` is `u_x` of the stream function minus the strain `u_x(0)`, which is
`streamStrain ψ`. True by definition. -/
theorem strainFreeVelocity_ux_eq : strainFreeVelocity ψ .ux x =
    streamVelocity ψ .ux x - streamStrain ψ := rfl

/-- Removing the linear part does not change `u_y`. True by definition. -/
theorem strainFreeVelocity_uy_eq : strainFreeVelocity ψ .uy x = streamVelocity ψ .uy x := rfl

/-- Removing the linear part does not change `v_x`. True by definition. -/
theorem strainFreeVelocity_vx_eq : strainFreeVelocity ψ .vx x = streamVelocity ψ .vx x := rfl

variable {x}

/-- On the open upper half-plane `streamVelocity` is given by ordinary derivatives. -/
theorem streamVelocity_eqOn (hx : x ∈ upperHalfPlane) :
    streamVelocity ψ .u x = -(∂[(1 : Fin 2)] ψ) x ∧ streamVelocity ψ .v x = (∂[(0 : Fin 2)] ψ) x ∧
      streamVelocity ψ .ux x = -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ)) x ∧
      streamVelocity ψ .uy x = -(∂[(1 : Fin 2)] (∂[(1 : Fin 2)] ψ)) x ∧
      streamVelocity ψ .vx x = (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] ψ)) x := by
  have hs := Boussinesq.upperHalfPlane_subset_closed
  have h1 := eqOn_partialDerivWithin (f := ψ) isOpen_upperHalfPlane hs
  have h2 := eqOn_partialDerivWithin_partialDerivWithin (f := ψ) isOpen_upperHalfPlane hs
  exact ⟨by simp only [streamVelocity, h1 1 hx], by simp only [streamVelocity, h1 0 hx],
    by simp only [streamVelocity, h2 1 0 hx], by simp only [streamVelocity, h2 1 1 hx],
    by simp only [streamVelocity, h2 0 0 hx]⟩

end VelocityIdentities

/-- **Part I (4.9)**: with `u = ũ + c_ω (x, -y)`, the terms of the profile in `B_op(u, W̄)` are the
terms of `ũ` and `c_ω f̄_{c_ω}`: `-u·∇ω̄ + c_ω ω̄ = -ũ·∇ω̄ + c_ω f̄_{c_ω,1}`,
`-u·∇θ̄_x - u_x·∇θ̄ + 2 c_ω θ̄_x = -ũ·∇θ̄_x - ũ_x·∇θ̄ + c_ω f̄_{c_ω,2}` and
`-u·∇θ̄_y - u_y·∇θ̄ + 2 c_ω θ̄_y = -ũ·∇θ̄_y - ũ_y·∇θ̄ + c_ω f̄_{c_ω,3}`, at every point. It
separates the strain mode `c_ω f̄_{c_ω}` from the action of the strain-free velocity on the
profile, which is the form (4.10) of the linearized operator. Proof: both sides are polynomials
in the velocity quantities, the strain, the coordinates and the derivatives of the profile at the
point, and they agree as polynomials. -/
theorem velocityTerm_state_eq (P : FrozenProfile) (ψ : ℝ^2 → ℝ) (x : ℝ^2) :
    (velocityTerm (streamVelocity ψ) (streamStrain ψ) P.state).omega x =
        -transportTerm (strainFreeVelocity ψ .u) (strainFreeVelocity ψ .v) P.vorticity x +
          streamStrain ψ * P.strainRange.omega x ∧
      (velocityTerm (streamVelocity ψ) (streamStrain ψ) P.state).eta x =
        -(strainFreeVelocity ψ .ux x * P.state.eta x +
            strainFreeVelocity ψ .vx x * P.state.xi x) -
          transportTerm (strainFreeVelocity ψ .u) (strainFreeVelocity ψ .v) P.state.eta x +
          streamStrain ψ * P.strainRange.eta x ∧
      (velocityTerm (streamVelocity ψ) (streamStrain ψ) P.state).xi x =
        -(strainFreeVelocity ψ .uy x * P.state.eta x -
            strainFreeVelocity ψ .ux x * P.state.xi x) -
          transportTerm (strainFreeVelocity ψ .u) (strainFreeVelocity ψ .v) P.state.xi x +
          streamStrain ψ * P.strainRange.xi x := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [velocityTerm, transportTerm, FrozenProfile.strainRange, FrozenProfile.state,
      PerturbationState.ofScalars, strainFreeVelocity_u_eq,
      strainFreeVelocity_v_eq, strainFreeVelocity_ux_eq, strainFreeVelocity_uy_eq,
      strainFreeVelocity_vx_eq]
    ring

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The local part of the linearized equations (2.17), (2.21) with transport `b = c̄_l x + ū`:
`-b·∇ω + c̄_ω ω + η`, `-b·∇η + (2 c̄_ω - ū_x) η - v̄_x ξ` and `-b·∇ξ + (2 c̄_ω + ū_x) ξ - ū_y η`,
with the derivatives of the state within the closed upper half-plane. -/
def localOperator (W : PerturbationState) : PerturbationState where
  omega x := -advectiveDerivativeWithin P.transport W.omega {y | 0 ≤ y 1} x +
    P.vorticityRate * W.omega x + W.eta x
  eta x := -advectiveDerivativeWithin P.transport W.eta {y | 0 ≤ y 1} x +
    (2 * P.vorticityRate - P.velocityDeriv 0 0 x) * W.eta x - P.velocityDeriv 0 1 x * W.xi x
  xi x := -advectiveDerivativeWithin P.transport W.xi {y | 0 ≤ y 1} x +
    (2 * P.vorticityRate + P.velocityDeriv 0 0 x) * W.xi x - P.velocityDeriv 1 0 x * W.eta x

/-- **From (2.17), (2.21) to (4.10)**: the linearized operator is the local part plus the terms
`B_op(u, W̄)` of the velocity `u = ∇^⊥ψ` of the perturbation acting on the profile, at every
point. The first part is local in `W`; the second is the nonlocal part, to which the finite-rank
approximation of the velocity is applied (`FrozenProfile.linearizedOperator_sub_eq`). Proof:
(4.9) in each component (`velocityTerm_state_eq`). -/
theorem linearizedOperator_eq_add (W : PerturbationState) (ψ : ℝ^2 → ℝ) :
    P.linearizedOperator W ψ =
      P.localOperator W + velocityTerm (streamVelocity ψ) (streamStrain ψ) P.state := by
  have h := fun x ↦ velocityTerm_state_eq P ψ x
  ext x
  · simp only [PerturbationState.add_omega, Pi.add_apply, (h x).1]
    simp only [linearizedOperator, localOperator]
    ring
  · simp only [PerturbationState.add_eta, Pi.add_apply, (h x).2.1]
    simp only [linearizedOperator, localOperator]
    ring
  · simp only [PerturbationState.add_xi, Pi.add_apply, (h x).2.2]
    simp only [linearizedOperator, localOperator]
    ring

end FrozenProfile

/-- The stream function `ψ - ψ̄` of the perturbation of a solution from the profile. -/
def perturbationStream (P : FrozenProfile) (sol : VorticityStreamFields) (t : ℝ) : ℝ^2 → ℝ :=
  fun y ↦ sol.streamFunction y t - P.streamFunction y

namespace FrozenProfile.Spec

variable {P : FrozenProfile} (hP : P.Spec)
include hP

/-! ### The algebra of the linearization -/

section Algebra

variable {ω θ ψ : ℝ^2 → ℝ} (hω : ContDiffOn ℝ 1 ω upperHalfPlane)
  (hθ : ContDiffOn ℝ 2 θ upperHalfPlane) (hψ : ContDiffOn ℝ 2 ψ upperHalfPlane)
  {x : ℝ^2} (hx : x ∈ upperHalfPlane)
include hω hθ hψ hx

/-- **The linearization, vorticity component**: for total fields `(ω, θ, ψ)` with
`W = (ω - ω̄, θ_x - θ̄_x, θ_y - θ̄_y)`, `ψ' = ψ - ψ̄` and `c = u_x(0) = streamStrain ψ'`, the right
side `c_ω ω + θ_x - (c̄_l x + ∇^⊥ψ)·∇ω` of the rescaled vorticity equation with the perturbed
rates `c_l = c̄_l`, `c_ω = c̄_ω + c` (2.19) is `F̄₁ + 𝓛₁W + 𝓝₁(W)` on the open upper half-plane.
With the vorticity equation of a solution this is the first component of the perturbation system.
Proof: at a point of the open upper half-plane all the operators are ordinary derivatives, and
the derivatives of `ω - ω̄`, `θ - θ̄` and `ψ - ψ̄` are differences of derivatives; the two sides
then agree as polynomials in these values. -/
theorem residual_add_linearizedOperator_add_nonlinearTerm_omega :
    (P.residual + P.linearizedOperator (PerturbationState.ofScalars
        (fun y ↦ ω y - P.vorticity y) (fun y ↦ θ y - P.temperature y))
        (fun y ↦ ψ y - P.streamFunction y) +
      nonlinearTerm (PerturbationState.ofScalars (fun y ↦ ω y - P.vorticity y)
        (fun y ↦ θ y - P.temperature y)) (fun y ↦ ψ y - P.streamFunction y)).omega x =
      rescaledVorticityTendency P.spatialRate
        (P.vorticityRate + streamStrain (fun y ↦ ψ y - P.streamFunction y)) ω
        (∂[(0 : Fin 2)] θ) ψ x := by
  set c := streamStrain (fun y ↦ ψ y - P.streamFunction y)
  have hn := isOpen_upperHalfPlane.mem_nhds hx
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  have dω := (hω.contDiffAt hn).differentiableAt one_ne_zero
  have dθ := (hθ.contDiffAt hn).differentiableAt (by norm_num)
  have dψ := (hψ.contDiffAt hn).differentiableAt (by norm_num)
  have dω' := (hP.vorticity_regular.contDiffOn.contDiffAt hH).differentiableAt (by norm_num)
  have dθ' := (hP.temperature_regular.contDiffOn.contDiffAt hH).differentiableAt (by norm_num)
  have dψ' := (hP.streamFunction_regular.contDiffAt hH).differentiableAt (by norm_num)
  obtain ⟨su, sv, -, -, -⟩ := streamVelocity_eqOn (fun y ↦ ψ y - P.streamFunction y) hx
  simp only [PerturbationState.add_omega, Pi.add_apply]
  rw [show P.residual.omega x = P.vorticityResidual x from rfl, P.vorticityResidual_eqOn hx,
    (P.linearizedOperator_eqOn _ _).1 hx]
  simp only [nonlinearTerm, velocityTerm, transportTerm_eqOn _ _ _ hx, su, sv,
    strainFreeVelocity_u_eq, strainFreeVelocity_v_eq, (P.strainRange_eqOn).1 hx,
    advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two, P.transport_eqOn hx,
    rescaledVorticityTendency, PerturbationState.ofScalars_eta_eqOn _ _ hx]
  simp only [PerturbationState.ofScalars, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    planarStreamVelocity_apply_zero, planarStreamVelocity_apply_one,
    partialDeriv_sub dω dω', partialDeriv_sub dθ dθ', partialDeriv_sub dψ dψ']
  ring

omit hω in
/-- **The linearization, `η` component**: with the perturbed rate `c_θ = c̄_θ + 2c` (2.19), the
right side of the equation of `θ_x` for the total fields is `F̄₂ + 𝓛₂W + 𝓝₂(W)` on the open upper
half-plane: the coefficient `2 c̄_ω - ū_x` of (2.21). That right side is the `x` derivative of the
right side of the temperature equation, so this is the second component of the perturbation
system. Proof: as for the vorticity, with `F̄₂ = ∂ₓF̄_θ` written as the same right side for the
profile (`FrozenProfile.Spec.eqOn_residual_eta`). -/
theorem residual_add_linearizedOperator_add_nonlinearTerm_eta :
    (P.residual + P.linearizedOperator (PerturbationState.ofScalars
        (fun y ↦ ω y - P.vorticity y) (fun y ↦ θ y - P.temperature y))
        (fun y ↦ ψ y - P.streamFunction y) +
      nonlinearTerm (PerturbationState.ofScalars (fun y ↦ ω y - P.vorticity y)
        (fun y ↦ θ y - P.temperature y)) (fun y ↦ ψ y - P.streamFunction y)).eta x =
      rescaledEtaTendency P.spatialRate
        (P.temperatureRate + 2 * streamStrain (fun y ↦ ψ y - P.streamFunction y))
        (∂[(0 : Fin 2)] θ) (∂[(1 : Fin 2)] θ) ψ x := by
  set c := streamStrain (fun y ↦ ψ y - P.streamFunction y)
  have hU := isOpen_upperHalfPlane
  have hn := hU.mem_nhds hx
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  have hs := Boussinesq.upperHalfPlane_subset_closed
  have cθ' : ContDiffOn ℝ 2 P.temperature upperHalfPlane :=
    (hP.temperature_regular.contDiffOn.mono hs).of_le (by norm_num)
  have cψ' : ContDiffOn ℝ 2 P.streamFunction upperHalfPlane :=
    (hP.streamFunction_regular.mono hs).of_le (by norm_num)
  have dθ := (hθ.contDiffAt hn).differentiableAt (by norm_num)
  have dψ := (hψ.contDiffAt hn).differentiableAt (by norm_num)
  have dθ' := (cθ'.contDiffAt hn).differentiableAt (by norm_num)
  have dψ' := (cψ'.contDiffAt hn).differentiableAt (by norm_num)
  have hηW : EqOn (PerturbationState.ofScalars (fun y ↦ ω y - P.vorticity y)
      (fun y ↦ θ y - P.temperature y)).eta
      (∂[(0 : Fin 2)] (fun y ↦ θ y - P.temperature y)) upperHalfPlane :=
    PerturbationState.ofScalars_eta_eqOn _ _
  have hd2 := eqOn_partialDeriv_partialDeriv_sub hU hθ cθ'
  have hdψ2 := eqOn_partialDeriv_partialDeriv_sub hU hψ cψ'
  obtain ⟨su, sv, sux, -, svx⟩ := streamVelocity_eqOn (fun y ↦ ψ y - P.streamFunction y) hx
  have h01 : P.velocityDeriv 0 1 x = (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] P.streamFunction)) x := by
    rw [P.velocityDeriv_eqOn 0 1 hx]
    simp only [planarStreamVelocity_apply_one]
  simp only [PerturbationState.add_eta, Pi.add_apply]
  rw [hP.eqOn_residual_eta hx, (P.linearizedOperator_eqOn _ _).2.1 hx]
  beta_reduce
  rw [FrozenProfile.Spec.velocityDeriv_zero_zero hx, h01]
  simp only [nonlinearTerm, velocityTerm, transportTerm_eqOn _ _ _ hx, su, sv, sux, svx,
    strainFreeVelocity_u_eq, strainFreeVelocity_v_eq, strainFreeVelocity_ux_eq,
    strainFreeVelocity_vx_eq, (P.strainRange_eqOn).2.1 hx,
    advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two, P.transport_eqOn hx,
    Boussinesq.rescaledEtaTendency_eq, hηW hx, eqOn_partialDeriv hU hηW 0 hx,
    eqOn_partialDeriv hU hηW 1 hx, PerturbationState.ofScalars_xi_eqOn _ _ hx,
    hd2 0 0 hx, hd2 1 0 hx, hdψ2 0 1 hx, hdψ2 0 0 hx]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarStreamVelocity_apply_zero,
    planarStreamVelocity_apply_one, partialDeriv_sub dθ dθ', partialDeriv_sub dψ dψ',
    FrozenProfile.temperatureRate]
  ring

omit hω in
/-- **The linearization, `ξ` component**: the right side of the equation of `θ_y` for the total
fields is `F̄₃ + 𝓛₃W + 𝓝₃(W)` on the open upper half-plane: the coefficient `2 c̄_ω + ū_x` of
(2.21). This is the third component of the perturbation system. Proof: as for `η`, with
`F̄₃ = ∂ᵧF̄_θ` (`FrozenProfile.Spec.eqOn_residual_xi`) and the symmetry of the second derivatives
of `ψ` and `ψ̄`. -/
theorem residual_add_linearizedOperator_add_nonlinearTerm_xi :
    (P.residual + P.linearizedOperator (PerturbationState.ofScalars
        (fun y ↦ ω y - P.vorticity y) (fun y ↦ θ y - P.temperature y))
        (fun y ↦ ψ y - P.streamFunction y) +
      nonlinearTerm (PerturbationState.ofScalars (fun y ↦ ω y - P.vorticity y)
        (fun y ↦ θ y - P.temperature y)) (fun y ↦ ψ y - P.streamFunction y)).xi x =
      rescaledXiTendency P.spatialRate
        (P.temperatureRate + 2 * streamStrain (fun y ↦ ψ y - P.streamFunction y))
        (∂[(0 : Fin 2)] θ) (∂[(1 : Fin 2)] θ) ψ x := by
  set c := streamStrain (fun y ↦ ψ y - P.streamFunction y)
  have hU := isOpen_upperHalfPlane
  have hn := hU.mem_nhds hx
  have hs := Boussinesq.upperHalfPlane_subset_closed
  have cθ' : ContDiffOn ℝ 2 P.temperature upperHalfPlane :=
    (hP.temperature_regular.contDiffOn.mono hs).of_le (by norm_num)
  have cψ' : ContDiffOn ℝ 2 P.streamFunction upperHalfPlane :=
    (hP.streamFunction_regular.mono hs).of_le (by norm_num)
  have dθ := (hθ.contDiffAt hn).differentiableAt (by norm_num)
  have dψ := (hψ.contDiffAt hn).differentiableAt (by norm_num)
  have dθ' := (cθ'.contDiffAt hn).differentiableAt (by norm_num)
  have dψ' := (cψ'.contDiffAt hn).differentiableAt (by norm_num)
  have hξW : EqOn (PerturbationState.ofScalars (fun y ↦ ω y - P.vorticity y)
      (fun y ↦ θ y - P.temperature y)).xi
      (∂[(1 : Fin 2)] (fun y ↦ θ y - P.temperature y)) upperHalfPlane :=
    PerturbationState.ofScalars_xi_eqOn _ _
  have hd2 := eqOn_partialDeriv_partialDeriv_sub hU hθ cθ'
  have hdψ2 := eqOn_partialDeriv_partialDeriv_sub hU hψ cψ'
  have hcomm := Boussinesq.eqOn_partialDeriv_comm hψ hx
  have hcomm' := Boussinesq.eqOn_partialDeriv_comm cψ' hx
  obtain ⟨su, sv, sux, suy, -⟩ := streamVelocity_eqOn (fun y ↦ ψ y - P.streamFunction y) hx
  have h10 : P.velocityDeriv 1 0 x = -(∂[(1 : Fin 2)] (∂[(1 : Fin 2)] P.streamFunction)) x := by
    rw [P.velocityDeriv_eqOn 1 0 hx]
    simp only [planarStreamVelocity_apply_zero, partialDeriv_neg_fun]
  simp only [PerturbationState.add_xi, Pi.add_apply]
  rw [hP.eqOn_residual_xi hx, (P.linearizedOperator_eqOn _ _).2.2 hx]
  beta_reduce
  rw [FrozenProfile.Spec.velocityDeriv_zero_zero hx, h10]
  simp only [nonlinearTerm, velocityTerm, transportTerm_eqOn _ _ _ hx, su, sv, sux, suy,
    strainFreeVelocity_u_eq, strainFreeVelocity_v_eq, strainFreeVelocity_ux_eq,
    strainFreeVelocity_uy_eq, (P.strainRange_eqOn).2.2 hx,
    advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two, P.transport_eqOn hx,
    Boussinesq.rescaledXiTendency_eq, hξW hx, eqOn_partialDeriv hU hξW 0 hx,
    eqOn_partialDeriv hU hξW 1 hx, PerturbationState.ofScalars_eta_eqOn _ _ hx,
    hd2 0 1 hx, hd2 1 1 hx, hdψ2 0 1 hx, hdψ2 1 1 hx, hcomm, hcomm']
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarStreamVelocity_apply_zero,
    planarStreamVelocity_apply_one, partialDeriv_sub dθ dθ', partialDeriv_sub dψ dψ',
    FrozenProfile.temperatureRate]
  ring

end Algebra

/-! ### The perturbed normalization and the perturbation system -/

/-- **The perturbed normalization (2.19)**: if the solution satisfies the normalization (2.9) at
time `t` with the profile dilation rate `c_l(t) = c̄_l` and its stream function is `C²`, then
`c_ω(t) = c̄_ω + u_x(0)` and `c_θ(t) = c̄_θ + 2 u_x(0)` for the strain `u_x(0)` of the perturbation
stream `ψ - ψ̄`. These are the rates of the perturbation system, and the first identity gives the
closeness of `c_ω(t)` to `c̄_ω` in `IsAdmissibleHistory.staysNearProfile`. Proof: by (2.9) for the
solution and the definition of `c̄_ω`, `c_ω(t) - c̄_ω = u_x(t, 0) - ū_x(0)`; this difference is the
strain of `ψ - ψ̄` because the mixed second derivatives of `ψ` and of `ψ̄` have limits at the
origin from the open upper half-plane. -/
theorem vorticityRate_eq_add_streamStrain {sol : VorticityStreamFields} {cl cω cθ : ℝ → ℝ}
    {t : ℝ} (hnorm : SatisfiesRescalingNormalizationAt sol cl cω cθ t)
    (hcl : cl t = P.spatialRate) (hψ : ContDiff ℝ 2 fun y ↦ sol.streamFunction y t) :
    cω t = P.vorticityRate + streamStrain (perturbationStream P sol t) ∧
      cθ t = P.temperatureRate + 2 * streamStrain (perturbationStream P sol t) := by
  have hU := isOpen_upperHalfPlane
  have hs := Boussinesq.upperHalfPlane_subset_closed
  have cψ' : ContDiffOn ℝ 2 P.streamFunction upperHalfPlane :=
    (hP.streamFunction_regular.mono hs).of_le (by norm_num)
  have hsub := eqOn_partialDeriv_partialDeriv_sub hU hψ.contDiffOn cψ' 0 1
  have h1 : Tendsto (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun y ↦ sol.streamFunction y t))
      (𝓝[upperHalfPlane] 0)
      (𝓝 ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun y ↦ sol.streamFunction y t)) 0)) :=
    Boussinesq.tendsto_iteratedPartialDeriv_of_contDiff hψ [0, 1] (by simp)
  have h2 := (h1.sub hP.tendsto_strain).congr' (eventuallyEq_nhdsWithin_of_eqOn
    hsub.symm)
  have hstrain : streamStrain (perturbationStream P sol t) =
      -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun y ↦ sol.streamFunction y t)) 0 -
        originLimit (P.velocityDeriv 0 0) := by
    have hp : perturbationStream P sol t = fun x ↦ sol.streamFunction x t - P.streamFunction x :=
      rfl
    rw [streamStrain, mixedDerivAtOrigin, hp, originLimit_eq_of_tendsto h2]
    ring
  have hω := hnorm.vorticity_rate_eq
  have hθ := hnorm.temperature_rate_eq
  rw [Boussinesq.tangentialVelocityXAtOrigin_eq] at hω
  refine ⟨?_, ?_⟩
  · rw [hω, hcl, hstrain, FrozenProfile.vorticityRate]
    ring
  · rw [hθ, hω, hcl, hstrain, FrozenProfile.temperatureRate, FrozenProfile.vorticityRate]
    ring

/-- **The perturbation system from the time derivatives of the temperature gradient**, Part I
(2.17)-(2.21) in the form (4.10): for a solution of the rescaled equations at time `t` on the open
upper half-plane with the rates `c_l(t) = c̄_l`, `c_ω(t) = c̄_ω + c_ω`, `c_θ(t) = c̄_θ + 2 c_ω`,
the perturbation satisfies `∂_t W = F̄ + 𝓛W + 𝓝(W)` at a point `x` of the open upper half-plane
where the vorticity is differentiable in time, the temperature slices near `t` are differentiable
at `x`, and the gradient `∇θ(x)` has the time derivative `∇` of the temperature tendency. Joint
`C²` regularity of the temperature gives these (`hasDerivAt_perturbation`). This is the general
form: along an admissible history the hypothesis on the gradient is proved from the temperature
equation (`IsAdmissibleHistory.hasDerivAt_perturbation`). Proof: the time derivative of each
component is the right side of its rescaled equation for the total fields, and the algebra of the
linearization identifies it with the component of `F̄ + 𝓛W + 𝓝(W)`. -/
theorem hasDerivAt_perturbation_of_hasDerivAt_partialDeriv {sol : VorticityStreamFields}
    {cl cω cθ : ℝ → ℝ} {t : ℝ}
    (hvort : SatisfiesRescaledVorticityEquationAtTime sol cl cω upperHalfPlane t)
    (hcl : cl t = P.spatialRate)
    (hcω : cω t = P.vorticityRate + streamStrain (perturbationStream P sol t))
    (hcθ : cθ t = P.temperatureRate + 2 * streamStrain (perturbationStream P sol t))
    (hω : ContDiffOn ℝ 1 (fun y ↦ sol.vorticity y t) upperHalfPlane)
    (hθ : ContDiffOn ℝ 2 (fun y ↦ sol.temperature y t) upperHalfPlane)
    (hψ : ContDiffOn ℝ 2 (fun y ↦ sol.streamFunction y t) upperHalfPlane)
    {x : ℝ^2} (hx : x ∈ upperHalfPlane)
    (hωt : DifferentiableAt ℝ (fun s ↦ sol.vorticity x s) t)
    (hnear : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun y ↦ sol.temperature y s) x)
    (hTη : ∀ i : Fin 2, HasDerivAt (fun s ↦ (∂[i] fun y ↦ sol.temperature y s) x)
      ((∂[i] (rescaledTemperatureTendency (cl t) (cθ t) (fun y ↦ sol.temperature y t)
        (fun y ↦ sol.streamFunction y t))) x) t) (j : Fin 3) :
    HasDerivAt (fun s ↦ (perturbation P sol s).component j x)
      ((P.residual + P.linearizedOperator (perturbation P sol t) (perturbationStream P sol t) +
        nonlinearTerm (perturbation P sol t) (perturbationStream P sol t)).component j x) t := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  have hV : (fun z ↦ rescaledTransportVelocity sol cl z t) =
      fun z ↦ cl t • z + planarStreamVelocity (fun y ↦ sol.streamFunction y t) z := rfl
  have dθ' : DifferentiableAt ℝ P.temperature x :=
    (hP.temperature_regular.contDiffOn.contDiffAt hH).differentiableAt (by norm_num)
  fin_cases j
  · -- the vorticity component
    have hd : HasDerivAt (fun s ↦ sol.vorticity x s - P.vorticity x)
        (rescaledVorticityTendency (cl t) (cω t) (fun y ↦ sol.vorticity y t)
          (∂[(0 : Fin 2)] fun y ↦ sol.temperature y t) (fun y ↦ sol.streamFunction y t) x) t := by
      refine (hωt.hasDerivAt.sub_const _).congr_deriv ?_
      have := hvort hx
      rw [hV] at this
      simp only [rescaledVorticityTendency]
      linarith
    rw [hcl, hcω] at hd
    exact hd.congr_deriv
      (hP.residual_add_linearizedOperator_add_nonlinearTerm_omega hω hθ hψ hx).symm
  · -- the `θ_x` component
    have hd := (hTη 0).sub_const ((∂[(0 : Fin 2)] P.temperature) x)
    rw [Boussinesq.partialDeriv_temperatureTendency_eq _ _ hθ hψ hx, hcl, hcθ] at hd
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hnear] with s hs
      change (PerturbationState.ofScalars _ _).eta x = _
      rw [PerturbationState.ofScalars_eta_eqOn _ _ hx]
      exact partialDeriv_sub hs dθ'
    · exact (hP.residual_add_linearizedOperator_add_nonlinearTerm_eta
        (ω := fun y ↦ sol.vorticity y t) hθ hψ hx).symm
  · -- the `θ_y` component
    have hd := (hTη 1).sub_const ((∂[(1 : Fin 2)] P.temperature) x)
    rw [Boussinesq.partialDeriv_one_temperatureTendency_eq _ _ hθ hψ hx, hcl, hcθ] at hd
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hnear] with s hs
      change (PerturbationState.ofScalars _ _).xi x = _
      rw [PerturbationState.ofScalars_xi_eqOn _ _ hx]
      exact partialDeriv_sub hs dθ'
    · exact (hP.residual_add_linearizedOperator_add_nonlinearTerm_xi
        (ω := fun y ↦ sol.vorticity y t) hθ hψ hx).symm

end FrozenProfile.Spec

/-! ### Vanishing at the origin, Part I (2.22) -/

/-- A function `C²` on the closed upper half-plane whose value and first derivatives within it
vanish at the origin is `O(|x|²)` there. This is the Taylor step of (2.22) and of the vanishing
statements of `Stability/NonlinearJets.lean` and `Stability/NonlinearVanishing.lean`. Proof: the
closed half-plane is convex, so the derivative, which vanishes at the origin, is `O(|x|)` near
it, and the mean value inequality gives `O(|x|²)` (`PDE.isBigO_sq_of_contDiffOn` of PDEAtlas). -/
theorem vanishesToOrder_two_of_partialDerivWithin {f : ℝ^2 → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | 0 ≤ x 1}) (h0 : f 0 = 0)
    (h1 : ∀ i : Fin 2, partialDerivWithin i f {x | 0 ≤ x 1} 0 = 0) : VanishesToOrder 2 f := by
  have hconv : Convex ℝ {x : ℝ^2 | 0 ≤ x 1} :=
    convex_halfSpace_ge (EuclideanSpace.proj (1 : Fin 2)).isLinear 0
  have h := PDE.isBigO_sq_of_contDiffOn hconv (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1)
    (by simp) hf h0 (PDE.fderivWithin_eq_zero_of_partialDerivWithin h1)
  simpa [VanishesToOrder] using h

namespace FrozenProfile.Spec

variable {P : FrozenProfile} (hP : P.Spec)
include hP

/-- **Part I (2.22)**: the perturbation `W = (ω, θ_x, θ_y)` of a field with the symmetry (Sym)
whose traces `ω_x(0)` and `θ_xx(0)` are those of the profile vanishes to second order at the
origin, `ω, θ_x, θ_y = O(|x|²)`, for a vorticity `C²` and a temperature `C³` up to the boundary.
The traces are conserved by the normalization (2.10).
`FrozenProfile.Spec.vanishesToOrder_perturbation_of_traces` applies this to solutions that keep
the traces of their data, as the solutions of local well-posedness do. Proof: each component is
`C²` up to the boundary, and at the origin its value and its two first derivatives vanish: by
oddness in `x₁` for `ω`, `θ_x` and their `y` derivatives, by the traces for `∂ₓω` and `∂ₓθ_x`,
and for `θ_y` because `θ - θ̄` is even in `x₁` and vanishes on the axis `x₁ = 0`. Then
`vanishesToOrder_two_of_partialDerivWithin` applies. -/
theorem vanishesToOrder_perturbation {sol : VorticityStreamFields} {t : ℝ}
    (hω : ContDiffOn ℝ 2 (fun y ↦ sol.vorticity y t) {x | 0 ≤ x 1})
    (hθ : ContDiffOn ℝ 3 (fun y ↦ sol.temperature y t) {x | 0 ≤ x 1})
    (hsym : IsSymmetricData (fun y ↦ sol.vorticity y t) (fun y ↦ sol.temperature y t))
    (hωx : xDerivAtOrigin (fun y ↦ sol.vorticity y t) = xDerivAtOrigin P.vorticity)
    (hθxx : xxDerivAtOrigin (fun y ↦ sol.temperature y t) = xxDerivAtOrigin P.temperature)
    (j : Fin 3) : VanishesToOrder 2 ((perturbation P sol t).component j) := by
  set H : Set (ℝ^2) := {x | 0 ≤ x 1}
  set f : ℝ^2 → ℝ := fun y ↦ sol.vorticity y t - P.vorticity y
  set g : ℝ^2 → ℝ := fun y ↦ sol.temperature y t - P.temperature y
  have hU := isOpen_upperHalfPlane
  have hs := Boussinesq.upperHalfPlane_subset_closed
  have hHu : UniqueDiffOn ℝ H := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have h0H : (0 : ℝ^2) ∈ H := by simp [H]
  have hu0 := hHu 0 h0H
  have hR : ∀ y ∈ H, coordinateReflection (0 : Fin 2) y ∈ H := fun y hy ↦ by
    simpa [H, coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide)] using hy
  have hR0 : coordinateReflection (0 : Fin 2) (0 : ℝ^2) = 0 := by simp
  have hRR : ∀ y : ℝ^2, coordinateReflection (0 : Fin 2) (coordinateReflection 0 y) = y :=
    fun y ↦ by ext i; fin_cases i <;> simp [coordinateReflection_apply_of_ne]
  have cω' : ContDiffOn ℝ 2 P.vorticity H := hP.vorticity_regular.contDiffOn.of_le (by norm_num)
  have cθ' : ContDiffOn ℝ 3 P.temperature H :=
    hP.temperature_regular.contDiffOn.of_le (by norm_num)
  have hf : ContDiffOn ℝ 2 f H := hω.sub cω'
  have hg : ContDiffOn ℝ 3 g H := hθ.sub cθ'
  -- by the symmetry of the field and of the profile, `f` is odd and `g` is even in `x₁`, and
  -- `g = 0` on the axis `x₁ = 0`
  have hfodd : ∀ y ∈ H, f (coordinateReflection 0 y) = -f y := fun y hy ↦ by
    simp only [f, hsym.vorticity_odd y hy, hP.symmetric.vorticity_odd y hy]
    ring
  have hgeven : ∀ y ∈ H, g (coordinateReflection 0 y) = g y := fun y hy ↦ by
    simp only [g, hsym.temperature_even y hy, hP.symmetric.temperature_even y hy]
  have hgaxis : ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → g y = 0 := fun y hy0 hy1 ↦ by
    simp only [g, hsym.temperature_axis y hy0 hy1, hP.symmetric.temperature_axis y hy0 hy1,
      sub_zero]
  have dg : DifferentiableOn ℝ g H := hg.differentiableOn (by norm_num)
  -- the parities of `θ_x = ∂ₓg` (odd) and `θ_y = ∂ᵧg` (even)
  have hηodd : ∀ y ∈ H, partialDerivWithin 0 g H (coordinateReflection 0 y) =
      -partialDerivWithin 0 g H y := fun y hy ↦ by
    have h := PDE.partialDerivWithin_coordinateReflection_of_even hR hgeven (hR y hy)
      (hHu _ (hR y hy)) (by rw [hRR]; exact dg y hy) 0
    rw [hRR] at h
    simpa using h
  have hξeven : ∀ y ∈ H, partialDerivWithin 1 g H (coordinateReflection 0 y) =
      partialDerivWithin 1 g H y := fun y hy ↦ by
    have h := PDE.partialDerivWithin_coordinateReflection_of_even hR hgeven (hR y hy)
      (hHu _ (hR y hy)) (by rw [hRR]; exact dg y hy) 1
    rw [hRR] at h
    simpa using h
  -- the tangential derivative of `g` vanishes on the axis
  have hξaxis : ∀ q : ℝ^2, q 0 = 0 → 0 ≤ q 1 → partialDerivWithin 1 g H q = 0 :=
    fun q hq0 hq1 ↦ PDE.fderivWithin_apply_eq_zero_of_ray (fun r hr ↦ by
      refine ⟨?_, hgaxis _ (by simp [hq0]) (by simp; linarith)⟩
      simp [H]
      linarith) (dg q (by simpa [H] using hq1))
  have := Boussinesq.neBot_upperHalfPlane
  fin_cases j
  · -- the vorticity component
    refine vanishesToOrder_two_of_partialDerivWithin hf ?_ fun i ↦ ?_
    -- `f(0) = 0` by oddness
    · have h := hfodd 0 h0H
      rw [hR0] at h
      change f 0 = 0
      linarith
    · fin_cases i
      -- `∂ₓf(0) = 0`: it is the limit of `∂ₓω - ∂ₓω̄` from the interior, and the traces agree
      · change partialDerivWithin 0 f H 0 = 0
        have t1 : Tendsto (∂[(0 : Fin 2)] f) (𝓝[upperHalfPlane] 0)
            (𝓝 (partialDerivWithin 0 f H 0)) :=
          Boussinesq.tendsto_iteratedPartialDeriv_upperHalfPlane [0] (hf.of_le (by norm_num))
        have tω : Tendsto (∂[(0 : Fin 2)] fun y ↦ sol.vorticity y t) (𝓝[upperHalfPlane] 0)
            (𝓝 (xDerivAtOrigin fun y ↦ sol.vorticity y t)) :=
          tendsto_originLimit ((IsSmoothToBoundary.of_contDiffOn
            (hω.of_le (by norm_num) : ContDiffOn ℝ 1 _ H)).exists_tendsto [0] (by norm_num))
        have t2 := (tω.sub hP.tendsto_xDeriv_vorticity).congr'
          (eventuallyEq_nhdsWithin_of_eqOn (eqOn_partialDeriv_sub hU
            ((hω.mono hs).differentiableOn (by norm_num))
            ((cω'.mono hs).differentiableOn (by norm_num)) 0).symm)
        rw [hωx, sub_self] at t2
        exact tendsto_nhds_unique t1 t2
      -- `∂ᵧf(0) = 0`: the `y` derivative of a function odd in `x₁` is odd in `x₁`
      · change partialDerivWithin 1 f H 0 = 0
        have h := PDE.partialDerivWithin_coordinateReflection_of_odd hR hfodd h0H hu0
          (by rw [hR0]; exact (hf.differentiableOn (by norm_num)) 0 h0H) 1
        rw [hR0] at h
        simp at h
        linarith
  · -- `θ_x - θ̄_x`
    have he : ContDiffOn ℝ 2 (partialDerivWithin 0 g H) H :=
      hg.partialDerivWithin (m := 2) 0 hHu (by norm_num)
    refine vanishesToOrder_two_of_partialDerivWithin he ?_ fun i ↦ ?_
    -- `∂ₓg(0) = 0` by oddness of `∂ₓg`
    · have h := hηodd 0 h0H
      rw [hR0] at h
      change partialDerivWithin 0 g H 0 = 0
      linarith
    · fin_cases i
      -- `∂ₓ∂ₓg(0) = 0`: it is the limit of `∂ₓ∂ₓθ - ∂ₓ∂ₓθ̄` from the interior, and the traces agree
      · change partialDerivWithin 0 (partialDerivWithin 0 g H) H 0 = 0
        have t1 : Tendsto (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] g)) (𝓝[upperHalfPlane] 0)
            (𝓝 (partialDerivWithin 0 (partialDerivWithin 0 g H) H 0)) :=
          Boussinesq.tendsto_iteratedPartialDeriv_upperHalfPlane [0, 0] (hg.of_le (by norm_num))
        have tθ : Tendsto (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ sol.temperature y t))
            (𝓝[upperHalfPlane] 0) (𝓝 (xxDerivAtOrigin fun y ↦ sol.temperature y t)) :=
          tendsto_originLimit ((IsSmoothToBoundary.of_contDiffOn
            (hθ.of_le (by norm_num) : ContDiffOn ℝ 2 _ H)).exists_tendsto [0, 0] (by norm_num))
        have t2 := (tθ.sub hP.tendsto_xxDeriv_temperature).congr'
          (eventuallyEq_nhdsWithin_of_eqOn (eqOn_partialDeriv_partialDeriv_sub hU
            ((hθ.mono hs).of_le (by norm_num)) ((cθ'.mono hs).of_le (by norm_num)) 0 0).symm)
        rw [hθxx, sub_self] at t2
        exact tendsto_nhds_unique t1 t2
      -- `∂ᵧ∂ₓg(0) = 0`: `∂ₓg` is odd in `x₁`
      · change partialDerivWithin 1 (partialDerivWithin 0 g H) H 0 = 0
        have h := PDE.partialDerivWithin_coordinateReflection_of_odd hR hηodd h0H hu0
          (by rw [hR0]; exact (he.differentiableOn (by norm_num)) 0 h0H) 1
        rw [hR0] at h
        simp at h
        linarith
  · -- `θ_y - θ̄_y`
    have hx : ContDiffOn ℝ 2 (partialDerivWithin 1 g H) H :=
      hg.partialDerivWithin (m := 2) 1 hHu (by norm_num)
    -- `∂ᵧg(0) = 0` because `g = 0` on the axis
    refine vanishesToOrder_two_of_partialDerivWithin hx (hξaxis 0 (by simp) (by simp))
      fun i ↦ ?_
    fin_cases i
    -- `∂ₓ∂ᵧg(0) = 0`: the `x` derivative of a function even in `x₁` vanishes at `x₁ = 0`
    · change partialDerivWithin 0 (partialDerivWithin 1 g H) H 0 = 0
      have h := PDE.partialDerivWithin_coordinateReflection_of_even hR hξeven h0H hu0
        (by rw [hR0]; exact (hx.differentiableOn (by norm_num)) 0 h0H) 0
      rw [hR0] at h
      simp at h
      linarith
    -- `∂ᵧ∂ᵧg(0) = 0`: `∂ᵧg = 0` on the axis
    · exact PDE.fderivWithin_apply_eq_zero_of_ray (fun r hr ↦ by
        refine ⟨by simpa [H] using hr, hξaxis _ (by simp) (by simpa using hr)⟩)
        ((hx.differentiableOn (by norm_num)) 0 h0H)

end FrozenProfile.Spec

end Boussinesq.BoundaryBlowup
