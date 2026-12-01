/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.Linearization
public import BoussinesqBlowup.Boundary.FiniteRank.ModeJets
public import BoussinesqBlowup.Boundary.Stability.Linearization

/-!
# The difference of the 3D and the planar linearizations: local and nonlocal parts

## Motivation

The finite-rank part `Ŵ₂` solves the Boussinesq linear equation up to a residual, but in the
Euler estimate the Euler linear operator acts on it. Which terms make up the difference of the
two operators on a state, so that each can be estimated by its own mechanism? (step 4 of the
Euler outline, the comparison of Part I, Section 6.4.9; question `bb-euler`)

## The idea

Chen and Hou, Part I, Section 6.4.9, compare the linear operator `𝓛` of 3D Euler (6.73) with the
Boussinesq operator `𝓛_2D` on the finite-rank part `Ŵ₂` and split the difference into a local
part, which acts on `Ŵ₂` through the profile, and a nonlocal part, which acts on the profile
through the velocity of `Ŵ₂`. On the open upper half-plane, for any state `W` whose vorticity has
the rescaled stream `φ` (at the scale `c`) and the half-plane stream `ψ`, with the truncated profile
`Q = (ω̄₀, θ̄₀)` and its rescaled stream `Ψ`,

`𝓛 W - 𝓛_2D W = localDifference P c Ψ W + nonlocalDifference P Q c φ ψ`

(`rescaledLinearization_sub_linearizedOperator_eqOn`), where, with `b = ū - ū_2D` the difference
of the profile velocities, `d = c̄_ω - c̄_ω,2D` the difference of the rates and `r = 1 - c y`,

* `localDifference`: `(-b·∇ω + d ω + (r⁻⁴ - 1) η, -b·∇η + (2d - ∂ₓb₀) η - ∂ₓb₁ ξ,
  -b·∇ξ + (2d - ∂ᵧū₁ - ∂ₓū_{2D,0}) ξ - ∂ᵧb₀ η)`; the planar velocity is divergence free, so
  the damping of `ξ` is `2d - ∂ᵧb₁`, while the 3D velocity is not, `∂ₓū₀ + ∂ᵧū₁ = (c/r) ū₁`;
* `nonlocalDifference`: with the 3D velocity `u` of `φ` and the planar velocity `u_2D = ∇^⊥ψ`,
  `-u·∇ω̄₀ + c_ω ω̄₀ + u_2D·∇ω̄ - c_ω,2D ω̄` for the vorticity and
  `-∂ⱼ(u·∇θ̄₀) + 2 c_ω ∂ⱼθ̄₀ + ∂ⱼ(u_2D·∇θ̄) - 2 c_ω,2D ∂ⱼθ̄` for `η` (`j = x`) and `ξ` (`j = y`),
  with `c_ω = u_x(0)` and `c_ω,2D = ∂ₓu_{2D,0}(0)`.

The planar operator `FrozenProfile.linearizedOperator` uses the strain-free velocity and the
strain range `c_ω f̄_{c_ω}`; their sum is the full planar velocity term, the form above. The strain
mode is kept in both operators, as in the field `finiteRank` of the inner comparisons; the
coupling fields remove it. The identity is algebra at each point: the two operators are written
out, the transport field of 3D Euler is the planar one plus `b`, and the derivatives
`∂ⱼ(u_2D·∇θ̄)` are expanded by the product rule.

## Main results

* `localDifference` (definition): the terms of `𝓛 W - 𝓛_2D W` that act on `W`.
* `nonlocalDifference` (definition): the terms that act on the profile through the velocity of
  `W`; it depends on `W` only through the two streams.
* `rescaledLinearization_sub_linearizedOperator_eqOn`: the identity
  `𝓛 W - 𝓛_2D W = localDifference P c Ψ W + nonlocalDifference P Q c φ ψ` on the open upper
  half-plane, in every component (all profiles with `P.Spec`, all pairs `Q`, scales, streams
  `Ψ`, `φ`, states `W` and streams `ψ` of class `C²` on the open upper half-plane).

## Relations

The Euler operator `rescaledLinearization`, the transport field `profileTransport` and the rate
`profileVorticityRate` are defined in `Linearization.lean`. The planar operator is
`FrozenProfile.linearizedOperator` with `FrozenProfile.linearizedOperator_eqOn` and
`FrozenProfile.strainRange_eqOn` (`BoussinesqBlowup/Boundary/Interfaces/FiniteRank.lean`); the
strain-free velocity is rewritten by the lemmas `strainFreeVelocity_u_eq` to
`strainFreeVelocity_vx_eq` of `BoussinesqBlowup/Boundary/Stability/Linearization.lean`.

`FiniteRankComparison.lean` uses the identity at `W = Ŵ₂` for the field `finiteRank` of
`InnerComparisons`. The local part is estimated in `FiniteRankLocalNear.lean` and
`FiniteRankLocalFar.lean`, the nonlocal part in `FiniteRankNonlocal.lean` and
`FiniteRankNonlocalNear.lean`.

## What stays open

Nothing in this module: it has two definitions and an identity. No estimate is proved here.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (4.10), (6.73), Section 6.4.9.
-/

@[expose] public noncomputable section

open PDE (advectiveDerivative_eq_sum_mul_partialDeriv partialDeriv_add partialDeriv_neg
  partialDeriv_partialDeriv_comm_at)

open PDE (partialDeriv_mul)

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open PDE (advectiveDerivative)

set_option linter.missingDocs true

/-- **The local part of the difference of the linearizations**: the terms of `𝓛 W - 𝓛_2D W`
that act on `W`, with `b = ū - ū_2D` the difference of the profile velocities of the 3D stream
`Ψ` at the scale `c` and of the planar profile, `d = c̄_ω - c̄_ω,2D` and `r = 1 - c y`:
`(-b·∇ω + d ω + (r⁻⁴ - 1) η, -b·∇η + (2d - ∂ₓb₀) η - ∂ₓb₁ ξ,
-b·∇ξ + (2d - ∂ᵧū₁ - ∂ₓū_{2D,0}) ξ - ∂ᵧb₀ η)`. The derivatives of the planar profile velocity are
those within the closed upper half-plane, as in `FrozenProfile.linearizedOperator`. -/
def localDifference (P : FrozenProfile) (c : ℝ) (Ψ : ℝ^2 → ℝ) (W : PerturbationState) :
    PerturbationState where
  omega x :=
    -advectiveDerivative (fun y ↦ rescaledVelocity c Ψ y - P.velocity y) W.omega x +
      (profileVorticityRate P c Ψ - P.vorticityRate) * W.omega x +
      (1 / radius c x ^ 4 - 1) * W.eta x
  eta x :=
    -advectiveDerivative (fun y ↦ rescaledVelocity c Ψ y - P.velocity y) W.eta x +
      (2 * (profileVorticityRate P c Ψ - P.vorticityRate) -
        ((∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c Ψ y 0) x - P.velocityDeriv 0 0 x)) *
          W.eta x -
      ((∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c Ψ y 1) x - P.velocityDeriv 0 1 x) * W.xi x
  xi x :=
    -advectiveDerivative (fun y ↦ rescaledVelocity c Ψ y - P.velocity y) W.xi x +
      (2 * (profileVorticityRate P c Ψ - P.vorticityRate) -
        (∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c Ψ y 1) x - P.velocityDeriv 0 0 x) * W.xi x -
      ((∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c Ψ y 0) x - P.velocityDeriv 1 0 x) * W.eta x

/-- **The nonlocal part of the difference of the linearizations**: the terms of `𝓛 W - 𝓛_2D W`
that act on the profile through the velocity of `W`, the 3D velocity `u` of the rescaled stream
`φ` at the scale `c` against the truncated profile `Q = (ω̄₀, θ̄₀)` and the planar velocity
`u_2D = ∇^⊥ψ` of the half-plane stream `ψ` against the planar profile, with the strain mode:
`-u·∇ω̄₀ + c_ω ω̄₀ + u_2D·∇ω̄ - c_ω,2D ω̄` and
`-∂ⱼ(u·∇θ̄₀) + 2 c_ω ∂ⱼθ̄₀ + ∂ⱼ(u_2D·∇θ̄) - 2 c_ω,2D ∂ⱼθ̄`, `j = x, y`. It depends on `W` only
through the streams. -/
def nonlocalDifference (P : FrozenProfile) (Q : (ℝ^2 → ℝ) × (ℝ^2 → ℝ)) (c : ℝ)
    (φ ψ : ℝ^2 → ℝ) : PerturbationState where
  omega x :=
    -advectiveDerivative (rescaledVelocity c φ) Q.1 x + rescaledStrain c φ * Q.1 x +
      (advectiveDerivative (planarStreamVelocity ψ) P.vorticity x -
        streamStrain ψ * P.vorticity x)
  eta x :=
    -(∂[(0 : Fin 2)] (advectiveDerivative (rescaledVelocity c φ) Q.2)) x +
        2 * rescaledStrain c φ * (∂[(0 : Fin 2)] Q.2) x +
      ((∂[(0 : Fin 2)] (advectiveDerivative (planarStreamVelocity ψ) P.temperature)) x -
        2 * streamStrain ψ * (∂[(0 : Fin 2)] P.temperature) x)
  xi x :=
    -(∂[(1 : Fin 2)] (advectiveDerivative (rescaledVelocity c φ) Q.2)) x +
        2 * rescaledStrain c φ * (∂[(1 : Fin 2)] Q.2) x +
      ((∂[(1 : Fin 2)] (advectiveDerivative (planarStreamVelocity ψ) P.temperature)) x -
        2 * streamStrain ψ * (∂[(1 : Fin 2)] P.temperature) x)

/-- The 3D transport field is the planar one plus the difference of the profile velocities. -/
private theorem advectiveDerivative_profileTransport (P : FrozenProfile) (c : ℝ)
    (Ψ f : ℝ^2 → ℝ) (x : ℝ^2) :
    advectiveDerivative (profileTransport P c Ψ) f x =
      advectiveDerivative P.transport f x +
        advectiveDerivative (fun y ↦ rescaledVelocity c Ψ y - P.velocity y) f x := by
  simp only [advectiveDerivative, ← map_add]
  congr 1
  simp only [profileTransport, FrozenProfile.transport]
  abel

/-- The planar velocity term in coordinates. -/
private theorem advectiveDerivative_planarStreamVelocity (ψ f : ℝ^2 → ℝ) :
    advectiveDerivative (planarStreamVelocity ψ) f =
      fun y ↦ -(∂[(1 : Fin 2)] ψ) y * (∂[(0 : Fin 2)] f) y +
        (∂[(0 : Fin 2)] ψ) y * (∂[(1 : Fin 2)] f) y := by
  funext y
  rw [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two,
    planarStreamVelocity_apply_zero, planarStreamVelocity_apply_one]

/-- The derivative of the planar velocity term, for `ψ` and `f` of class `C²` at `x`. -/
private theorem partialDeriv_advectiveDerivative_planarStreamVelocity (i : Fin 2)
    {ψ f : ℝ^2 → ℝ} {x : ℝ^2} (hψ : ContDiffAt ℝ 2 ψ x) (hf : ContDiffAt ℝ 2 f x) :
    (∂[i] (advectiveDerivative (planarStreamVelocity ψ) f)) x =
      -(∂[i] (∂[(1 : Fin 2)] ψ)) x * (∂[(0 : Fin 2)] f) x -
          (∂[(1 : Fin 2)] ψ) x * (∂[i] (∂[(0 : Fin 2)] f)) x +
        ((∂[i] (∂[(0 : Fin 2)] ψ)) x * (∂[(1 : Fin 2)] f) x +
          (∂[(0 : Fin 2)] ψ) x * (∂[i] (∂[(1 : Fin 2)] f)) x) := by
  have dψ : ∀ k : Fin 2, DifferentiableAt ℝ (∂[k] ψ) x := fun k ↦
    (hψ.partialDeriv k (by norm_num : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by norm_num)
  have df : ∀ k : Fin 2, DifferentiableAt ℝ (∂[k] f) x := fun k ↦
    (hf.partialDeriv k (by norm_num : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by norm_num)
  have dn : DifferentiableAt ℝ (fun y ↦ -(∂[(1 : Fin 2)] ψ) y) x := (dψ 1).neg
  have hn : (∂[i] fun y ↦ -(∂[(1 : Fin 2)] ψ) y) x = -(∂[i] (∂[(1 : Fin 2)] ψ)) x :=
    partialDeriv_neg (f := ∂[(1 : Fin 2)] ψ)
  rw [advectiveDerivative_planarStreamVelocity,
    partialDeriv_add (f := fun y ↦ -(∂[(1 : Fin 2)] ψ) y * (∂[(0 : Fin 2)] f) y)
      (g := fun y ↦ (∂[(0 : Fin 2)] ψ) y * (∂[(1 : Fin 2)] f) y) (dn.mul (df 0))
      ((dψ 0).mul (df 1)),
    partialDeriv_mul (f := fun y ↦ -(∂[(1 : Fin 2)] ψ) y) dn (df 0),
    partialDeriv_mul (dψ 0) (df 1), hn]
  ring

/-- **The difference of the linearizations on the open upper half-plane**, Part I,
Section 6.4.9: for a profile with `P.Spec`, any truncated profile `Q`, scale `c`, streams `Ψ`,
`φ`, any state `W` and a stream `ψ` of class `C²` on the open upper half-plane,
`𝓛 W - 𝓛_2D W = localDifference P c Ψ W + nonlocalDifference P Q c φ ψ` there, componentwise.
The comparison of the two operators on `Ŵ₂` estimates the two parts separately. Proof: both
operators are written out at the point; the planar operator with the strain-free velocity and
the strain range is the full planar velocity term, the 3D transport field is the planar one plus
the difference of the profile velocities, and the rest is the product rule and algebra. -/
theorem rescaledLinearization_sub_linearizedOperator_eqOn {P : FrozenProfile} (hP : P.Spec)
    (Q : (ℝ^2 → ℝ) × (ℝ^2 → ℝ)) (c : ℝ) (Ψ φ : ℝ^2 → ℝ) (W : PerturbationState)
    {ψ : ℝ^2 → ℝ} (hψ : ContDiffOn ℝ 2 ψ upperHalfPlane) (j : Fin 3) :
    EqOn ((rescaledLinearization P Q c Ψ φ W - P.linearizedOperator W ψ).component j)
      ((localDifference P c Ψ W + nonlocalDifference P Q c φ ψ).component j) upperHalfPlane := by
  intro x hx
  have hxn : upperHalfPlane ∈ nhds x := isOpen_upperHalfPlane.mem_nhds hx
  have hψx : ContDiffAt ℝ 2 ψ x := hψ.contDiffAt hxn
  have hθx : ContDiffAt ℝ 2 P.temperature x :=
    (hP.temperature_regular.contDiffOn.of_le (by norm_num)).contDiffAt
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx)
  -- the planar velocity `∇^⊥ψ` and its first derivatives at an interior point
  obtain ⟨hu, hv, hux, huy, hvx⟩ := streamVelocity_eqOn ψ hx
  -- the mixed second derivatives of `θ̄` and of `ψ` commute at `x`
  have hθc : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] P.temperature)) x =
      (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] P.temperature)) x :=
    partialDeriv_partialDeriv_comm_at 0 1 hθx
  have hψc : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ)) x = (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] ψ)) x :=
    partialDeriv_partialDeriv_comm_at 0 1 hψx
  -- the derivatives `∂ⱼ(u_2D·∇θ̄)` by the product rule, and `u_2D·∇ω̄` in coordinates
  have hA := partialDeriv_advectiveDerivative_planarStreamVelocity 0 hψx hθx
  have hB := partialDeriv_advectiveDerivative_planarStreamVelocity 1 hψx hθx
  have hω := advectiveDerivative_planarStreamVelocity ψ P.vorticity
  -- in each component: the planar operator at `x`, the strain range, the strain-free velocity
  -- in terms of `∇^⊥ψ`, then the definitions and algebra
  fin_cases j
  · obtain ⟨hL, -, -⟩ := P.linearizedOperator_eqOn W ψ
    simp only [Fin.zero_eta, PerturbationState.component_zero, PerturbationState.sub_omega,
      PerturbationState.add_omega, Pi.sub_apply, Pi.add_apply]
    rw [hL hx]
    beta_reduce
    rw [(P.strainRange_eqOn).1 hx, strainFreeVelocity_u_eq, strainFreeVelocity_v_eq, hu,
      hv]
    simp only [rescaledLinearization, localDifference, nonlocalDifference,
      advectiveDerivative_profileTransport, hω, radius]
    ring
  · obtain ⟨-, hL, -⟩ := P.linearizedOperator_eqOn W ψ
    simp only [Fin.mk_one, PerturbationState.component_one, PerturbationState.sub_eta,
      PerturbationState.add_eta, Pi.sub_apply, Pi.add_apply]
    rw [hL hx]
    beta_reduce
    rw [(P.strainRange_eqOn).2.1 hx, strainFreeVelocity_u_eq, strainFreeVelocity_v_eq,
      strainFreeVelocity_ux_eq, strainFreeVelocity_vx_eq, hu, hv, hux, hvx]
    simp only [rescaledLinearization, localDifference, nonlocalDifference,
      advectiveDerivative_profileTransport, hA]
    rw [hθc]
    ring
  · obtain ⟨-, -, hL⟩ := P.linearizedOperator_eqOn W ψ
    simp only [Fin.reduceFinMk, PerturbationState.component_two, PerturbationState.sub_xi,
      PerturbationState.add_xi, Pi.sub_apply, Pi.add_apply]
    rw [hL hx]
    beta_reduce
    rw [(P.strainRange_eqOn).2.2 hx, strainFreeVelocity_u_eq, strainFreeVelocity_v_eq,
      strainFreeVelocity_ux_eq, strainFreeVelocity_uy_eq, hu, hv, hux, huy]
    simp only [rescaledLinearization, localDifference, nonlocalDifference,
      advectiveDerivative_profileTransport, hB]
    rw [hθc, hψc]
    ring

end Euler.BoundaryBlowup
