/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.ForcingBounds

/-!
# The decaying-weight tables and the operators they bound

## Motivation

The final inequalities (D.4) and (D.6) are stated over tables. Which bounds of the forcing must
these tables dominate, written as formulas in the profile, the weights and the tables of the
forcing? (question `bb-assumed`)

## The idea

The weighted sup estimates with the decaying weights `φᵢ` of Chen and Hou, Part I, Section 5.3
and Appendix D.1, check the stability conditions
(D.4) `-d^num_{i,L}(φᵢ) E_* - Lᵢ(φᵢ) - NFᵢ(φᵢ) ≥ λ E_*` and
(D.6) `-d^num_{1,L}(φ₄) E_* - (√2/τ₁)(L₁(φ₄) + NF₁(φ₄)) ≥ λ E_*`, `φ₄ = ψ₁ |x₁|^{-1/2}`, over the
tables `linearDecay`, `nonlinearDecay`, `linearAxis`, `nonlinearAxis` of `StabilityTables`. This
module states the bounds (D.2), (D.3) and (D.5) that those tables must dominate, as formulas in
the profile, the weights and the tables of a `ForcingBudget`.

* `decayCoupling i E x = (φᵢ/φⱼ) E`: the energy `E₁` controls `|W₁ⱼ| φⱼ`, hence
  `|W₁ⱼ| φᵢ ≤ (φᵢ/φⱼ) E₁`, the coupling factors `φ₁/φ₂`, `φ₂/φ₃`, `φ₃/φ₂` of (D.2) and (D.3).
* `axisCoupling E x = ((τ₁/√2) E, (φ₄/φ₂) E, (φ₄/φ₃) E)`: the axis term `τ₁⁻¹ √2 ‖ω₁ φ₄‖` of `E₁`
  controls `|ω₁| φ₄ ≤ (τ₁/√2) E₁`, and `|W₁ⱼ| φ₄ ≤ (φ₄/φⱼ) E₁`, (5.31) and (D.5).
* The linear bounds, (D.2) and the linear part of (D.5) at the energy level `E`, are
  `badTermBound` with these couplings and the velocity bounds `|ρ_f U_{A,f}| ≤ c_f E + C_ε̄,f` of
  (5.95), `U_A = u_A(ω₁) + u_A(ε̄₁)`. The coefficient table `c_f`
  (`ForcingBudget.vorticityVelocity`) bounds the remainder under `E₃ ≤ E`
  (`VelocityApproximation.IsRemainderBound`), which allows the growing-weight tables of the
  velocity as well; (D.2) as printed uses `E₁` only. Under the bootstrap assumption both energies
  are below `E_*`. For the decaying weights the bound is the smaller of this bound term by term
  and the combined bound, in which the nonlocal part `|B_op(u_A(ω₁), W̄)ᵢ| φᵢ` is bounded as one
  functional of `ω₁` by `Uᵢ E` (`ForcingBudget.vorticityNonlocal`, `FrozenProfile.IsNonlocalBound`)
  and only the Poisson-error part `u_A(ε̄₁)` keeps its bound term by term. A check of (D.2) can
  then use either route at each point.
* The nonlinear bounds are (D.3) and the nonlinear part of (D.5).

The condition (D.6) multiplies `linearAxis + nonlinearAxis` by `√2/τ₁`, so the axis tables are the
unscaled `L₁(φ₄)` and `NF₁(φ₄)`. Part I (D.5) prints the scaled nonlinear bound
`(√2/τ₁) NF₁(φ₄) ≤ (T_wg(U, φ₄) + |U_x(0)|) E₄ + (√2/τ₁)(φ₄/φ₁)(|N_{Ŵ₂,1} φ₁| + |F̄_loc,1 φ₁| +
|R_loc,1 φ₁|)`; `axisNonlinearBound` is that bound divided by `√2/τ₁`, with the residual term
taken from the axis table `|F̄_loc,1 φ₄|` of `ResidualCertificates.axis` in place of
`(φ₄/φ₁) |F̄_loc,1 φ₁|`.

## Main results

* `decayCoupling`, `axisCoupling`: the coupling bounds of `|W₁ⱼ| φᵢ` and `|W₁ⱼ| φ₄` (definitions).
* `ForcingBudget.remainderBound`: the velocity bounds `c_f E + C_ε̄,f` of (5.95) (definition).
* `FrozenProfile.decayLinearBound`, `FrozenProfile.axisLinearBound`: the linear bounds `Lᵢ(φᵢ)`
  of (D.2) and `L₁(φ₄)` of (D.5) at the energy level `E` (definitions).
* `decayNonlinearBound`, `axisNonlinearBound`: the nonlinear bounds `NFᵢ(φᵢ)` of (D.3) and the
  unscaled `NF₁(φ₄)` of (D.5) (definitions).
* `DecayingWeightLinks`: the four tables dominate these bounds at `E = E_*`, with
  `|U_x(0)| ≤ μ₆ E_* + |u_x(ε̄)(0)|` (Part I (5.112)), at every point of the quadrant (definition;
  fields `linear`, `nonlinear`, `axisLinear`, `axisNonlinear`).

## Relations

`ForcingBudget`, `FrozenProfile.badTermBound`, `weightTransportBound` and `stretchBound` are
defined in `Interfaces/ForcingBounds.lean`; `StabilityTables`, `ResidualBudget` and
`InequalityCertificates` in `Interfaces/Certificates.lean`.

`Interfaces/BoxCertificates.lean` states the same dominations on the box; beyond the box the
glued tables are the bound formulas themselves. So `Stability/FarFieldGlue.lean` proves
`DecayingWeightLinks` on the whole quadrant (`Certificates.decayingWeight`).
`Stability/DecayingWeights.lean` proves that the formulas bound the forcing of the components,
and that with the links (D.4) and (D.6) are the hypotheses (A.11) of Lemma A.2 for the
decaying-weight and axis components of `E₄` (`decayBudget`, `axisBudget`).
`EulerBlowup/Boundary/Stability/OnePointBounds.lean` uses the links for 3D Euler.

## What stays open

This module has definitions only. `DecayingWeightLinks` is not a field of the bundle: it is
proved in `Stability/FarFieldGlue.lean` from the field `NumericalBounds.box`.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 5.3, (5.18)-(5.31),
  (5.104)-(5.114), and Appendix D.1, (D.1)-(D.6).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- The coupling bounds `(φᵢ/φⱼ) E` of `|W₁ⱼ| φᵢ` when `E₁ ≤ E`: `|W₁ⱼ φⱼ| ≤ E₁` by the definition
(5.25) of `E₁`; these are the ratios of (5.24) and (D.2). -/
def decayCoupling (i : Fin 3) (E : ℝ) (x : ℝ^2) (j : Fin 3) : ℝ :=
  decayWeight i x / decayWeight j x * E

/-- The coupling bounds of `|W₁ⱼ| φ₄` when `E₁ ≤ E`: `(τ₁/√2) E` for `ω₁`, from the axis term
`τ₁⁻¹ √2 ‖ω₁ φ₄‖` of `E₁` in (5.25), and `(φ₄/φⱼ) E` for `η₁`, `ξ₁`; these enter (D.5). -/
def axisCoupling (E : ℝ) (x : ℝ^2) : Fin 3 → ℝ :=
  ![holderCoupling / √2 * E, axisWeight x / decayWeight 1 x * E,
    axisWeight x / decayWeight 2 x * E]

/-- The velocity bounds `|ρ_f U_{A,f}| ≤ c_f E + C_ε̄,f` of Part I (5.95) for the combined
remainder `U_A = u_A(ω₁) + u_A(ε̄₁)`, from the tables of a forcing budget. -/
def ForcingBudget.remainderBound (bf : ForcingBudget) (E : ℝ) (x : ℝ^2)
    (f : VelocityComponent) : ℝ :=
  bf.vorticityVelocity f x * E + bf.poissonVelocity f x

/-- The linear bound `Lᵢ(φᵢ)` of Part I (D.2) at the energy level `E`, the smaller of two bounds of
the bad term with the weight `φᵢ` and the coupling bounds `|W₁ⱼ φᵢ| ≤ (φᵢ/φⱼ) E`: `badTermBound`
with the velocity bounds of (5.95), the remainder coefficient table taken under `E₃ ≤ E` (the
estimate of (D.2) term by term); and `badTermBound` with the velocity bounds of `u_A(ε̄₁)` alone
plus `Uᵢ E` for the nonlocal part `|B_op(u_A(ω₁), W̄)ᵢ| φᵢ` (the combined estimate). -/
def FrozenProfile.decayLinearBound (P : FrozenProfile) (bf : ForcingBudget) (E : ℝ)
    (i : Fin 3) (x : ℝ^2) : ℝ :=
  min (P.badTermBound (decayWeight i) (decayCoupling i E x) (bf.remainderBound E x) i x)
    (P.badTermBound (decayWeight i) (decayCoupling i E x) (fun f ↦ bf.poissonVelocity f x) i x +
      bf.vorticityNonlocal i x * E)

/-- The linear bound `L₁(φ₄)` of Part I (D.5) at the energy level `E`:
`(φ₄/φ₂) E + (φ₄/ρ₁₀)(K_u |ω̄_x| + K_v |ω̄_y|)`, the bound of `B_mod,1 = η₁ - U_A·∇ω̄` in the axis
weight. -/
def FrozenProfile.axisLinearBound (P : FrozenProfile) (bf : ForcingBudget) (E : ℝ)
    (x : ℝ^2) : ℝ :=
  P.badTermBound axisWeight (axisCoupling E x) (bf.remainderBound E x) 0 x

/-- The nonlinear bound `NFᵢ(φᵢ)` of Part I (D.3) at the energy level `E`, with `a ≥ |U_x(0)|`:
the transport of the weight `T_wg(U, φᵢ) E`, the bound of `|N_{W₁,i}| φᵢ` with
`|W₁ⱼ φᵢ| ≤ (φᵢ/φⱼ) E` (the coefficients `|U_x(0)|`, `|U_x(0)| + |Ũ_x| + (φ₂/φ₃)|Ṽ_x|` and
`3 |U_x(0)| + |Ũ_x| + (φ₃/φ₂)|Ũ_y|` of `E₄`), and the tables of `|N_{Ŵ₂,i} φᵢ|`,
`|F̄_loc,i φᵢ|` and `|R_loc,i φᵢ|`. -/
def decayNonlinearBound (br : ResidualBudget) (bf : ForcingBudget) (a E : ℝ) (i : Fin 3)
    (x : ℝ^2) : ℝ :=
  weightTransportBound (fun j ↦ bf.transportRatio j x) (decayWeight i) x * E +
    stretchBound a (fun j ↦ bf.strainFreeGradient j x) (decayCoupling i E x) i +
    bf.finiteRankNonlinear i x + br.decay i x + bf.residualOperator i x

/-- The unscaled nonlinear bound `NF₁(φ₄)` of Part I (D.5) at the energy level `E`, with
`a ≥ |U_x(0)|`: `T_wg(U, φ₄) (τ₁/√2) E + a (τ₁/√2) E + |F̄_loc,1 φ₄| +
(φ₄/φ₁)(|N_{Ŵ₂,1} φ₁| + |R_loc,1 φ₁|)`. -/
def axisNonlinearBound (br : ResidualBudget) (bf : ForcingBudget) (a E : ℝ) (x : ℝ^2) : ℝ :=
  weightTransportBound (fun j ↦ bf.transportRatio j x) axisWeight x *
      (holderCoupling / √2 * E) +
    stretchBound a (fun j ↦ bf.strainFreeGradient j x) (axisCoupling E x) 0 + br.axis x +
    axisWeight x / decayWeight 0 x * (bf.finiteRankNonlinear 0 x + bf.residualOperator 0 x)

/-- **The decaying-weight links**: the tables `linearDecay`, `nonlinearDecay`, `linearAxis` and
`nonlinearAxis` of the stability conditions (D.4) and (D.6) dominate the bounds (D.2), (D.3) and
(D.5) at `E = E_*`, with `|U_x(0)| ≤ μ₆ E_* + |u_x(ε̄)(0)|` (Part I (5.112)). -/
structure DecayingWeightLinks (P : FrozenProfile) (br : ResidualBudget) (bf : ForcingBudget)
    (bs : StabilityTables) : Prop where
  /-- At every point of the quadrant the table `linearDecay` dominates the bound of the weighted bad
  term `|B_mod,i φᵢ|` at the energy level `E_*`. Part I (D.2), with (5.95) for the velocity
  remainder. The paper prints no table. -/
  linear : ∀ i, ∀ x ∈ quadrant, P.decayLinearBound bf energyThreshold i x ≤ bs.linearDecay i x
  /-- At every point of the quadrant the table `nonlinearDecay` dominates the bound of the nonlinear
  and error terms in the weight `φᵢ` at the level `E_*`, with `|U_x(0)| ≤ μ₆ E_* + |u_x(ε̄)(0)|`.
  Part I (D.3) and (5.112). The paper prints `μ₆ = 61`, Part I (C.5), and no table. -/
  nonlinear : ∀ i, ∀ x ∈ quadrant,
    decayNonlinearBound br bf (scalarScale 2 * energyThreshold + |P.poissonStrain|)
      energyThreshold i x ≤ bs.nonlinearDecay i x
  /-- At every point of the quadrant the table `linearAxis` dominates the bound of the bad term of
  the vorticity equation in the axis weight `φ₄` at the level `E_*`, without the factor `√2/τ₁` of
  (D.6). Part I (D.5), first line. The paper prints no table. -/
  axisLinear : ∀ x ∈ quadrant, P.axisLinearBound bf energyThreshold x ≤ bs.linearAxis x
  /-- At every point of the quadrant the table `nonlinearAxis` dominates the bound of the nonlinear
  and error terms of the vorticity equation in the axis weight `φ₄` at the level `E_*`, divided by
  the factor `√2/τ₁` of (D.6). Part I (D.5), second line, and (5.112). The paper prints no table. -/
  axisNonlinear : ∀ x ∈ quadrant,
    axisNonlinearBound br bf (scalarScale 2 * energyThreshold + |P.poissonStrain|)
      energyThreshold x ≤ bs.nonlinearAxis x

end Boussinesq.BoundaryBlowup
