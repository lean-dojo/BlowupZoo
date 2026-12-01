/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Certificates

/-!
# Pointwise envelopes of the forcing of the modified system

## Motivation

The links between the tables and the operators are stated with bound formulas. From which
pieces are these formulas built, and which tables of the forcing do they take? (question
`bb-assumed`)

## The idea

The weighted sup estimates of Chen and Hou, Part I, Sections 5.3, 5.5 and 5.9 and Appendix D.1
bound the forcing of the modified system (5.103) at each point of the quadrant by formulas in the
profile, the weights and a few tables. The formulas of this module are shared by the decaying
weights `φᵢ` ((D.2)-(D.3)), the axis weight `φ₄` ((D.5)) and the growing weights `φ_{g,i}`
((D.7)-(D.9)); only the weight `ρ` and the bounds `X j ≥ |W₁ⱼ(x)| ρ(x)` change.

* `FrozenProfile.badTermBound ρ X K i x`: the bound of the modified bad term `|B_mod,i| ρ` of
  (5.102), given numbers `X j ≥ |W₁ⱼ(x)| ρ(x)` and `K f ≥ |ρ_f U_{A,f}(x)|` (`ρ_f` is `ρ₁₀` for
  `u, v` and `ψ₁` for the gradient): the coupling term, the transport term
  `(ρ/ρ₁₀)(K_u |∂ₓW̄ᵢ| + K_v |∂ᵧW̄ᵢ|)` (the `𝓣(U_A, ·)` of (D.1)) and, for `η` and `ξ`, the
  stretching term `(ρ/ψ₁)(K_{u_x} |θ̄ₓ| + K_{v_x} |θ̄ᵧ|)` or
  `(ρ/ψ₁)(K_{u_y} |θ̄ₓ| + K_{u_x} |θ̄ᵧ|)`: the structure of (5.24), (D.2) and (D.7).
* `stretchBound a k X i`: the bound of `|N_{W₁,i}| ρ` for the nonlinearity (5.107), for
  `a ≥ |U_x(0)|` and `k ≥ (|U_x - U_x(0)|, |V_x|, |U_y|)`.
* `weightTransportBound r ρ x = r₀ |x₁ ∂₁ρ/ρ| + r₁ |x₂ ∂₂ρ/ρ|`: the coefficient `𝓣_wg(U, ρ)` of
  (5.115) for `r ≥ (|U/x₁|, |V/x₂|)`.
* `VelocityApproximation.IsRemainderBound A c`: the table `c` bounds the velocity remainder
  `|ρ_f u_A(ω₁)_f|` by `c_f E` whenever `E₃(W₁) ≤ E`. Part I (5.60)-(5.61) obtains such a table
  from the velocity bounds of Part II, Lemma 2.3 (`VelocityCertificates.isRemainderBound`).
* `FrozenProfile.IsNonlocalBound P A U`: the table `U` bounds the nonlocal part
  `|B_op(u_A(ω₁), W̄)ᵢ| φᵢ` of the decaying-weight bad term by `Uᵢ E` whenever `E₃(W₁) ≤ E`. In
  this part the remainder of `ω₁` enters through one linear functional of `ω₁` per component, for
  `ξ` the functional `φ₃ (-u_A ∂ₓθ̄ᵧ - v_A ∂ᵧθ̄ᵧ - u_{y,A} θ̄ₓ + u_{x,A} θ̄ᵧ)`, and a bound of that
  functional can be smaller than the sum of the bounds of its terms that `badTermBound` takes.
  That sum is one such table (`VelocityApproximation.IsRemainderBound.isNonlocalBound`).
* `ForcingBudget`: the tables of the velocity remainder and of the pieces of the forcing that are
  not linear in `W₁`.

## Main results

* `FrozenProfile.badTermBound`, `stretchBound`, `weightTransportBound`: the three bound formulas
  (definitions).
* `VelocityApproximation.IsRemainderBound`, `FrozenProfile.IsNonlocalBound`: the two properties
  of a coefficient table, stated for all states `W₁` with `E₃(W₁) ≤ E` whose vorticity is odd in
  `x₁` and has a half-plane stream function (definitions).
* `ForcingBudget`: the tables `vorticityVelocity`, `vorticityNonlocal`, `poissonVelocity`,
  `transportRatio`, `strainFreeGradient`, `finiteRankNonlinear`, `residualOperator` (definition).
* `ForcingBudget.Nonneg`: the tables are nonnegative on the quadrant (definition).

## Relations

The velocity remainder `VelocityApproximation.remainder` and `IsHalfPlaneStream` are defined in
`Interfaces/Velocity.lean`, the weights `VelocityComponent.supWeight` in
`Interfaces/Certificates.lean`, the energy `energy₃` in `Interfaces/Energy.lean`.

`Interfaces/DecayingWeightLinks.lean`, `Interfaces/GrowingWeightLinks.lean` and
`Interfaces/StrainBudget.lean` build the bounds of the links from these formulas. In
`Interfaces/Bundle.lean` the forcing budget is `Budgets.forcing`, and `IsRemainderBound`,
`IsNonlocalBound` and `Nonneg` for its tables are the fields `VelocityEstimates.velocityRemainder`,
`VelocityEstimates.nonlocalBound` and `NumericalBounds.forcing_nonneg`.
`Stability/RemainderTables.lean` derives the two properties from Part II, Lemma 2.3 for the tables
that the lemma gives. `Stability/WeightedForcing.lean` proves that the formulas bound the forcing
of the modified system; `Stability/DecayingWeights.lean` and `Stability/GrowingWeights.lean` use
them for the components of the energy.

## What stays open

This module has definitions only. No table is given, and the two properties of the tables are
hypotheses of the bundle.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.19)-(5.24), (5.60)-(5.62),
  (5.95), (5.102)-(5.115) and Appendix D.1, (D.1)-(D.9).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE (partialDerivWithin)

set_option linter.missingDocs true

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The bound of `|B_mod,i| ρ` for the modified bad terms of Part I (5.102), in the weight `ρ`, at
the point `x`, from bounds `X j` of `|W₁ⱼ(x)| ρ(x)` and `K f` of `|ρ_f(x) U_{A,f}(x)|`:
the coupling `(X₂, |v̄^N_x| X₃, |ū^N_y| X₂)ᵢ`, the transport
`(ρ/ρ₁₀)(K_u |∂ₓW̄ᵢ| + K_v |∂ᵧW̄ᵢ|)` and the stretching
`(0, K_{u_x} |θ̄ₓ| + K_{v_x} |θ̄ᵧ|, K_{u_y} |θ̄ₓ| + K_{u_x} |θ̄ᵧ|)ᵢ ρ/ψ₁`, with
`W̄ = (ω̄, θ̄ₓ, θ̄ᵧ)`. This is the bound of (5.24), (D.2) and (D.7). -/
def badTermBound (ρ : ℝ^2 → ℝ) (X : Fin 3 → ℝ) (K : VelocityComponent → ℝ) (i : Fin 3)
    (x : ℝ^2) : ℝ :=
  ![X 1, |P.numericalVelocityDeriv 0 1 x| * X 2, |P.numericalVelocityDeriv 1 0 x| * X 1] i +
    ρ x / velocityWeight x *
      (K .u * |partialDerivWithin 0 (P.state.component i) {y | 0 ≤ y 1} x| +
        K .v * |partialDerivWithin 1 (P.state.component i) {y | 0 ≤ y 1} x|) +
    ρ x / holderWeight 0 x *
      ![0, K .ux * |P.state.eta x| + K .vx * |P.state.xi x|,
        K .uy * |P.state.eta x| + K .ux * |P.state.xi x|] i

end FrozenProfile

/-- The bound of `|N_{W₁,i}| ρ` for the nonlinear terms
`N_{W₁} = (U_x(0) ω₁, U_x(0) η₁ - Ũ_x η₁ - V_x ξ₁, 3 U_x(0) ξ₁ - U_y η₁ + Ũ_x ξ₁)` of Part I
(5.107), from `a ≥ |U_x(0)|`, `k ≥ (|Ũ_x|, |V_x|, |U_y|)` with `Ũ_x = U_x - U_x(0)`, and
`X j ≥ |W₁ⱼ| ρ`. -/
def stretchBound (a : ℝ) (k X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a * X 0, (a + k 0) * X 1 + k 1 * X 2, k 2 * X 1 + (3 * a + k 0) * X 2]

/-- The coefficient `𝓣_wg(U, ρ)(x) = |U/x₁| |x₁ ∂₁ρ/ρ| + |V/x₂| |x₂ ∂₂ρ/ρ|` of Part I (5.115), with
`r ≥ (|U/x₁|, |V/x₂|)`: it bounds the transport `ρ⁻¹ U·∇ρ` of the weight by the perturbation
velocity. -/
def weightTransportBound (r : Fin 2 → ℝ) (ρ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  r 0 * |x 0 * (∂[(0 : Fin 2)] ρ) x / ρ x| + r 1 * |x 1 * (∂[(1 : Fin 2)] ρ) x / ρ x|

/-- `c` bounds the velocity remainder of the vorticity under `E₃ ≤ E`, Part I (5.60)-(5.61): for
every state `W₁` whose vorticity is odd in `x₁` and has the half-plane stream function `ψ₁`,
`E₃(W₁) ≤ E` gives `|ρ_f u_A(ω₁)_f(x)| ≤ c_f(x) E` on the quadrant. A table that bounds the
remainder under `E₁ ≤ E` (the decaying-weight estimate (5.27)) also satisfies this. -/
def VelocityApproximation.IsRemainderBound (A : VelocityApproximation)
    (c : VelocityComponent → ℝ^2 → ℝ) : Prop :=
  ∀ (W₁ : PerturbationState) (ψ₁ : ℝ^2 → ℝ) (E : ℝ), 0 ≤ E →
    IsTangentiallyOdd W₁.omega → IsHalfPlaneStream W₁.omega ψ₁ →
    energy₃ W₁ ≤ ENNReal.ofReal E → ∀ x ∈ quadrant, ∀ f : VelocityComponent,
      |f.supWeight x * A.remainder W₁.omega ψ₁ f x| ≤ c f x * E

/-- `U` bounds the nonlocal part of the decaying-weight bad terms of the vorticity under `E₃ ≤ E`:
for every state `W₁` whose vorticity is odd in `x₁` and has the half-plane stream function `ψ₁`,
`E₃(W₁) ≤ E` gives `|B_op(u_A(ω₁), W̄)ᵢ(x)| φᵢ(x) ≤ Uᵢ(x) E` on the quadrant, where
`B_op(u_A(ω₁), W̄) = velocityTerm (A.remainder ω₁ ψ₁) 0 P.state` is the action of the velocity
remainder of `ω₁` on the profile `W̄ = (ω̄, θ̄ₓ, θ̄ᵧ)` in the bad terms (5.102): the transport
`-u_A ∂ₓW̄ᵢ - v_A ∂ᵧW̄ᵢ`, with the derivatives within the closed upper half-plane, plus for `η`
the stretching `-u_{x,A} θ̄ₓ - v_{x,A} θ̄ᵧ` and for `ξ` the stretching `-u_{y,A} θ̄ₓ + u_{x,A} θ̄ᵧ`.
Each of `u_A, v_A, u_{x,A}, u_{y,A}, v_{x,A}` is the remainder of its own approximation. The
velocity remainder of the Poisson error is not part of it. -/
def FrozenProfile.IsNonlocalBound (P : FrozenProfile) (A : VelocityApproximation)
    (U : Fin 3 → ℝ^2 → ℝ) : Prop :=
  ∀ (W₁ : PerturbationState) (ψ₁ : ℝ^2 → ℝ) (E : ℝ), 0 ≤ E →
    IsTangentiallyOdd W₁.omega → IsHalfPlaneStream W₁.omega ψ₁ →
    energy₃ W₁ ≤ ENNReal.ofReal E → ∀ x ∈ quadrant, ∀ i : Fin 3,
      |(velocityTerm (A.remainder W₁.omega ψ₁) 0 P.state).component i x| * decayWeight i x ≤
        U i x * E

/-- The tables of the forcing of the modified system (5.103), as functions on the quadrant. They
bound: the coefficient of `E` in `|ρ_f u_A(ω₁)_f|` under `E₃ ≤ E` (Part I (5.61)), and in the
nonlocal part `|B_op(u_A(ω₁), W̄)ᵢ| φᵢ` of the decaying-weight bad terms; under the
bootstrap assumption `E₄ < E_*`, the velocity remainder `|ρ_f u_A(ε̄₁)_f|` of the Poisson error (the
coefficient `C_ε̄` of (5.95)); the ratios `|U/x₁|`, `|V/x₂|` of the combined velocity
`U = u(ω + ε̄)` (5.114); its gradient without the affine part, `(|U_x - U_x(0)|, |V_x|, |U_y|)`
(5.107); and with the decaying weights, the finite-rank nonlinearity `|N_{Ŵ₂,i} φᵢ|` (5.109) and
the local residual operator `|R_loc,i φᵢ|` (5.101). -/
structure ForcingBudget where
  /-- Coefficients of `E` in the bounds of `|ρ_f u_A(ω₁)_f|` under `E₃ ≤ E`. -/
  vorticityVelocity : VelocityComponent → ℝ^2 → ℝ
  /-- Coefficients of `E` in the bounds of `|B_op(u_A(ω₁), W̄)ᵢ| φᵢ` under `E₃ ≤ E`. -/
  vorticityNonlocal : Fin 3 → ℝ^2 → ℝ
  /-- Bounds of `|ρ_f u_A(ε̄₁)_f|`. -/
  poissonVelocity : VelocityComponent → ℝ^2 → ℝ
  /-- Bounds of `|U/x₁|` and `|V/x₂|`. -/
  transportRatio : Fin 2 → ℝ^2 → ℝ
  /-- Bounds of `|U_x - U_x(0)|`, `|V_x|` and `|U_y|`. -/
  strainFreeGradient : Fin 3 → ℝ^2 → ℝ
  /-- Bounds of `|N_{Ŵ₂,i} φᵢ|`. -/
  finiteRankNonlinear : Fin 3 → ℝ^2 → ℝ
  /-- Bounds of `|R_loc,i φᵢ|`, pointwise: the links multiply them by weight ratios that are
  unbounded on the quadrant (`NumericalBounds.residualOperator_ge`). -/
  residualOperator : Fin 3 → ℝ^2 → ℝ

/-- The tables of a forcing budget are nonnegative on the quadrant. -/
def ForcingBudget.Nonneg (bf : ForcingBudget) : Prop :=
  ∀ x ∈ quadrant, (∀ f, 0 ≤ bf.vorticityVelocity f x) ∧ (∀ f, 0 ≤ bf.poissonVelocity f x) ∧
    (∀ j, 0 ≤ bf.transportRatio j x) ∧ (∀ j, 0 ≤ bf.strainFreeGradient j x) ∧
    (∀ i, 0 ≤ bf.finiteRankNonlinear i x ∧ 0 ≤ bf.residualOperator i x) ∧
    ∀ i, 0 ≤ bf.vorticityNonlocal i x

end Boussinesq.BoundaryBlowup
