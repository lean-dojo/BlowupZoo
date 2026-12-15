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
bound the forcing of the modified system (5.104) at each point of the quadrant by formulas in the
profile, the weights and a few tables. The formulas of this module are shared by the decaying
weights `φᵢ` ((D.2)-(D.3)), the axis weight `φ₄` ((D.5)) and the growing weights `φ_{g,i}`
((D.7)-(D.9)); only the weight `ρ` and the bounds `X j ≥ |W₁ⱼ(x)| ρ(x)` change.

* `FrozenProfile.badTermBound ρ X K i x`: the bound of the modified bad term `|B_mod,i| ρ` of
  (5.103), given numbers `X j ≥ |W₁ⱼ(x)| ρ(x)` and `K f ≥ |ρ_f U_{A,f}(x)|` (`ρ_f` is `ρ₁₀` for
  `u, v` and `ψ₁` for the gradient): the coupling term, the transport term
  `(ρ/ρ₁₀)(K_u |∂ₓW̄ᵢ| + K_v |∂ᵧW̄ᵢ|)` (the `𝓣(U_A, ·)` of (D.1)) and, for `η` and `ξ`, the
  stretching term `(ρ/ψ₁)(K_{u_x} |θ̄ₓ| + K_{v_x} |θ̄ᵧ|)` or
  `(ρ/ψ₁)(K_{u_y} |θ̄ₓ| + K_{u_x} |θ̄ᵧ|)`: the structure of (5.24), (D.2) and (D.7).
* `stretchBound a k X i`: the bound of `|N_{W₁,i}| ρ` for the nonlinearity (5.108), for
  `a ≥ |U_x(0)|` and `k ≥ (|U_x - U_x(0)|, |V_x|, |U_y|)`.
* `weightTransportBound r ρ x = r₀ |x₁ ∂₁ρ/ρ| + r₁ |x₂ ∂₂ρ/ρ|`: the coefficient `𝓣_wg(U, ρ)` of
  (5.116) for `r ≥ (|U/x₁|, |V/x₂|)`.
* `VelocityApproximation.IsRemainderBound A c`: the table `c` bounds the velocity remainder
  `|ρ_f u_A(ω₁)_f|` by `c_f E` whenever `E₃(W₁) ≤ E`. Part I (5.60)-(5.61) obtains such a table
  from the velocity bounds of Part II, Lemma 2.3: the coefficient `remainderCoefficient`
  (`VelocityCertificates.isRemainderBound`).
* `ForcingBudget`: the tables of the velocity remainder and of the pieces of the forcing that are
  not linear in `W₁`.

## Main results

* `FrozenProfile.badTermBound`, `stretchBound`, `weightTransportBound`: the three bound formulas
  (definitions).
* `VelocityApproximation.IsRemainderBound`: the property of a coefficient table, stated for all
  states `W₁` with `E₃(W₁) ≤ E` whose vorticity is odd in `x₁` and has a half-plane stream
  function (definition).
* `remainderCoefficient`: the coefficient table of (5.61) from the tables of Lemma 2.3
  (definition).
* `ForcingBudget`: the tables `vorticityVelocity`, `poissonVelocity`, `transportRatio`,
  `strainFreeRatio`, `strainFreeGradient`, `finiteRankNonlinear`, `residualOperator`
  (definition).
* `ForcingBudget.Nonneg`: the tables but `strainFreeRatio` are nonnegative on the quadrant
  (definition).

## Relations

The velocity remainder `VelocityApproximation.remainder` and `IsHalfPlaneStream` are defined in
`Interfaces/Velocity.lean`, the weights `VelocityComponent.supWeight` in
`Interfaces/Certificates.lean`, the energy `energy₃` in `Interfaces/Energy.lean`.

`Interfaces/DecayingWeightLinks.lean`, `Interfaces/GrowingWeightLinks.lean` and
`Interfaces/StrainBudget.lean` build the bounds of the links from these formulas. In
`Interfaces/Bundle.lean` the forcing budget is `Budgets.forcing`; its perturbation entry is at
least the physical price constructed in `Interfaces/PhysicalRemainderPrice.lean`. Its tables are
nonnegative by `Certificates.forcing_nonneg`, using this price, `forcingTables_nonneg` and, for
`transportRatio`, its lower bound `NonlinearTableCertificates.transportRatio_ge`; the sign of
`strainFreeRatio` is `Certificates.strainFreeRatio_nonneg` in `Stability/BudgetNonneg.lean`, from
its lower bound `NonlinearTableCertificates.strainFreeRatio_ge`.
`Stability/RemainderTables.lean` proves that `remainderCoefficient` bounds the remainder, from
Part II, Lemma 2.3, so `IsRemainderBound` holds for the table of the bundle
(`Certificates.velocityRemainder`). `Stability/WeightedForcing.lean` proves that the formulas
bound the forcing of the modified system; `Stability/DecayingWeights.lean` and
`Stability/GrowingWeights.lean` use them for the components of the energy.

## What stays open

This module has definitions only. No table is given.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (5.19)-(5.24), (5.59)-(5.62),
  (5.96), (5.103)-(5.116) and Appendix D.1, (D.1)-(D.9).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE (partialDerivWithin)

set_option linter.missingDocs true

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The bound of `|B_mod,i| ρ` for the modified bad terms of Part I (5.103), in the weight `ρ`, at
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
(5.108), from `a ≥ |U_x(0)|`, `k ≥ (|Ũ_x|, |V_x|, |U_y|)` with `Ũ_x = U_x - U_x(0)`, and
`X j ≥ |W₁ⱼ| ρ`. -/
def stretchBound (a : ℝ) (k X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a * X 0, (a + k 0) * X 1 + k 1 * X 2, k 2 * X 1 + (3 * a + k 0) * X 2]

/-- The coefficient `𝓣_wg(U, ρ)(x) = |U/x₁| |x₁ ∂₁ρ/ρ| + |V/x₂| |x₂ ∂₂ρ/ρ|` of Part I (5.116), with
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

/-- `U` bounds the action of the velocity remainder on the profile in the decaying weights,
at every nonnegative energy level and every point of the quadrant. -/
def FrozenProfile.IsNonlocalBound (P : FrozenProfile) (A : VelocityApproximation)
    (U : Fin 3 → ℝ^2 → ℝ) : Prop :=
  ∀ (W₁ : PerturbationState) (ψ₁ : ℝ^2 → ℝ) (E : ℝ), 0 ≤ E →
    IsTangentiallyOdd W₁.omega → IsHalfPlaneStream W₁.omega ψ₁ →
    energy₃ W₁ ≤ ENNReal.ofReal E → ∀ x ∈ quadrant, ∀ i : Fin 3,
      |(velocityTerm (A.remainder W₁.omega ψ₁) 0 P.state).component i x| * decayWeight i x ≤
        U i x * E

/-- The coefficient of `E` in the bound of `|ρ_f u_A(ω₁)_f(x)|` under `E₃(W₁) ≤ E` that Part II,
Lemma 2.3 gives, Part I (5.60)-(5.61): the smaller of the decaying-weight table `C_{f,∞}(x, φ₁)`
(its control is at most `E`) and the growing-weight table `C_{f,∞}(x, φ_{g,1})` divided by
`μ_{g,1}` (its control is at most `E/μ_{g,1}`), each replaced by its positive part. Since the
tables of Lemma 2.3 combine the norms of the control into one coefficient, the division by
`μ_{g,1}` also applies to the Hölder part, which (5.61) keeps apart. -/
def remainderCoefficient {A : VelocityApproximation} (b : VelocityBudget A)
    (f : VelocityComponent) (x : ℝ^2) : ℝ :=
  min (max (b.sup f 0 x) 0) (max (b.sup f 1 x) 0 / growScale 0)

/-- The tables of the forcing of the modified system (5.104), as functions on the quadrant. They
bound: the coefficient of `E` in `|ρ_f u_A(ω₁)_f|` under `E₃ ≤ E` (Part I (5.61)); under the
bootstrap assumption `E₄ < E_*`, the velocity remainder `|ρ_f u_A(ε̄₁)_f|` of the Poisson error (the
coefficient `C_ε̄` of (5.96)); the ratios `|U/x₁|`, `|V/x₂|` of the combined velocity
`U = u(ω + ε̄)` (5.115), and the same ratios `|Ũ/x₁|`, `|Ṽ/x₂|` of its strain-free part
`Ũ = U - U_x(0) x₁`, `Ṽ = V + U_x(0) x₂` (Part I, Appendix D.1.3); its gradient without the
affine part, `(|U_x - U_x(0)|, |V_x|, |U_y|)`
(5.108); and with the decaying weights, the finite-rank nonlinearity `|N_{Ŵ₂,i} φᵢ|` (5.110) and
the local residual operator `|R_loc,i φᵢ|` (5.102). -/
structure ForcingBudget where
  /-- Coefficients of `E` in the bounds of `|ρ_f u_A(ω₁)_f|` under `E₃ ≤ E`. -/
  vorticityVelocity : VelocityComponent → ℝ^2 → ℝ
  /-- Bounds of `|ρ_f u_A(ε̄₁)_f|`. -/
  poissonVelocity : VelocityComponent → ℝ^2 → ℝ
  /-- Bounds of `|U/x₁|` and `|V/x₂|`. -/
  transportRatio : Fin 2 → ℝ^2 → ℝ
  /-- Bounds of `|Ũ/x₁|` and `|Ṽ/x₂|`, with `Ũ = U - U_x(0) x₁` and `Ṽ = V + U_x(0) x₂`. -/
  strainFreeRatio : Fin 2 → ℝ^2 → ℝ
  /-- Bounds of `|U_x - U_x(0)|`, `|V_x|` and `|U_y|`. -/
  strainFreeGradient : Fin 3 → ℝ^2 → ℝ
  /-- Bounds of `|N_{Ŵ₂,i} φᵢ|`. -/
  finiteRankNonlinear : Fin 3 → ℝ^2 → ℝ
  /-- Bounds of `|R_loc,i φᵢ|`, pointwise: the links multiply them by weight ratios that are
  unbounded on the quadrant (`Certificates.residualOperator_ge`). -/
  residualOperator : Fin 3 → ℝ^2 → ℝ

/-- The tables of a forcing budget are nonnegative on the quadrant, all but `strainFreeRatio`,
whose sign `Certificates.strainFreeRatio_nonneg` proves from its lower bound. -/
def ForcingBudget.Nonneg (bf : ForcingBudget) : Prop :=
  ∀ x ∈ quadrant, (∀ f, 0 ≤ bf.vorticityVelocity f x) ∧ (∀ f, 0 ≤ bf.poissonVelocity f x) ∧
    (∀ j, 0 ≤ bf.transportRatio j x) ∧ (∀ j, 0 ≤ bf.strainFreeGradient j x) ∧
    ∀ i, 0 ≤ bf.finiteRankNonlinear i x ∧ 0 ≤ bf.residualOperator i x

end Boussinesq.BoundaryBlowup
