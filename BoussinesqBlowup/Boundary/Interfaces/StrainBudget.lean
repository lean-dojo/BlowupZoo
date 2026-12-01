/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.DecayingWeightLinks

/-!
# The budgets of the strain functionals

## Motivation

The scalar inequalities contain numbers `Γ_k`, `N_k` and `N_{Ŵ₂,ode}` that are meant to bound the
forcing of the strain functionals. Which integrals must these numbers dominate? (question
`bb-assumed`)

## The idea

The scalar inequalities (D.17) and the `c_ω(ω)` inequality of Part I, Appendix D.1
(`ScalarCertificates`) contain the bounds `Γ_k` and `N_k` of the linear and nonlinear parts of
the forcing of four strain functionals, `c_ω(ω₁ χ_ode)`, `c_ω(η₁ χ_ode)`, `c_ω(η₁)` and `c_ω(ω)`,
and the bound `N_{Ŵ₂,ode}` of the finite-rank part of the last. A strain functional is an
integral against the kernel `f_*`, so its forcing is an integral of the forcing of the component
against `q f_*`, and each number has to dominate such an integral. This module states these
dominations, the integrals of Part I, Appendix D.1:

* `Γ_k ≥ (4/π) ∫ (E_* |div((c̄_l x + ū^N) q f_*)| / φ_{M,j} + q f_* (U_A bounds))`, with the
  extra terms `-ū^N_x η₁` and `-v̄^N_x ξ₁` for `η` (`strainLinearIntegrand`);
* `N_k ≥ γ_k S E_* + (4/π) ∫ (E_* |U·∇(q f_*)| / φ_{M,j} + q f_* (|F̄_loc| + |N_{Ŵ₂}| +
  |R_loc|) / φⱼ)`, and for `η` the terms `|U_x - U_x(0)| / φ_{M,2}` and `|V_x| / φ_{M,3}`
  (`strainNonlinearIntegrand`), with `γ = (μ₅₁, μ₅₂, μ₆₂, μ₅)`;
* `N_{Ŵ₂,ode} ≥ E_* (∑_{m ≠ strain} c_m |c_ω(ω̂_m(0))| + ∑_m c_m (|c_ω(J_m)| +
  ∫ |∂_t c_ω(ω̂_m) - λ̄ c_ω(ω̂_m)|) + μ₅ |c̄_ω^N + c_ω(ω̂_strain(0)) - λ̄|)`, the last term being
  the defect of the frozen strain damping `λ̄`;
* `(4/π) ∫ (1 - χ_ode) f_* / φ_{M,1} ≤ μ₅ - μ₅₁`, the pointwise part of (5.81).

Here `φ_{M,i} = max(φᵢ, μ_{g,i} φ_{g,i})` (`strainWeight`, Part I (5.65)), so that
`|W₁ᵢ| ≤ E₃ / φ_{M,i}`, and `S = μ₆ E_* + |u_x(ε̄)(0)|` bounds the strain `U_x(0)` (5.112). The
integrals are lower Lebesgue integrals, so an integrand that is not integrable cannot satisfy a
field. The integrands use the tables of a `ForcingBudget`: the velocity remainders `u_A(ω₁)`,
`u_A(ε̄₁)`, the ratios `U / x₁`, `V / x₂` and the gradient `U_x - U_x(0)`, `V_x` of the velocity
`U = u(ω + ε̄)` of the perturbation, and `N_{Ŵ₂}` and `R_loc` in the decaying weights. That these
tables bound the corresponding quantities is the input `ForcingBudget.Dominates` shared with the
weighted sup estimates.

## Main results

* `strainWeight`, `transportedKernel`, `strainCutoff`, `strainComponent`, `strainEnergyScale`:
  the weight `φ_{M,i}`, the kernel `c f_* (x·∇q) + V·∇(q f_*)`, and the cutoff, the component and
  the constant `γ_k` of each of the four functionals (definitions).
* `ForcingBudget.velocityBound`, `FrozenProfile.strainLinearIntegrand`,
  `strainNonlinearIntegrand`: the bound of the velocity remainder and the two integrands
  (definitions).
* `StrainSpec`: the linear integrands are almost everywhere measurable on the quadrant
  (definition; one field).
* `StrainBounds`: the dominations above (definition; fields `strainLinear_nonneg`,
  `strainNonlinear_nonneg`, `linear_le`, `nonlinear_le`, `cutoff_le`, `strainDefect_nonneg`,
  `finiteRank_le`).
* `StrainCertificates`: the two together, for the strain damping `λ̄` and the scalar, residual,
  space-time and forcing budgets (definition).

## Relations

The budgets `ScalarBudget`, `ResidualBudget` and `SpaceTimeBudget` are defined in
`Interfaces/Certificates.lean`, `ForcingBudget` in `Interfaces/ForcingBounds.lean`,
`ForcingBudget.remainderBound` in `Interfaces/DecayingWeightLinks.lean`.

In `Interfaces/Bundle.lean` the two parts are the fields `FiniteRankData.Spec.strainSpec` and
`NumericalBounds.strainBounds`, put together by `Certificates.strain`.
`Stability/StrainForcing.lean` proves that the integrals bound the forcing of the strain
functionals, and `Stability/ScalarComponents.lean` uses the budgets in the equations of the
scalar components of `E₄`. For 3D Euler,
`EulerBlowup/Boundary/Stability/StrainForcingEstimate.lean` and
`EulerBlowup/Boundary/Stability/ScalarBounds.lean` use them.

## What stays open

Both structures are hypotheses: no integral is computed here. The paper prints no values of
`Γ_k`, `N_k` and `N_{Ŵ₂,ode}`.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 5.6 and Appendix D.1.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set PDE
open scoped ENNReal

set_option linter.missingDocs true

/-- The weight `φ_{M,i} = max(φᵢ, μ_{g,i} φ_{g,i})` of Part I (5.65): `E₃` bounds
`|W₁ᵢ| φ_{M,i}` on the quadrant. -/
def strainWeight (i : Fin 3) (y : ℝ^2) : ℝ :=
  max (decayWeight i y) (growScale i * growWeight i y)

/-- The kernel `c f_* (x·∇q) + V·∇(q f_*)`. For a divergence-free field `V` it is the divergence
of `(c x + V) q f_*`, because `div(x f_*) = 0` (Part I (5.69)); for `q = 1` it is `V·∇f_*`. -/
def transportedKernel (c : ℝ) (V : ℝ^2 → ℝ^2) (q : ℝ^2 → ℝ) (y : ℝ^2) : ℝ :=
  c * strainKernel y * advectiveDerivative id q y +
    advectiveDerivative V (fun z ↦ q z * strainKernel z) y

/-- The weights `q` of the four strain functionals of (D.17) and the `c_ω(ω)` inequality, in the
order of `ScalarBudget`: `χ_ode`, `χ_ode`, `1`, `1`. -/
def strainCutoff : Fin 4 → ℝ^2 → ℝ :=
  ![odeCutoff, odeCutoff, 1, 1]

/-- The component of the four strain functionals: `ω₁`, `η₁`, `η₁`, `ω₁`. -/
def strainComponent : Fin 4 → Fin 2 :=
  ![0, 1, 1, 0]

/-- The constants `γ_k` with `|c_ω(W₁ⱼ q)| ≤ γ_k E₄` for the four strain functionals:
`μ₅₁`, `μ₅₂`, `μ₆₂` and `μ₅` (Part I, Appendix D.1, after the nonlinear estimates). -/
def strainEnergyScale : Fin 4 → ℚ :=
  ![scalarScale 0, scalarScale 1, scalarScale 3, vorticityStrainScale]

/-- The bound `Ū_f = (c_f E_* + C_ε̄,f) / ρ_f` of the component `f` of the velocity remainder
`U_A = u_A(ω₁) + u_A(ε̄₁)` of Part I (5.92a) on the quadrant: the weighted bound
`ForcingBudget.remainderBound` of (5.95) at the bootstrap level `E_*`, divided by the weight `ρ_f`
(`|ρ_f u_A(ω₁)_f| ≤ c_f E₃`, Part II, Lemma 2.3, and `|ρ_f u_A(ε̄₁)_f| ≤ C_ε̄,f`). -/
def ForcingBudget.velocityBound (bf : ForcingBudget) (f : VelocityComponent) (y : ℝ^2) : ℝ :=
  bf.remainderBound energyThreshold y f / f.supWeight y

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The integrand of the linear budget `Γ_k` of Part I, Appendix D.1: for `ω₁` with weight `q`,
`(4/π)(E_* |K_q| / φ_{M,1} + |q f_*| (|∂_x ω̄| Ū_u + |∂_y ω̄| Ū_v))`, and for `η₁`,
`(4/π)(E_* |K_q - ū^N_x q f_*| / φ_{M,2} + E_* |q f_* v̄^N_x| / φ_{M,3} +
|q f_*| (|∂_x θ̄_x| Ū_u + |∂_y θ̄_x| Ū_v + |θ̄_x| Ū_{ux} + |θ̄_y| Ū_{vx}))`, where
`K_q = transportedKernel c̄_l ū^N q` and `Ū_f = ForcingBudget.velocityBound` bounds the velocity
remainder. -/
def strainLinearIntegrand (bf : ForcingBudget) (k : Fin 4) (y : ℝ^2) : ℝ :=
  let q := strainCutoff k
  let E : ℝ := energyThreshold
  let K := transportedKernel P.spatialRate P.numericalVelocity q y
  let w := |q y * strainKernel y|
  let H : Set (ℝ^2) := {z | 0 ≤ z 1}
  4 / Real.pi * if strainComponent k = 0 then
      E * |K| / strainWeight 0 y +
        w * (|partialDerivWithin 0 P.vorticity H y| * bf.velocityBound .u y +
          |partialDerivWithin 1 P.vorticity H y| * bf.velocityBound .v y)
    else
      E * |K - P.numericalVelocityDeriv 0 0 y * (q y * strainKernel y)| / strainWeight 1 y +
        E * (w * |P.numericalVelocityDeriv 0 1 y|) / strainWeight 2 y +
        w * (|partialDerivWithin 0 P.state.eta H y| * bf.velocityBound .u y +
          |partialDerivWithin 1 P.state.eta H y| * bf.velocityBound .v y +
          |P.state.eta y| * bf.velocityBound .ux y + |P.state.xi y| * bf.velocityBound .vx y)

end FrozenProfile

/-- The integrand of the nonlinear budget `N_k` of Part I, Appendix D.1 (without the constant
`γ_k S E_*`): `(4/π)(E_* (r₀ |x₁ ∂₁(q f_*)| + r₁ |x₂ ∂₂(q f_*)|) / φ_{M,j} + |q f_*| (|F̄_loc,j| +
|N_{Ŵ₂,j}| + |R_loc,j|)-bounds / φⱼ)`, and for `η₁` also
`|q f_*| E_* (g₀ / φ_{M,2} + g₁ / φ_{M,3})`, with the tables `r` (`U / x₁`, `V / x₂`) and
`g` (`U_x - U_x(0)`, `V_x`) of the forcing budget and the residual bounds of
`ResidualCertificates`. For the vorticity functionals (`k = 0, 3`) the residual, finite-rank and
residual-operator tables enter divided by `φ₁`, of order `|x|^{-1/6}`, against `|f_*|`, of order
`|x|^{-2}`, so the integral is finite only for tables that decay at infinity: a table bounded
below by a positive number gives `∫^∞ r^{-5/6} dr = ∞`. The pointwise lower bound of the
residual-operator table (`NumericalBounds.residualOperator_ge`) allows decaying tables. -/
def strainNonlinearIntegrand (r : ResidualBudget) (bf : ForcingBudget) (k : Fin 4) (y : ℝ^2) :
    ℝ :=
  let q := strainCutoff k
  let j := strainComponent k
  let E : ℝ := energyThreshold
  let h : ℝ^2 → ℝ := fun z ↦ q z * strainKernel z
  let w := |q y * strainKernel y|
  4 / Real.pi * (E * (bf.transportRatio 0 y * |y 0 * ∂[0] h y| +
        bf.transportRatio 1 y * |y 1 * ∂[1] h y|) / strainWeight (Fin.castSucc j) y +
    w * ((r.decay (Fin.castSucc j) y + bf.finiteRankNonlinear (Fin.castSucc j) y +
      bf.residualOperator (Fin.castSucc j) y) / decayWeight (Fin.castSucc j) y) +
    if j = 0 then 0 else
      w * (E * bf.strainFreeGradient 0 y / strainWeight 1 y +
        E * bf.strainFreeGradient 1 y / strainWeight 2 y))


/-- **The measurability of the strain integrands**: the integrands of the linear strain budgets,
built from the forcing tables, are almost everywhere measurable on the quadrant. A property of the
chosen tables, not an inequality. -/
structure StrainSpec (P : FrozenProfile) (bf : ForcingBudget) : Prop where
  /-- The integrands of the four linear strain budgets, clipped at zero, are almost everywhere
  measurable on the quadrant, so that the linear and nonlinear integrals can be added. The papers do
  not state it; it is needed because the forcing tables are arbitrary functions. -/
  linear_aemeasurable : ∀ k, AEMeasurable (fun y ↦ ENNReal.ofReal
    (P.strainLinearIntegrand bf k y)) (volume.restrict quadrant)

/-- **The bounds of the strain functionals**, Part I (D.17) and (5.81): the budgets of the linear
and nonlinear parts of the four strain equations dominate the integrals and the pointwise part that
they bound. -/
structure StrainBounds (P : FrozenProfile) (D : FiniteRankData) (strainDamping : ℝ)
    (b : ScalarBudget) (r : ResidualBudget) (st : SpaceTimeBudget D) (bf : ForcingBudget) :
    Prop where
  /-- The four linear budgets `Γ_k` are nonnegative. They are the numbers of Part I (D.17) and of
  the condition for `c_ω(ω)` after it. The paper prints no values. -/
  strainLinear_nonneg : ∀ k, 0 ≤ b.strainLinear k
  /-- The four nonlinear budgets `N_k` are nonnegative. They are the numbers of Part I (D.17) and of
  the condition for `c_ω(ω)` after it. The paper prints no values. -/
  strainNonlinear_nonneg : ∀ k, 0 ≤ b.strainNonlinear k
  /-- For each of the four strain functionals the budget `Γ_k` bounds the linear forcing at the
  level `E_*`: `4/π` times the integral over the quadrant of the divergence term against
  `E_*/φ_{M,j}` and of the terms with the velocity remainder against `q f_*`. Part I,
  Appendix D.1.3, the linear estimates before (D.17). The paper prints no values. -/
  linear_le : ∀ k, ∫⁻ y in quadrant, ENNReal.ofReal (P.strainLinearIntegrand bf k y) ≤
    ENNReal.ofReal (b.strainLinear k)
  /-- For each of the four strain functionals the budget `N_k` bounds the nonlinear forcing at the
  level `E_*`: `γ_k (μ₆ E_* + |u_x(ε̄)(0)|) E_*` plus `4/π` times the integral over the quadrant of
  the transport of `q f_*` by `U` and of the tables of the local residual, of `N_{Ŵ₂}` and of
  `R_loc`. Part I, Appendix D.1.3, the nonlinear estimates before (D.17), with (5.112). The paper
  prints `γ = (μ₅₁, μ₅₂)` for `q = χ_ode` and `(μ₅, μ₆₂)` for `q = 1`, with `μ₅₁ = 61`, `μ₅₂ = 15`,
  `μ₅ = 76`, `μ₆₂ = 35.88`, Part I (C.5). -/
  nonlinear_le : ∀ k, ENNReal.ofReal (strainEnergyScale k *
      (scalarScale 2 * energyThreshold + |P.poissonStrain|) * energyThreshold) +
      ∫⁻ y in quadrant, ENNReal.ofReal (strainNonlinearIntegrand r bf k y) ≤
    ENNReal.ofReal (b.strainNonlinear k)
  /-- The part of `c_ω(ω₁)` near the origin, where `1 - χ_ode` does not vanish, is bounded pointwise
  through `|ω₁| ≤ E₃/φ_{M,1}`: `(4/π) ∫ (1 - χ_ode) f_* / φ_{M,1} ≤ μ₅ - μ₅₁`. With
  `|c_ω(ω₁ χ_ode)| ≤ μ₅₁ E₄` this gives `|c_ω(ω₁)| ≤ μ₅ E₄`, Part I (5.70) and (5.81). The paper
  prints `μ₅ = 76` and `μ₅₁ = 61`, Part I (C.5), so the right side is `15`; it does not print the
  value of the integral. -/
  cutoff_le : ∫⁻ y in quadrant, ENNReal.ofReal
      (4 / Real.pi * ((1 - odeCutoff y) * strainKernel y) / strainWeight 0 y) ≤
    ENNReal.ofReal (vorticityStrainScale - scalarScale 0)
  /-- The budgets of the time integrals `∫ |∂_t c_ω(ω̂_m) - λ̄ c_ω(ω̂_m)| dt` of the modes are
  nonnegative. They enter the bound of `N_{Ŵ₂,ode}`, Part I, Appendix D.1.3. The paper prints no
  values. -/
  strainDefect_nonneg : ∀ m, 0 ≤ st.strainDefect m
  /-- The budget `N_{Ŵ₂,ode}` of the inequality for `c_ω(ω)` is at least `E_*` times the sum over
  the modes of the coefficient bounds `c_m` times the strain budgets of the mode: the initial value
  `|c_ω(ω̂_m(0))|` (all modes but the strain mode), the stopping jump and the time integral of
  `|∂_t c_ω(ω̂_m) - λ̄ c_ω(ω̂_m)|`; plus `μ₅ E_* |c̄_ω^N + c_ω(ω̂_strain(0)) - λ̄|` for the
  difference between the damping `λ̄` of the budget and the rate of the strain mode. Part I,
  Appendix D.1.3, the bound of `N_{Ŵ₂,ode}`, with `|aᵢ| ≤ cᵢ E_*`, (5.88). The paper prints
  `μ₅ = 76`, Part I (5.81), and `c_ω(F̂_{1,1}(0)) ≈ -2.5`, Section 5.6.2. -/
  finiteRank_le : energyThreshold * (∑ m ∈ Finset.univ.erase (.inl none),
      st.coefficient m * st.strainInitial m +
    ∑ m, st.coefficient m * (st.strainJump m + st.strainDefect m) +
    vorticityStrainScale * |P.numericalVorticityRate +
      strainAtOrigin (D.solution (.inl none) 0).omega - strainDamping|) ≤
    b.strainFiniteRank

/-- The closed inequalities of the strain budgets for the profile `P`, the finite-rank data `D`,
the strain damping `λ̄`, the scalar budgets `b`, the residual budgets `r`, the space-time budgets
`st` and the forcing budget `bf`: the integrals of Part I, Appendix D.1 are bounded by
`Γ_k = b.strainLinear k`, `N_k = b.strainNonlinear k` and `N_{Ŵ₂,ode} = b.strainFiniteRank`, with
the strain bound `S = μ₆ E_* + |u_x(ε̄)(0)|`, and the pointwise part of (5.81) is at most
`μ₅ - μ₅₁`. The coefficient budgets `c_m` that `N_{Ŵ₂,ode}` uses are nonnegative in the bundle by
`NumericalBounds.coefficient_ge`. -/
structure StrainCertificates (P : FrozenProfile) (D : FiniteRankData) (strainDamping : ℝ)
    (b : ScalarBudget) (r : ResidualBudget) (st : SpaceTimeBudget D) (bf : ForcingBudget) :
    Prop
    extends StrainSpec P bf, StrainBounds P D strainDamping b r st bf

end Boussinesq.BoundaryBlowup
