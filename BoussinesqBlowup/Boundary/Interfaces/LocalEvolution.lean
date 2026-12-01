/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Certificates
public import PDE.Analysis.Evolution.FiniteRankResponse.Separated

/-!
# The local residuals of the approximate space-time solutions

## Motivation

The approximate solutions of the modes do not solve the linearized equation: they leave a
residual. Which residual enters the energy estimate, and what is assumed about its size and its
regularity? (question `bb-assumed`)

## The idea

Chen and Hou compute the approximate solutions `F̂_m` of the modes with the numerical profile
velocity `ū^N = ∇^⊥φ̄^N`, so the residual that their computer-assisted estimates bound is the
residual of the numerical operator, not of the exact one: Part II (3.35)-(3.40) splits
`(∂_t - 𝓛) = (∂_t - 𝓛^N) - 𝓛^ε̄ - 𝓛^ε̂` and bounds the local part `𝓡_num` (Part I (5.85),
(5.86)), while the profile Poisson error `ε̄ = ω̄ + Δφ̄^N` enters through `𝓛^ε̄ G = B_op(u(ε̄), G)`
and is moved into the modified nonlinearity (Part I (5.99), (5.101)). In this formalization the
operator acts on each mode with its exact half-plane stream (`SpaceTimeSpec.stream`), so the
Poisson error of a numerical stream of a mode does not appear in it.

`localEvolutionResidual F Ψ t` is the local residual operator of Part I (5.101) for one
space-time field: `𝓡 + B_op(u(ε̄), F) - D²B_op(u(ε̄), F)(0) f_χ` with `𝓡 = (∂_t - 𝓛) F`. It is
the time density of the contribution of a mode to `R_loc`. Part II's `𝓡_num` also contains the
atoms of the initial mismatch at `t = 0` and of the stop at `t = T`, which the formalization
keeps as separate terms, and it removes the jets with the cutoffs `χ_{·2}` instead of `f_χ`, so
the two densities differ by `D²B_op(u(ε̄), F)(0)(f_χ - χ_{·2})`, the term that (5.101) keeps
separately.

The hypotheses are of two kinds. The structural part says that the residual of a mode is, near
each point, a finite sum of spatial fields with coefficients in time, and that the initial
mismatch and the stopping jump are `C²`: this makes the derivatives and the exchange of
derivatives with time integrals meaningful. The bounds are the time integrals of the residual in
the three norms of the energy, the time integrals of its derivatives up to order two at each
point of the quadrant, and the derivatives of the initial mismatch and of the jump.

## Main results

* `FrozenProfile.localEvolutionResidual`: the local residual of a space-time field (definition).
* `LocalEvolutionBudget`: the budgets `residual` and the tables `derivative`,
  `initialDerivative`, `jumpDerivative` (definition).
* `LocalEvolutionSpec`: the structural hypotheses (definition; fields `separated`,
  `contDiffAt_initial`, `contDiffAt_jump`).
* `LocalEvolutionBounds`: the bounds of Part I (5.86) and Part II, Section 3.6 (definition;
  fields `residual_le`, `derivative_le`, `initialDerivative_le`, `jumpDerivative_le`).
* `LocalEvolutionCertificates`: the two together (definition).

## Relations

`FrozenProfile.localResidualOperator` is defined in `Interfaces/LocalResidual.lean`,
`FrozenProfile.evolutionResidual` and `FiniteRankData.solution` in `Interfaces/FiniteRank.lean`,
`FiniteRankData.solutionStream`, `FiniteRankData.jump` and `modeNorm` in
`Interfaces/Certificates.lean`. The notion `PDE.Analysis.Evolution.IsSeparatedAt` is of PDEAtlas.

In `Interfaces/Bundle.lean` the two parts are the fields `FiniteRankData.Spec.localEvolutionSpec`
and `NumericalBounds.localEvolutionBounds`, put together by `Certificates.localEvolution`.
`FiniteRank/LocalResidualOperator.lean` bounds `R_loc` and its derivatives by these budgets
(Part I (5.89)), and `FiniteRank/CoefficientBounds.lean` and
`Stability/FiniteRankStability.lean` use the tables.

## What stays open

Both structures are hypotheses: no field is proved here for finite-rank data. The paper prints
no budget for a single mode.

## References

Chen and Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with
smooth data I: Analysis*, arXiv:2210.07191v4, (5.84)-(5.87), (5.101); *II: Rigorous Numerics*,
arXiv:2305.05660v3, (3.35)-(3.40).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set PDE
open PDE (advectiveDerivativeWithin partialDerivWithin)
open scoped ENNReal

set_option linter.missingDocs true

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The local evolution residual of a space-time field `F` with stream functions `Ψ`:
`R_loc = 𝓡 + B_op(u(ε̄), F) - D²B_op(u(ε̄), F)(0) f_χ` of Part I (5.101) for the single field, with
`𝓡 = (∂_t - 𝓛) F` its evolution residual. -/
def localEvolutionResidual (F : ℝ → PerturbationState) (Ψ : ℝ → ℝ^2 → ℝ) (t : ℝ) :
    PerturbationState :=
  P.localResidualOperator (P.evolutionResidual F Ψ t) (F t)

end FrozenProfile

/-- The budgets of the local residuals of the modes: per mode `m`, norm `n` (`modeNorm`) and
component `j` the time integrals of the norms of the local evolution residual; and pointwise
tables, per component `j`, order `k ≤ 2` and point `x`, of the time integrals of the derivatives
of the local evolution residual and of the derivatives of the initial mismatch and the jump. -/
structure LocalEvolutionBudget (D : FiniteRankData) where
  /-- Bounds of `∫₀^∞ ‖R_loc(F̂_m)(t)‖ dt` in the norms of the energy. -/
  residual : D.Mode → Fin 3 → Fin 3 → ℝ
  /-- Tables of `∫₀^∞ |∇ᵏ R_loc(F̂_m)(t)ⱼ(x)| dt`, `k ≤ 2`. -/
  derivative : D.Mode → Fin 3 → Fin 3 → ℝ^2 → ℝ
  /-- Tables of `|∇ᵏ (F̂_m(0) - F̄_m)ⱼ(x)|`, `k ≤ 2`. -/
  initialDerivative : D.Mode → Fin 3 → Fin 3 → ℝ^2 → ℝ
  /-- Tables of `|∇ᵏ (F̂_m(T_m) - F̂_m(T_m⁻))ⱼ(x)|`, `k ≤ 2`. -/
  jumpDerivative : D.Mode → Fin 3 → Fin 3 → ℝ^2 → ℝ

/-- **The regularity of the local residuals of the modes**: at every point of the quadrant the local
residual has a separated representation in time, and the initial mismatch and the jump are twice
continuously differentiable. Qualitative properties of the approximate space-time solutions. -/
structure LocalEvolutionSpec (P : FrozenProfile) (D : FiniteRankData) : Prop where
  /-- Near every point of the quadrant the local residual of each mode is a finite sum
  `∑ₖ φₖ(τ) Hₖ(y)` of spatial fields `Hₖ` that are `C²` at the point, with time coefficients `φₖ`
  integrable on every `[0, T]`, for times `τ ≥ 0` off a countable set. The papers do not state it.
  Their approximate solutions have this form by construction: piecewise polynomials in space,
  piecewise cubic in time and stopped at a finite time, Part II, Sections 3.4 and 3.5. -/
  separated : ∀ m j, ∀ x ∈ quadrant, PDE.Analysis.Evolution.IsSeparatedAt 2
    (fun t ↦ (P.localEvolutionResidual (D.solution m) (D.solutionStream m) t).component j) x
  /-- The components of the initial mismatch `F̂_m(0) - F̄_m` of every mode are twice continuously
  differentiable at every point of the quadrant. The paper requires `F̂_m(t) ∈ C^{4,1}` of the
  approximate solutions, Part I (4.22c). -/
  contDiffAt_initial : ∀ m j, ∀ x ∈ quadrant,
    ContDiffAt ℝ 2 ((D.solution m 0 - D.range P m).component j) x
  /-- The components of the stopping jump `F̂_m(T_m) - F̂_m(T_m⁻)` of every mode are twice
  continuously differentiable at every point of the quadrant. The paper requires `F̂_m(t) ∈ C^{4,1}`
  of the approximate solutions, Part I (4.22c); the stopping time is that of Part II,
  Section 3.5. -/
  contDiffAt_jump : ∀ m j, ∀ x ∈ quadrant, ContDiffAt ℝ 2 ((D.jump m).component j) x

/-- **The bounds of the local residuals of the modes**, Part I (5.86) and Part II, Section 3.6: the
budgets of the time-integrated local residuals, of the initial mismatches and of the jumps, in the
weighted norms and pointwise with their derivatives. -/
structure LocalEvolutionBounds (P : FrozenProfile) (D : FiniteRankData)
    (b : LocalEvolutionBudget D) : Prop where
  /-- For every mode, component and norm of the energy (the sup norms with `φⱼ` and `φ_{g,j}` and
  the Hölder seminorm with `ψⱼ` and `gⱼ`), the time integral over `(0, ∞)` of the norm of the local
  residual of the mode is at most its budget. These are the time integrals of Part I (5.86) that
  bound `R_loc` in (5.89) and (5.101); Part II, (3.36) and Section 3.6. The paper prints the
  resulting bounds `|R_loc,1 φ₁| ≤ 0.008 E₄` and `|R_loc,2 φ₂| ≤ 0.009 E₄` for `|x| ≤ 10⁴`, Part I,
  Section 5.8, and no budget per mode. -/
  residual_le : ∀ m n j,
    ∫⁻ t in Ioi 0, modeNorm n j
        ((P.localEvolutionResidual (D.solution m) (D.solutionStream m) t).component j) ≤
      ENNReal.ofReal (b.residual m n j)
  /-- For every mode, component and order `k ≤ 2`, at every point of the quadrant the time integral
  over `(0, ∞)` of the `k`-th derivative of the local residual of the mode is at most a table. These
  are the integrals of Part I (5.86) that bound the derivatives of `R_loc` in the first line of
  (5.89), `k + ℓ ≤ 2`. The paper prints no table. -/
  derivative_le : ∀ m j (k : Fin 3), ∀ x ∈ quadrant,
    ∫⁻ t in Ioi 0, ‖iteratedFDeriv ℝ k
        ((P.localEvolutionResidual (D.solution m) (D.solutionStream m) t).component j) x‖ₑ ≤
      ENNReal.ofReal (b.derivative m j k x)
  /-- For every mode, component and order `k ≤ 2`, at every point of the quadrant the `k`-th
  derivative of the initial mismatch `F̂_m(0) - F̄_m` is at most a table. The paper absorbs the
  initial error in the residual `R_num`, Part I (5.85) and Part II (3.36). The paper prints no
  table. -/
  initialDerivative_le : ∀ m j (k : Fin 3), ∀ x ∈ quadrant,
    ‖iteratedFDeriv ℝ k ((D.solution m 0 - D.range P m).component j) x‖ₑ ≤
      ENNReal.ofReal (b.initialDerivative m j k x)
  /-- For every mode, component and order `k ≤ 2`, at every point of the quadrant the `k`-th
  derivative of the stopping jump `F̂_m(T_m) - F̂_m(T_m⁻)` is at most a table. The paper treats the
  term at the stopping time as part of the residual `R_num`, Part II (3.36). The paper prints no
  table. -/
  jumpDerivative_le : ∀ m j (k : Fin 3), ∀ x ∈ quadrant,
    ‖iteratedFDeriv ℝ k ((D.jump m).component j) x‖ₑ ≤ ENNReal.ofReal (b.jumpDerivative m j k x)

/-- The computer-assisted bounds of Part I (5.86) and Part II, Section 3.6 for the local residuals
of the approximate space-time solutions: the time integrals of the local evolution residual of every
mode are within the budgets `b` in the norms of the energy, and the derivatives up to order two of
the residual, of the initial mismatch and of the stopping jump are within the pointwise tables on
the quadrant. On the quadrant the local evolution residual is separated to order two (a finite
combination of `C²` spatial fields with integrable time coefficients, for nonnegative times off a
countable set), and the initial mismatch and the jump are `C²`. The construction of the modes (the
spatial bases, the time blocks and corrections, and the streams) has to establish these fields; the
spatial regularity of the modes alone does not. -/
structure LocalEvolutionCertificates (P : FrozenProfile) (D : FiniteRankData)
    (b : LocalEvolutionBudget D) : Prop
    extends LocalEvolutionSpec P D, LocalEvolutionBounds P D b

end Boussinesq.BoundaryBlowup
