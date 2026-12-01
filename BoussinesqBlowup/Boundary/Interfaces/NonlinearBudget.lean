/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.ForcingBounds

/-!
# The budgets of the nonlinear terms

## Motivation

The nonlinear terms that contain the finite-rank part `Ŵ₂` are bounded through tables of their
inputs. Which tables are these, and which inequalities link them to the tables of the final
inequalities? (question `bb-assumed`)

## The idea

The table `ForcingBudget.finiteRankNonlinear` bounds `|N_{Ŵ₂,i} φᵢ|`, the finite-rank nonlinearity
`N_{Ŵ₂} = B_op(Ũ, Ŵ₂) + U_x(0) Ŵ_{2,M}` of Chen and Hou, Part I (5.109), in the decaying weights.
Part I (D.3), lines 5-7, bounds it by a formula in a few inputs: the strain `|U_x(0)|`, the
strain-free velocity `(|Ũ|, |Ṽ|)` with its gradient `(|Ũ_x|, |Ṽ_x|, |Ũ_y|)`, and the values, the
first derivatives and the modification `Ŵ_{2,M}` of the finite-rank part `Ŵ₂`.
`finiteRankNonlinearBound` is the formula; `FiniteRankNonlinearBudget` holds the tables of the
inputs that `ForcingBudget` does not have (the gradient of `Ũ` is
`ForcingBudget.strainFreeGradient`); and `FiniteRankNonlinearCertificates` is the inequality: at
the bootstrap threshold, with the strain bound `μ₆ E_* + |u_x(ε̄)(0)|` of Part I (5.112), the
table `finiteRankNonlinear` dominates the formula in the weights `φᵢ`. With it, the field
`finiteRankNonlinear` of `ForcingBudget.Dominates` follows from the dominance of the inputs
(`FrozenProfile.finiteRankNonlinear_le`), so the decaying, axis and growing-weight links use the
forcing budget alone.

The nonlinear Hölder forcing of the two-point equation (`FrozenProfile.holderNonlinearForcing`)
has the pieces of Part I (D.14): the transport `𝒩𝒯ⱼ` of the weight, `N_{W₁,j,hol}`,
`N_{Ŵ₂,j,hol}`, the local residual and the local residual operator, and the change of the gap
rate by the combined velocity `U`, which the damping table `dampHolder` does not contain.
`NonlinearHolderBudget` holds tables of the scaled pieces and of the increments
`|U(x) - U(z)|`, `NonlinearHolderBudget.bound` is their sum with the gap-rate change
`E_* holderGapRateModulus(x - z, ε)`, and `NonlinearHolderCertificates` is the inequality that
`StabilityTables.nonlinearHolder` dominates it on ordered pairs of distinct points. With it the
hypothesis `hNF` of `FrozenProfile.holder_budget` follows from the dominance of the pieces
(`FrozenProfile.holderNonlinearForcing_le`).

## Main results

* `finiteRankNonlinearBound`: the bound of `|N_{Ŵ₂}|` of (D.3), lines 5-7 (definition).
* `FiniteRankNonlinearBudget`, `FiniteRankNonlinearBudget.bound`: the tables `velocity`, `range`,
  `rangeDeriv`, `strainFlow` of the inputs, and the bound of `|N_{Ŵ₂,i}(x)|` from them
  (definitions).
* `FiniteRankNonlinearCertificates`: the table `finiteRankNonlinear` dominates `φᵢ` times that
  bound at every point of the quadrant (definition; one field).
* `NonlinearHolderBudget`, `NonlinearHolderBudget.bound`: the tables `transport`, `stretch`,
  `finiteRank`, `localResidual`, `residualOperator`, `velocityIncrement` of the pieces of (D.14),
  and their sum with the gap-rate change (definitions).
* `NonlinearHolderCertificates`: the table `nonlinearHolder` of (D.16) dominates that sum on the
  ordered pairs of distinct points of the quadrant (definition; one field).

## Relations

`ForcingBudget` is defined in `Interfaces/ForcingBounds.lean`; `StabilityTables` and
`holderGapRateModulus` in `Interfaces/Certificates.lean`.

In `Interfaces/Bundle.lean`, `FiniteRankNonlinearCertificates` is the field
`NumericalBounds.finiteRankNonlinear`, for the budgets `Budgets.forcing` and
`Budgets.finiteRankNonlinear`. `NonlinearHolderCertificates` is not a field: the bundle has the
domination on the box pairs, the separated pairs and the far pairs
(`NumericalBounds.nonlinearHolder_box`, `NumericalBounds.nonlinearHolder_separated`,
`NumericalBounds.nonlinearHolder_far`), and `Stability/FarFieldGlue.lean` proves it for the glued
tables (`Certificates.nonlinearHolder`). `Interfaces/NonlinearTables.lean` states the tables of
the inputs as formulas. `Stability/NonlinearSupBounds.lean` and
`Stability/NonlinearHolderForcing.lean` prove the bounds of the nonlinear terms from the
dominance of the inputs and of the pieces.

## What stays open

This module has definitions only. The two inequalities are hypotheses, the second one through
its three parts in the bundle. The paper prints no table.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.109), Appendix D.1, (D.3),
  (D.14), (D.16).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- The bound of `|N_{Ŵ₂}|` of Part I (D.3), lines 5-7, for `|U_x(0)| ≤ a`,
`(|Ũ_x|, |Ṽ_x|, |Ũ_y|) ≤ k`, `(|Ũ|, |Ṽ|) ≤ r`, `|Ŵ₂ⱼ| ≤ wⱼ`, `|∂ₗŴ₂ⱼ| ≤ dⱼₗ` and
`|Ŵ_{2,j,M}| ≤ mⱼ`: the transport `T(Ũ, Ŵ₂ᵢ) = |Ũ| |∂ₓŴ₂ᵢ| + |Ṽ| |∂ᵧŴ₂ᵢ|` of (D.1), the term
`|U_x(0)| |Ŵ_{2,i,M}|`, and the stretching `|Ũ_x| |η̂₂| + |Ṽ_x| |ξ̂₂|`, `|Ũ_y| |η̂₂| + |Ũ_x| |ξ̂₂|`
for `η̂₂` and `ξ̂₂`. -/
def finiteRankNonlinearBound (a : ℝ) (k : Fin 3 → ℝ) (r : Fin 2 → ℝ) (w : Fin 3 → ℝ)
    (d : Fin 3 → Fin 2 → ℝ) (m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![r 0 * d 0 0 + r 1 * d 0 1 + a * m 0,
    r 0 * d 1 0 + r 1 * d 1 1 + a * m 1 + (k 0 * w 1 + k 1 * w 2),
    r 0 * d 2 0 + r 1 * d 2 1 + a * m 2 + (k 2 * w 1 + k 0 * w 2)]

/-- The tables of the inputs of `N_{Ŵ₂}` that `ForcingBudget` does not have, functions on the
open quadrant: bounds of the strain-free velocity `|Ũ(x)| = |U(x) - U_x(0) x₁|` and
`|Ṽ(x)| = |V(x) + U_x(0) x₂|`, and of `|Ŵ₂ⱼ(x)|`, `|∂ₗŴ₂ⱼ(x)|` and `|Ŵ_{2,j,M}(x)|`. -/
structure FiniteRankNonlinearBudget where
  /-- Bounds of `|Ũ(x)|` (index `0`) and `|Ṽ(x)|` (index `1`). -/
  velocity : Fin 2 → ℝ^2 → ℝ
  /-- Bounds of `|Ŵ₂ⱼ(x)|`. -/
  range : Fin 3 → ℝ^2 → ℝ
  /-- Bounds of `|∂ₗŴ₂ⱼ(x)|`, derivatives within the closed upper half-plane. -/
  rangeDeriv : Fin 3 → Fin 2 → ℝ^2 → ℝ
  /-- Bounds of `|Ŵ_{2,j,M}(x)|`. -/
  strainFlow : Fin 3 → ℝ^2 → ℝ

/-- The bound of `|N_{Ŵ₂,i}(x)|` from the tables, for the strain bound `a`. -/
def FiniteRankNonlinearBudget.bound (bw : FiniteRankNonlinearBudget) (bf : ForcingBudget)
    (a : ℝ) (i : Fin 3) (x : ℝ^2) : ℝ :=
  finiteRankNonlinearBound a (fun j ↦ bf.strainFreeGradient j x) (fun j ↦ bw.velocity j x)
    (fun j ↦ bw.range j x) (fun j l ↦ bw.rangeDeriv j l x) (fun j ↦ bw.strainFlow j x) i

/-- **The finite-rank nonlinearity link**, an inequality on the open quadrant: at the
bootstrap threshold, with `|U_x(0)| ≤ μ₆ E_* + |u_x(ε̄)(0)|` (Part I (5.112)), the table
`finiteRankNonlinear` dominates the bound (D.3), lines 5-7, in the decaying weights. -/
structure FiniteRankNonlinearCertificates (P : FrozenProfile) (bf : ForcingBudget)
    (bw : FiniteRankNonlinearBudget) : Prop where
  /-- At every point of the quadrant the table `finiteRankNonlinear` dominates `φᵢ` times the bound
  of `|N_{Ŵ₂,i}|` from the tables of its inputs: the transport of `Ŵ₂ᵢ` by the strain-free velocity,
  the term `|U_x(0)| |Ŵ_{2,i,M}|` and, for `η` and `ξ`, the stretching terms, with
  `|U_x(0)| ≤ μ₆ E_* + |u_x(ε̄)(0)|`. Part I (D.3), lines 5-7, and (5.112). The paper prints
  `μ₆ = 61`, Part I (C.5), and no table. -/
  finiteRankNonlinear : ∀ i, ∀ x ∈ quadrant,
    bw.bound bf (scalarScale 2 * energyThreshold + |P.poissonStrain|) i x * decayWeight i x ≤
      bf.finiteRankNonlinear i x

/-- The tables of the pieces of the nonlinear Hölder forcing of Part I (D.14), functions of the
pair `(x, z)` of points of the quadrant and scaled by `μ_{h,j}` like
`StabilityTables.nonlinearHolder`: the transport of the weight `𝒩𝒯ⱼ` (D.14b), `N_{W₁,j,hol}`
(D.14c), `N_{Ŵ₂,j,hol}` (D.14d)-(D.14e), the local residual and the local residual operator; and
bounds of the increments `|U(x) - U(z)|`, `|V(x) - V(z)|` of the combined velocity. -/
structure NonlinearHolderBudget where
  /-- Bounds of `μ_{h,j} |δ(T_{d,N}(ψⱼ) W₁ⱼ ψⱼ) gⱼ|`. -/
  transport : Fin 3 → ℝ^2 → ℝ^2 → ℝ
  /-- Bounds of `μ_{h,j} gⱼ |δ(N_{W₁,j} ψⱼ)|`. -/
  stretch : Fin 3 → ℝ^2 → ℝ^2 → ℝ
  /-- Bounds of `μ_{h,j} gⱼ |δ(N_{Ŵ₂,j} ψⱼ)|`. -/
  finiteRank : Fin 3 → ℝ^2 → ℝ^2 → ℝ
  /-- Bounds of `μ_{h,j} gⱼ |δ(F̄_loc,ⱼ ψⱼ)|`. -/
  localResidual : Fin 3 → ℝ^2 → ℝ^2 → ℝ
  /-- Bounds of `μ_{h,j} gⱼ |δ(R_loc,ⱼ ψⱼ)|`. -/
  residualOperator : Fin 3 → ℝ^2 → ℝ^2 → ℝ
  /-- Bounds of `|U(x) - U(z)|` (component `0`) and `|V(x) - V(z)|` (component `1`). -/
  velocityIncrement : ℝ^2 → ℝ^2 → ℝ^2

/-- The bound of the scaled nonlinear Hölder forcing from the tables at the bootstrap threshold:
the pieces and the gap-rate change `E_* holderGapRateModulus(x - z, ε(x, z))`. -/
def NonlinearHolderBudget.bound (bh : NonlinearHolderBudget) (j : Fin 3) (x z : ℝ^2) : ℝ :=
  bh.transport j x z + holderGapRateModulus j (x - z) (bh.velocityIncrement x z) * energyThreshold +
    (bh.stretch j x z + bh.finiteRank j x z + bh.localResidual j x z + bh.residualOperator j x z)

/-- **The nonlinear Hölder link**, a certificate inequality: on ordered pairs of distinct points of
the quadrant (`x₁ ≤ z₁`, the pairs of `FrozenProfile.holder_budget`), the table
`nonlinearHolder` of (D.16) dominates the bound of the nonlinear Hölder forcing. -/
structure NonlinearHolderCertificates (bh : NonlinearHolderBudget) (b : StabilityTables) :
    Prop where
  /-- For every ordered pair `x₁ ≤ z₁` of distinct points of the quadrant, the table
  `nonlinearHolder` of (D.16) dominates the sum of the tables of the pieces of the nonlinear
  two-point forcing and of the bound of the gap-rate change. Part I (D.14a). The paper prints no
  table. -/
  nonlinearHolder : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    bh.bound j x z ≤ b.nonlinearHolder j x z

end Boussinesq.BoundaryBlowup
