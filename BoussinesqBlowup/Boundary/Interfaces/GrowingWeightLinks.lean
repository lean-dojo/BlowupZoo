/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.ForcingBounds

/-!
# The growing-weight tables and the operators they bound

## Motivation

The final inequality (D.10) is stated over tables. Which bounds of the forcing in the growing
weights must these tables dominate, written as formulas in the profile, the weights and the
tables of the forcing? (question `bb-assumed`)

## The idea

The weighted sup estimates with the growing weights `φ_{g,i}` of Chen and Hou, Part I, Section 5.5
and Appendix D.1, (D.7)-(D.10), check the stability condition (D.10)
`-d^num_{i,L}(φ_{g,i}) E_* - μ_{g,i} (Lᵢ(φ_{g,i}) + NFᵢ(φ_{g,i})) ≥ λ E_*` over the tables
`linearGrow`, `nonlinearGrow` of `StabilityTables`. This module states the bounds (D.7) and (D.9)
that those tables must dominate, as formulas in the profile, the weights and the tables of a
`ForcingBudget`.

The new point, compared with the decaying weights, is the transfer weight
`W_{i,g,j} = φ_{g,j} min(φᵢ⁻¹, (μ_{g,i} φ_{g,i})⁻¹)` of (D.8) (`growRatio i j`): the energy `E₃`
controls `|W₁ᵢ| φᵢ` and `μ_{g,i} |W₁ᵢ| φ_{g,i}`, hence `|W₁ᵢ φ_{g,j}| ≤ W_{i,g,j} E₃`, with the
better of the two weights at each point. The first index is the component, the second the
weight.

## Main results

* `growRatio`: the transfer weight `W_{i,g,j}` of (D.8) (definition).
* `FrozenProfile.growLinearBound`, `growNonlinearBound`: the bounds `Lᵢ(φ_{g,i})` of (D.7) and
  the scaled `μ_{g,i} NFᵢ(φ_{g,i})` of (D.9) at the energy level `E` (definitions).
* `GrowingWeightLinks`: the tables `linearGrow` and `nonlinearGrow` dominate (D.7) and (D.9) at
  `E = E_*` with `|U_x(0)| ≤ μ₆ E_* + |u_x(ε̄)(0)|` (Part I (5.112)) at every point of the
  quadrant, and the forcing tables are nonnegative (definition; fields `nonneg`, `linear`,
  `nonlinear`).

## Relations

`ForcingBudget`, `ForcingBudget.Nonneg`, `FrozenProfile.badTermBound`, `stretchBound` and
`weightTransportBound` are defined in `Interfaces/ForcingBounds.lean`; `StabilityTables` and
`ResidualBudget` in `Interfaces/Certificates.lean`.

`Interfaces/BoxCertificates.lean` states the same dominations on the box; beyond the box the
glued tables are the bound formulas themselves. So `Stability/FarFieldGlue.lean` proves
`GrowingWeightLinks` on the whole quadrant (`Certificates.growingWeight`).
`Stability/GrowingWeights.lean` proves that the formulas bound the forcing, and that with the
links (D.10) (`InequalityCertificates.grow`) is the hypothesis (A.11) of Lemma A.2 for the three
growing-weight components of `E₄` (`growBudget_le`).
`EulerBlowup/Boundary/Stability/OnePointBounds.lean` uses the links for 3D Euler.

## What stays open

This module has definitions only. `GrowingWeightLinks` is not a field of the bundle: it is proved
in `Stability/FarFieldGlue.lean` from the fields `NumericalBounds.box` and
`NumericalBounds.forcing_nonneg`.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 5.5, (5.57)-(5.64), and
  Appendix D.1, (D.7)-(D.10).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- The transfer weight `W_{i,g,j} = φ_{g,j} min(φᵢ⁻¹, (μ_{g,i} φ_{g,i})⁻¹)` of Part I (D.8). On the
quadrant `|W₁ᵢ φ_{g,j}| ≤ W_{i,g,j} E₃`, and `μ_{g,i} W_{i,g,i} ≤ 1`. -/
def growRatio (i j : Fin 3) (x : ℝ^2) : ℝ :=
  growWeight j x * min (decayWeight i x)⁻¹ (growScale i * growWeight i x)⁻¹

/-- The linear bound `Lᵢ(φ_{g,i})` of Part I (D.7) at the energy level `E`: `badTermBound` with the
weight `φ_{g,i}`, the coupling bounds `|W₁ⱼ φ_{g,i}| ≤ W_{j,g,i} E` and the velocity bounds
`|ρ_f U_{A,f}| ≤ c_f E + C_ε̄,f` of (5.95), `U_A = u_A(ω₁) + u_A(ε̄₁)`. -/
def FrozenProfile.growLinearBound (P : FrozenProfile) (bf : ForcingBudget) (E : ℝ) (i : Fin 3)
    (x : ℝ^2) : ℝ :=
  P.badTermBound (growWeight i) (fun j ↦ growRatio j i x * E)
    (fun f ↦ bf.vorticityVelocity f x * E + bf.poissonVelocity f x) i x

/-- The scaled nonlinear bound `μ_{g,i} NFᵢ(φ_{g,i})` of Part I (D.9) at the energy level `E`, with
`a ≥ |U_x(0)|`: the transport of the weight `𝓣_wg(U, φ_{g,i}) E` (not multiplied by `μ_{g,i}`),
and `μ_{g,i}` times the bound of `|N_{W₁,i}| φ_{g,i}` with `|W₁ⱼ φ_{g,i}| ≤ W_{j,g,i} E`, the bounds
`(φ_{g,i}/φᵢ)(|N_{Ŵ₂,i} φᵢ| + |R_loc,i φᵢ|)` and the growing-weight residual table
`|F̄_loc,i φ_{g,i}|` of `ResidualCertificates.grow` (in place of the paper's
`(φ_{g,i}/φᵢ) |F̄_loc,i φᵢ|`). The table of `|R_loc,i φᵢ|` is pointwise and can be taken as `φᵢ(x)`
times the envelope of `NumericalBounds.residualOperator_ge`; the term is then `φ_{g,i}(x)` times
the
envelope at `x`, so the growing-weight residuals of the modes enter (D.10) point by point. A check
per cell that encloses the ratio and the table separately loses their correlation. -/
def growNonlinearBound (br : ResidualBudget) (bf : ForcingBudget) (a E : ℝ) (i : Fin 3)
    (x : ℝ^2) : ℝ :=
  weightTransportBound (fun j ↦ bf.transportRatio j x) (growWeight i) x * E +
    growScale i * (stretchBound a (fun j ↦ bf.strainFreeGradient j x)
        (fun j ↦ growRatio j i x * E) i +
      growWeight i x / decayWeight i x * (bf.finiteRankNonlinear i x + bf.residualOperator i x) +
      br.grow i x)

/-- **The growing-weight links**: the forcing tables are nonnegative, and the tables `linearGrow`
and `nonlinearGrow` of the stability condition (D.10) dominate the bounds (D.7) and (D.9) at
`E = E_*`, with `|U_x(0)| ≤ μ₆ E_* + |u_x(ε̄)(0)|` (Part I (5.112)). -/
structure GrowingWeightLinks (P : FrozenProfile) (br : ResidualBudget) (bf : ForcingBudget)
    (bs : StabilityTables) : Prop where
  /-- The tables of the forcing budget are nonnegative at every point of the quadrant. The papers do
  not state it: each table bounds an absolute value. -/
  nonneg : bf.Nonneg
  /-- At every point of the quadrant the table `linearGrow` dominates the bound of the bad term in
  the growing weight `φ_{g,i}` at the level `E_*`, without the factor `μ_{g,i}` of (D.10). Part I
  (D.7), with the transfer weights of (D.8). The paper prints no table. -/
  linear : ∀ i, ∀ x ∈ quadrant, P.growLinearBound bf energyThreshold i x ≤ bs.linearGrow i x
  /-- At every point of the quadrant `μ_{g,i}` times the table `nonlinearGrow` dominates the bound
  of the nonlinear and error terms in the growing weight `φ_{g,i}` at the level `E_*`. Part I (D.9),
  with (D.8) and (5.112). The paper prints no table. -/
  nonlinear : ∀ i, ∀ x ∈ quadrant,
    growNonlinearBound br bf (scalarScale 2 * energyThreshold + |P.poissonStrain|)
      energyThreshold i x ≤ growScale i * bs.nonlinearGrow i x

end Boussinesq.BoundaryBlowup
