/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ForcingComparison

/-!
# The comparisons of the one-point components beyond `InnerComparisons`

## Motivation

The seven weighted sup norms of `E_{4,m}` need four comparisons of Euler with Boussinesq that
the Hölder and scalar components do not need. What exactly do they say? This module states them
as one structure, so that the bound of the forcing and the proofs of the comparisons can be
separate modules (step 4 of the Euler outline, the comparisons of Part I, Sections 6.4.4-6.4.9;
questions `bb-steps` and `bb-euler`).

## The idea

The active bounds of the seven one-point components of `E_{4,m}` (`SplitHistory.IsActiveBound`)
follow from the decomposition `F^E(ρ) = F^B(ρ) + ρ Comp + W₁ᵢ Dρ(Δv)` of
`ForcingComparison.lean`, the comparisons of `InnerComparisons` and the Boussinesq estimates at
the planar state of the Euler split. This file states, as the fields of `OnePointComparisons`,
the comparisons that the one-point components need and that `InnerComparisons` does not contain,
all with the error `K σ`, `σ = δ + ν^{-γ}`, and constants fixed before `ν`, `δ`, `S`, `t` (Chen
and Hou, Part I, Sections 6.4.4-6.4.9):

* `finiteRankVelocity` (Section 6.4.9, the nonlinear terms of `Ŵ₂`): the jet-corrected
  difference `velocityTermDifference` of the Euler and the planar velocity terms on `Ŵ₂`, in the
  seven weights of the one-point components on the active region `|x| ≤ 2 S(t)`. A first-order
  closeness of the velocities does not give it near the origin: the quadratic jets of `Ŵ₂` must
  cancel to third order with a small constant (Part I, the `C^{4,1}` comparison of the modes).
* `modeRange`: the ranges `F̄ᵢ` of the linear modes of the velocity approximation are bounded in
  the weights of the components (a property of the profile and the approximation, with the cubic
  vanishing of the ranges at the origin); with `InnerComparisons.linearModes` it bounds the
  differences `(aᵢ(Ω(ω₁)) - aᵢ(ω₁)) F̄ᵢ`.
* `farXiProfile` (Section 6.4.8): beyond `|x| = ν/2`, where `E_{4,m}` controls `ξ₁` only with the
  far weights, the coupling of `η` to `ξ₁` through the Boussinesq profile velocity,
  `ρ₂ |v̄_x| |ξ₁| ≤ K σ` for `ρ₂ = φ₂, φ_{g,2}`; with `InnerComparisons.farXi` it bounds the whole
  coupling `ρ₂ |v̄_x + v_x| |ξ₁|` of the Euler forcing.
* `planarTables`: at the planar state of the Euler split (the finite-rank part with the Euler
  coefficients, its residual operator and a half-plane stream of the perturbation vorticity) the
  four state-dependent tables of the Boussinesq forcing budget dominate after scaling by
  `1 + K σ` (`ForcingBudget.scaleState`): the Euler coefficients exceed the group bounds (5.88)
  by `O(δ)` relative to them, and the tables are at most quadratic in the coefficient envelopes.

The vorticity components of the jet-corrected residual difference, of the jet-corrected operator
difference on `Ŵ₂` and of the coupling difference with the axis weight `φ₄ = ψ₁ |x₀|^{-1/2}` of
`E₁` are bounded with the constant of `InnerComparisons`: a bound in `X₁` gives the axis bound
(`IsComponentBounded.abs_mul_axisWeight_le`, `residualAxis_of_residual`). So they are not fields.

## Main results

* `OnePointComparisons P D B χ ν₂ K ν₁ γ` (definition): the five fields `finiteRankVelocity`,
  `finiteRankVelocityAxis` (the same difference in the axis weight), `modeRange`, `farXiProfile`
  and `planarTables`. Each field is for all `ν ≥ ν₁`, all `δ ≤ ν₁⁻¹`, all split histories and
  all times with the bootstrap premise, on the active region; `modeRange` is about the profile
  and the velocity approximation only.

## Relations

Every field is a theorem of another module, each with its own constant: `modeRange` is
`exists_abs_modeRange_mul_le` (`ModeRangeBounds.lean`), `farXiProfile` is
`exists_farXiProfileComparison` (`FarXiProfileComparison.lean`), `finiteRankVelocity` follows
from its two near-origin halves (`InnerComparisons.exists_finiteRankVelocity_of_parts`),
`finiteRankVelocityAxis` from `finiteRankVelocity` with a larger constant
(`exists_finiteRankVelocityAxis`, both in `FiniteRankVelocityComparison.lean`), and
`planarTables` is `exists_planarTables` (`PlanarTables.lean`). `exists_onePointComparisons`
(`InnerInputs.lean`) builds the structure with a common constant for `γ ≤ 1/32`, from `P.Spec`,
the bundle and the vorticity budgets of the modes.

`InnerComparisons.activeBounds` (`OnePointBounds.lean`) uses the structure for the active
bounds of the seven components, and `TwoPointTendency.lean` uses the fields
`finiteRankVelocity` and `modeRange`.

## What stays open

Nothing is proved in this module: it has one definition. The structure has an instance for
every profile with `P.Spec`, the bundle and the vorticity budgets of the modes
(`exists_onePointComparisons`); the constant `K` and the threshold `ν₁` are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Sections 6.4.4-6.4.9.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- **The comparisons of the one-point components beyond `InnerComparisons`**, with the constant
`K` and the threshold `ν₁` fixed before `ν`, `δ`, `S`, `t`, and `σ = δ + ν^{-γ}` (see the module
docstring). -/
structure OnePointComparisons (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D)
    (χ : ℝ → ℝ) (ν₂ K ν₁ γ : ℝ) : Prop where
  /-- The jet-corrected difference of the velocity terms on `Ŵ₂` in the decaying and growing
  weights, on the active region. -/
  finiteRankVelocity : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
      ∀ i, ∀ x ∈ innerDomain ν (.decay i), ‖x‖ ≤ 2 * S.support t →
        |(velocityTermDifference (S.scale t) (S.stream t) ψ
            (S.finiteRankPart P D χ ν t)).component i x| * decayWeight i x ≤
          K * (δ + ν ^ (-γ)) ∧
        |(velocityTermDifference (S.scale t) (S.stream t) ψ
            (S.finiteRankPart P D χ ν t)).component i x| * growWeight i x ≤
          K * (δ + ν ^ (-γ))
  /-- The jet-corrected difference of the velocity terms on `Ŵ₂` in the axis weight, on the
  active region. -/
  finiteRankVelocityAxis : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
      ∀ x ∈ quadrant, ‖x‖ ≤ 2 * S.support t →
        |(velocityTermDifference (S.scale t) (S.stream t) ψ
            (S.finiteRankPart P D χ ν t)).omega x| * axisWeight x ≤ K * (δ + ν ^ (-γ))
  /-- The ranges of the linear modes in the decaying, growing and axis weights. -/
  modeRange : ∀ i j, ∀ x ∈ quadrant,
    |(P.modeRange D.approx i).component j x| * decayWeight j x ≤ K ∧
      |(P.modeRange D.approx i).component j x| * growWeight j x ≤ K ∧
      |(P.modeRange D.approx i).omega x| * axisWeight x ≤ K
  /-- The coupling of `η` to `ξ₁` through the Boussinesq profile velocity beyond `|x| = ν/2`, on
  the active region. -/
  farXiProfile : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ x ∈ quadrant, ν / 2 ≤ ‖x‖ →
      ‖x‖ ≤ 2 * S.support t → ∀ ρ ∈ ({decayWeight 1, growWeight 1} : Set (ℝ^2 → ℝ)),
        ρ x * |P.velocityDeriv 0 1 x| * |(S.remainder t).xi x| ≤ K * (δ + ν ^ (-γ))
  /-- The Boussinesq forcing tables, scaled by `1 + K σ`, dominate at the planar state of the
  split on the active region. -/
  planarTables : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
    S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
      ∀ x ∈ quadrant, ‖x‖ ≤ 2 * S.support t →
        (B.forcing.scaleState (1 + K * (δ + ν ^ (-γ)))).Dominates P D.approx
          (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ x

end Euler.BoundaryBlowup
