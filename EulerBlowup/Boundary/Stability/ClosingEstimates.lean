/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.NonlinearStability

/-!
# The estimates that close the Euler bootstrap

## Motivation

The energy `E_{4,m}` is defined for a decomposition `W = W₁ + Ŵ₂` of the perturbation whose
coefficients depend on `W₁` itself. In which form does the closing argument need the existence
of this decomposition? (step 4 of the Euler outline, the interface between the construction of
the split and the closing; question `bb-steps`)

## The idea

Chen and Hou, Part I, Section 6.5, close the bootstrap of the Euler perturbation with three
inputs besides the energy estimates of `BootstrapEstimates`, all proved from `P.Spec`, the
bundle and the vorticity budgets of the modes: the sublinear growth (6.115) of the velocity
(`exists_velocityGrowth`), the bounds of the finite-rank part (`exists_finiteRankBound`, from
`residualJetIdentity_of_certificates` and `residualJetEstimate_of_identity`: `|Ŵ₂| < 133 E_*`,
which with `|W₁| ≤ 67 E_{4,m}` gives the `200 E_*` of Theorem 5; `exists_finiteRankLipschitz`: a
Lipschitz bound of `ω̂₂` on balls up to any time, for the continuation criterion), and the split.

`ClosingEstimates` states the split, with the threshold fixed before `ν`, as the input of the
closing argument: the decomposition `W = W₁ + Ŵ₂` of (6.89) exists on every horizon of the life
span of an admissible history with `S(0) ≥ ν` and Assumption 1' up to the horizon. Since the
coefficients of `Ŵ₂` depend on `W₁`, this is a Volterra equation; once the full perturbation is
fixed, it is affine in the coefficients (Part I, footnote 98, Section 4.4.3 and the footnote of
(6.90)).

## Main results

* `ClosingEstimates P D χ ν₂ ν₁`: the proposition with the one field `split` (a definition; the
  field is about all `ν ≥ ν₁`, all `δ ≤ ν₁⁻¹` and all admissible histories).
* `ClosingEstimates.mono`: the proposition passes to larger thresholds `ν₁' ≥ ν₁` (all
  profiles, data and cutoffs).

## Relations

`exists_closingEstimates` (`SplitConstruction.lean`) proves `ClosingEstimates` above a threshold
of the bundle: the scale functionals of the admissible histories are continuous
(`exists_hasContinuousScaleFunctionals`), and the split is constructed from them
(`exists_isSplit_of_continuousScaleFunctionals`). The field `split` is used by
`forall_isSupportSmall_and_isOutgoing` (`Persistence.lean`) and by `exists_isGlobalWallSolution`
(`Closing.lean`), which need a bootstrap history with every horizon of the life span.
`exists_closing_of_certificates` takes `ClosingEstimates` as a hypothesis, and
`stability_of_certificates` gets it from `exists_closingEstimates`. The objects
`SplitHistory.IsAdmissible`, `SplitHistory.IsSupportSmall` and `SplitHistory.IsSplit` are in
`SplitHistory.lean`.

## What stays open

This module proves no instance of `ClosingEstimates`; `exists_closingEstimates` does. The
threshold `ν₁` is not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.89)-(6.92), (6.115) and
  Section 6.5.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport
open HalfPlane (lifeSpan)
open scoped ENNReal NNReal

set_option linter.missingDocs true

/-- **The closing estimate of the Euler bootstrap** for the profile `P`, the finite-rank data `D`,
the cutoff `χ` and the radius `ν₂` of Assumption 1, with the threshold `ν₁ ≥ 1` fixed before `ν`:
the existence of the split. It is the input of `exists_closing_of_certificates`; above a threshold
of the bundle it holds (`exists_closingEstimates`). -/
structure ClosingEstimates (P : FrozenProfile) (D : FiniteRankData) (χ : ℝ → ℝ)
    (ν₂ ν₁ : ℝ) : Prop where
  /-- The split exists on every horizon of the life span of an admissible history. -/
  split : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (S₀ : ℝ) (k : ℕ) (α : ℝ≥0)
    (ω₀ θ₀ : ℝ^2 → ℝ) (T : ℝ≥0∞), S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T →
    S.horizon ∈ lifeSpan T → ν ≤ S.support 0 →
    (∀ t ∈ Icc 0 S.horizon, S.IsSupportSmall ν₂ δ t) →
    ∃ (W₁ : ℝ → PerturbationState) (φ₁ ψ₂ : ℝ → ℝ^2 → ℝ),
      ({ S with remainder := W₁, remainderStream := φ₁, modeStream := ψ₂ } :
        SplitHistory).IsSplit P D χ ν

/-- **The closing estimate passes to larger thresholds.** -/
theorem ClosingEstimates.mono {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ}
    {ν₂ ν₁ ν₁' : ℝ} (E : ClosingEstimates P D χ ν₂ ν₁) (hν₁ : 0 < ν₁) (hle : ν₁ ≤ ν₁') :
    ClosingEstimates P D χ ν₂ ν₁' where
  split ν hν δ hδ := E.split ν (hle.trans hν) δ (hδ.trans (inv_anti₀ hν₁ hle))

end Euler.BoundaryBlowup
