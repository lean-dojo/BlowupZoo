/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FiniteRankSpan
public import EulerBlowup.Boundary.Stability.FunctionalBounds

/-!
# The weighted bound for finite-rank vorticity in wall coordinates

## Motivation

The rate estimate, the far-field bounds and the comparisons of the 3D velocity of the
perturbation start from the weighted bound of the vorticity `ω̂₂` of the finite-rank part `Ŵ₂`
of the Euler split, which Part I takes from (6.92): `‖w₂ ω̂₂(t)‖_{X₁} ≤ C_V` and
`|ω̂₂(t, y)| ≤ C_V |y|`, `w₂ = |x|²/(1 + |x|²)`, uniformly in time under the bootstrap
assumption (`FiniteRankVorticityBound`). Does it follow from the profile and the certificate
bundle alone, with no bound of the vorticities of the single modes? (step 4 of the Euler outline;
questions `bb-steps`, `bb-euler` and `bb-assumed`)

## The idea

Some constant `C_V` is enough; its value is not used. Under the bootstrap assumption the
components of `Ŵ₂(t)` have their derivatives through order four bounded by one constant `K` on the
closed upper half-plane (`SplitHistory.exists_finiteRankPart_iteratedFDeriv_le`, from the bounds of
the coefficients of the split and the regularity of the modes). The vorticity `ω̂₂(t)` is odd in
`x₀`, because every mode is (`SpaceTimeCertificates`), and vanishes on the closed upper half-plane
outside the disc of radius `ρ = 2 max(L, 0) + 1`, `L` the support budget of the modes. An odd
function vanishes at the origin, so by the mean value theorem on the closed half-disc
`|ω̂₂(t, y)| ≤ K |y|`, and `w₂ ω̂₂(t)` is a small jet of size `4 (1 + ρ^{13/4}) K`
(`isSmallJet_weight_mul`), whose `X₁` norm is at most `sourceJetConstant` times its size
(`IsSmallJet.sourceNorm_le`). Of the single modes the proof uses only the bundle: the bound of the
derivatives of `Ŵ₂` rests on the tables `SpaceTimeBounds.derivative_le` of the time integrals of
each mode at each point, Part I (5.87) and (5.90). No time integral of a weighted norm of the
vorticity of a mode is needed.

## Main results

* `finiteRankVorticityBound_of_certificates`: there are `C_V` and a threshold `ν₁' ≥ ν₁` with
  `FiniteRankVorticityBound P D B χ ν₂ C_V ν₁'` (all profiles with `P.Spec`, all data and budgets
  with the bundle, all truncation cutoffs `χ` and radii `ν₂`, all `ν₁ ≥ 1`), with
  `C_V = max(K, sourceJetConstant · 4 (1 + ρ^{13/4}) K)`.

## Relations

`FiniteRankVorticityBound` is defined in `Rate.lean`. The inputs are
`SplitHistory.exists_finiteRankPart_iteratedFDeriv_le` (`FiniteRankSpan.lean`),
`FiniteRankData.isTangentiallyOdd_duhamelSum_omega` and
`Certificates.duhamelSum_component_eq_zero_of_lt_norm` (`FiniteRankVorticity.lean`), and
`isSmallJet_weight_mul` and `IsSmallJet.sourceNorm_le` (`FunctionalBounds.lean`).
`exists_rateEstimate` (`Rate.lean`, through `NonlinearStability.lean`), `exists_velocityGrowth`
(`SublinearVelocity.lean`), the comparisons of `InnerComparisons.lean` and the modules
`FiniteRank*`, `FarXi*` and `NonlinearModes.lean` use the theorem.

## What stays open

Nothing in this module. The constant `C_V` exists and is not computed: `K` comes from the bounds
of the coefficients of the split and of the derivatives of the modes, which are not computed.
`P.Spec` and the bundle are hypotheses of the statement.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.89)-(6.92).
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Metric Boussinesq Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- **The weighted bound of the vorticity of `Ŵ₂`**, Part I (6.92), from `P.Spec` and the
certificate bundle: there are `C_V` and `ν₁' ≥ ν₁` with
`FiniteRankVorticityBound P D B χ ν₂ C_V ν₁'`. Under the bootstrap assumption the first
derivatives of `ω̂₂(t)` are bounded by `K` on the closed upper half-plane
(`SplitHistory.exists_finiteRankPart_iteratedFDeriv_le`); `ω̂₂(t)` is odd in `x₀` and vanishes
there outside the disc of radius `ρ = 2 max(L, 0) + 1`, so `|ω̂₂(t, y)| ≤ K |y|` and `w₂ ω̂₂(t)` is
a small jet of size `4 (1 + ρ^{13/4}) K` (`isSmallJet_weight_mul`). The rate estimate, the
far-field bounds and the comparisons of the 3D velocity of the perturbation all start from this
bound. -/
theorem finiteRankVorticityBound_of_certificates {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} (hP : P.Spec) (C : Certificates P D B) {χ : ℝ → ℝ} {ν₂ ν₁ : ℝ}
    (hν₁ : 1 ≤ ν₁) :
    ∃ CV ν₁', ν₁ ≤ ν₁' ∧ FiniteRankVorticityBound P D B χ ν₂ CV ν₁' := by
  obtain ⟨K, ν₁', hK0, hν₁', hK⟩ :=
    SplitHistory.exists_finiteRankPart_iteratedFDeriv_le (χ := χ) (ν₂ := ν₂) hP C hν₁
  set ρ : ℝ := 2 * max B.spaceTime.support 0 + 1 with hρ
  have hρ1 : 1 ≤ ρ := by
    have := le_max_right B.spaceTime.support 0
    linarith
  refine ⟨max K (sourceJetConstant * (4 * (1 + ρ ^ (13 / 4 : ℝ)) * K)), ν₁', hν₁',
    fun ν hν δ hδ S hS t ht hrun hmode ↦ ?_⟩
  obtain ⟨hcd, hbd, -⟩ := hK ν hν δ hδ S hS t ht hrun hmode 0
  simp only [PerturbationState.component_zero] at hcd hbd
  have hodd : IsTangentiallyOdd (S.finiteRankPart P D χ ν t).omega :=
    FiniteRankData.isTangentiallyOdd_duhamelSum_omega ht.1 fun m τ hτ ↦
      (C.spaceTime.odd m τ hτ).1
  have hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → (S.finiteRankPart P D χ ν t).omega x = 0 :=
    fun x hx hxρ ↦ C.duhamelSum_component_eq_zero_of_lt_norm ht.1 0 hx hxρ
  have hfd : ∀ y ∈ closedBall (0 : ℝ^2) ρ, 0 ≤ y 1 →
      ‖fderiv ℝ (S.finiteRankPart P D χ ν t).omega y‖ ≤ K := fun y _ hy ↦ by
    rw [← norm_iteratedFDeriv_one]
    exact hbd 1 (by norm_num) y hy
  obtain ⟨hlin, hsj⟩ :=
    isSmallJet_weight_mul hρ1 hK0 (hcd.of_le (by norm_num)) hodd hsupp hfd
  exact ⟨hsj.sourceNorm_le.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)),
    fun y hy ↦ (hlin y hy.le).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

end Euler.BoundaryBlowup
