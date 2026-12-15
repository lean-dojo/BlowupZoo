/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.InnerBootstrap
public import EulerBlowup.Boundary.Stability.OnePointBounds
public import EulerBlowup.Boundary.Stability.ScalarBounds
public import EulerBlowup.Boundary.Stability.LowerComparison
public import EulerBlowup.Boundary.Stability.ModeSourceComparison
public import EulerBlowup.Boundary.Stability.PerturbationHolderComparison
public import EulerBlowup.Boundary.Stability.ProfileVelocityHolder
public import EulerBlowup.Boundary.Stability.FarCouplingComparison
public import EulerBlowup.Boundary.Stability.FarXiProfileComparison
public import EulerBlowup.Boundary.Stability.FarXiForcing
public import EulerBlowup.Boundary.Stability.ModeRangeBounds
public import EulerBlowup.Boundary.Stability.FiniteRankVelocityComparison
public import EulerBlowup.Boundary.Stability.FiniteRankVelocityHolder
public import EulerBlowup.Boundary.Stability.VelocityDifference
public import EulerBlowup.Boundary.Stability.WeightTransport
public import EulerBlowup.Boundary.Stability.PlanarTail
public import EulerBlowup.Boundary.Stability.TwoPointTendency
public import EulerBlowup.Boundary.Stability.ComparisonForcingHolder
public import EulerBlowup.Boundary.Stability.PlanarTables
public import EulerBlowup.Boundary.Stability.StrainForcingEstimate
public import EulerBlowup.Boundary.Stability.ComponentBounds
public import EulerBlowup.Boundary.Stability.ResidualEstimate
public import EulerBlowup.Boundary.Stability.CouplingEstimate
public import EulerBlowup.Boundary.Stability.StrainForcingComparison
public import EulerBlowup.Boundary.Stability.FiniteRankEstimate

/-!
# The inner estimate of the Euler bootstrap

## Motivation

The bootstrap of the Euler energy needs one statement: along every bootstrap history the sixteen
inner components of the energy have dampings and forcings within a small error of the
Boussinesq ones. The comparisons that give it are proved in many modules, each with its own
constant. Do they fit together into that statement, from the hypotheses of the Euler theorems
alone? (step 4 of the Euler outline, the theorem `exists_bootstrapEstimates`; questions
`bb-steps` and `bb-euler`)

## The idea

Chen and Hou, Part I, Sections 6.4.4-6.5, prove the inner energy estimate of 3D Euler by comparing
every term of the equations of `W₁` with the Boussinesq terms at the Euler state. The comparisons
are the fields of `InnerComparisons`, `OnePointComparisons` and `TwoPointComparisons`, and the
strain forcings are `StrainForcingBounds`, all theorems of `P.Spec` and the certificate bundle.
This module assembles them with common constants and proves the analytic input `BootstrapEstimates`
of the closing argument.

The Boussinesq profile is a numerical approximation, not a steady state: its residual is a forcing
of the perturbation equation inside every Boussinesq budget, and the comparisons bound only the
Euler terms minus the Boussinesq terms.

Every comparison has its own constant `K` and threshold `ν₁`, chosen before `ν`, `δ`, the history
and the time, with the error `K σ`, `σ = δ + ν^{-γ}`. The constructors take the sums of the
constants and of the thresholds; every comparison is monotone in `K` (since `δ > 0` along a
bootstrap history) and in `ν₁`.

## Main results

* `exists_bootstrapEstimates`: `BootstrapEstimates P D B χ ν₂ C₁ ν₁ γ` for `0 < γ ≤ γ₀`,
  `γ₀ = farPairExponent`, with the ball cutoff of radii `1/1024`, `1/512` and the far field
  `w = c̄_l x` of the Hölder components (all profiles with `P.Spec`, all data and budgets with
  the bundle, all `χ` and `ν₂`; `C₁` and `ν₁ ≥ 1` exist and are not computed).
* `exists_innerComparisons`, `exists_onePointComparisons`, `exists_twoPointComparisons`: the
  three comparison structures with common constants, for `γ ≤ 1/32` (`γ ≤ γ₀` for the two-point
  comparisons, whose field `far` is `exists_twoPointFar`), the cutoff `ζ` and the far field `w`
  of the two-point characteristics arbitrary (the same scope).
* `exists_strainForcingComparison`: the strain pairings of `∂ₜ⁺W₁ - T^B`, with the convergence
  of their integrals (the same scope).
* `InnerComparisons.mono`: the monotonicity of the comparisons in the constant and the
  threshold.

## Relations

The fields are proved in the modules named in the docstrings of the three constructors: for
`InnerComparisons`, `LowerComparison.lean`, `InnerComparisons.lean`, `ResidualEstimate.lean`,
`CouplingEstimate.lean`, `FiniteRankEstimate.lean`, `FarCouplingComparison.lean`,
`ModeSourceComparison.lean`, `ProfileVelocityHolder.lean` and
`PerturbationHolderComparison.lean`; for `OnePointComparisons`,
`FiniteRankVelocityComparison.lean`, `ModeRangeBounds.lean`, `FarXiProfileComparison.lean` and
`PlanarTables.lean`; for `TwoPointComparisons`, `VelocityDifference.lean`,
`WeightTransport.lean`, `TwoPointTendency.lean`, `ComparisonForcingHolder.lean`,
`PlanarTail.lean`, `PlanarTables.lean` and `FarXiForcing.lean`. The forcing bounds are
`InnerComparisons.activeBounds` (`OnePointBounds.lean`), `TwoPointComparisons.isTwoPointBound`
(`TwoPointBounds.lean`) and `exists_hasScalarEvolution_isScalarBound` (`ScalarBounds.lean`)
with `exists_strainForcingBounds` (`StrainForcingEstimate.lean`), and the assembly is
`innerEstimate_of_forcingBounds` (`InnerBootstrap.lean`).

`exists_stabilityAt_of_certificates` (`Closing.lean`) and `exists_blowupRadius_of_certificates`
(`Blowup/FiniteTime.lean`) use `exists_bootstrapEstimates` at `γ = γ₀`, and
`exists_modifiedEnergy₄_lt_of_certificates` (`NonlinearStability.lean`) turns
`BootstrapEstimates` into the improvement (6.115) of the energy.

## What stays open

`P.Spec` and the bundle `Certificates P D B` are hypotheses. No estimate of Part I, Sections
6.4.4-6.4.9 is left as a hypothesis. The constants `C₁` and `ν₁` are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Sections 6.4.4-6.5.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set MeasureTheory Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow PDE.Analysis
open PDE.Hyperbolic.Transport
open scoped ENNReal NNReal

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ} {ν₂ γ : ℝ}

/-! ### Monotonicity -/

/-- `K σ ≤ K' σ` for `K ≤ K'`, `δ > 0` and `ν ≥ n > 0`. -/
private theorem mul_sigma_le {K K' n ν δ γ : ℝ} (hK : K ≤ K') (hn : 0 < n) (hν : n ≤ ν)
    (hδ : 0 < δ) : K * (δ + ν ^ (-γ)) ≤ K' * (δ + ν ^ (-γ)) :=
  mul_le_mul_of_nonneg_right hK (add_nonneg hδ.le (Real.rpow_nonneg (hn.le.trans hν) _))

/-! ### The comparisons with common constants -/

/-- **The comparisons with a larger constant and threshold**: every field is monotone in `K`
(the error `K σ` with `σ ≥ 0` along a bootstrap history) and in `ν₁` (`δ ≤ ν₁'⁻¹ ≤ ν₁⁻¹`). -/
theorem InnerComparisons.mono {K ν₁ K' ν₁' : ℝ} (h : InnerComparisons P D B χ ν₂ K ν₁ γ)
    (h₀ : 0 < ν₁) (hK : K ≤ K') (hle : ν₁ ≤ ν₁') : InnerComparisons P D B χ ν₂ K' ν₁' γ where
  lower ν hν δ hδ S t hT i := by
    obtain ⟨h1, h2⟩ := le_and_le_inv_of_le h₀ hle hν hδ
    have hσ := mul_sigma_le (γ := γ) hK h₀ h1 hT.history.toIsSupportedHistory.delta_pos
    exact (h.lower ν h1 δ h2 S t hT i).mono hσ
  source ν hν δ hδ S t hT := by
    obtain ⟨h1, h2⟩ := le_and_le_inv_of_le h₀ hle hν hδ
    have hσ := mul_sigma_le (γ := γ) hK h₀ h1 hT.history.toIsSupportedHistory.delta_pos
    exact (h.source ν h1 δ h2 S t hT).trans (ENNReal.ofReal_le_ofReal hσ)
  linearModes ν hν δ hδ S t hT i := by
    obtain ⟨h1, h2⟩ := le_and_le_inv_of_le h₀ hle hν hδ
    have hσ := mul_sigma_le (γ := γ) hK h₀ h1 hT.history.toIsSupportedHistory.delta_pos
    exact (h.linearModes ν h1 δ h2 S t hT i).trans hσ
  remainderStrain ν hν δ hδ S t hT := by
    obtain ⟨h1, h2⟩ := le_and_le_inv_of_le h₀ hle hν hδ
    have hσ := mul_sigma_le (γ := γ) hK h₀ h1 hT.history.toIsSupportedHistory.delta_pos
    exact (h.remainderStrain ν h1 δ h2 S t hT).trans hσ
  residual ν hν δ hδ S t hT i := by
    obtain ⟨h1, h2⟩ := le_and_le_inv_of_le h₀ hle hν hδ
    have hσ := mul_sigma_le (γ := γ) hK h₀ h1 hT.history.toIsSupportedHistory.delta_pos
    exact (h.residual ν h1 δ h2 S t hT i).mono hσ
  coupling ν hν δ hδ S t hT ψ₁ hψ₁ i := by
    obtain ⟨h1, h2⟩ := le_and_le_inv_of_le h₀ hle hν hδ
    have hσ := mul_sigma_le (γ := γ) hK h₀ h1 hT.history.toIsSupportedHistory.delta_pos
    exact (h.coupling ν h1 δ h2 S t hT ψ₁ hψ₁ i).mono hσ
  profileVelocity ν hν δ hδ S t hT := by
    obtain ⟨h1, h2⟩ := le_and_le_inv_of_le h₀ hle hν hδ
    have hσ := mul_sigma_le (γ := γ) hK h₀ h1 hT.history.toIsSupportedHistory.delta_pos
    exact ⟨fun x hx hxR ↦ ((h.profileVelocity ν h1 δ h2 S t hT).1 x hx hxR).mono hσ hx.1.le
      hx.2.le, (h.profileVelocity ν h1 δ h2 S t hT).2.trans hσ⟩
  profileVelocityHolder ν hν δ hδ S t hT x hx z hz hxR hzR := by
    obtain ⟨h1, h2⟩ := le_and_le_inv_of_le h₀ hle hν hδ
    have hσ := mul_sigma_le (γ := γ) hK h₀ h1 hT.history.toIsSupportedHistory.delta_pos
    exact (h.profileVelocityHolder ν h1 δ h2 S t hT x hx z hz hxR hzR).mono hσ
  remainderVelocity ν hν δ hδ S t hT ψ₁ hψ₁ x hx hxR := by
    obtain ⟨h1, h2⟩ := le_and_le_inv_of_le h₀ hle hν hδ
    have hσ := mul_sigma_le (γ := γ) hK h₀ h1 hT.history.toIsSupportedHistory.delta_pos
    exact (h.remainderVelocity ν h1 δ h2 S t hT ψ₁ hψ₁ x hx hxR).mono hσ hx.1.le hx.2.le
  remainderVelocityHolder ν hν δ hδ S t hT ψ₁ hψ₁ x hx z hz hxR hzR := by
    obtain ⟨h1, h2⟩ := le_and_le_inv_of_le h₀ hle hν hδ
    have hσ := mul_sigma_le (γ := γ) hK h₀ h1 hT.history.toIsSupportedHistory.delta_pos
    exact (h.remainderVelocityHolder ν h1 δ h2 S t hT ψ₁ hψ₁ x hx z hz hxR hzR).mono hσ
  farXi ν hν δ hδ S t hT x hx hxν ρ hρ := by
    obtain ⟨h1, h2⟩ := le_and_le_inv_of_le h₀ hle hν hδ
    have hσ := mul_sigma_le (γ := γ) hK h₀ h1 hT.history.toIsSupportedHistory.delta_pos
    exact (h.farXi ν h1 δ h2 S t hT x hx hxν ρ hρ).trans hσ
  modeSource ν hν δ hδ S t hT := by
    obtain ⟨h1, h2⟩ := le_and_le_inv_of_le h₀ hle hν hδ
    have hσ := mul_sigma_le (γ := γ) hK h₀ h1 hT.history.toIsSupportedHistory.delta_pos
    exact (h.modeSource ν h1 δ h2 S t hT).trans (ENNReal.ofReal_le_ofReal hσ)
  strain ν hν δ hδ S t hT := by
    obtain ⟨h1, h2⟩ := le_and_le_inv_of_le h₀ hle hν hδ
    have hσ := mul_sigma_le (γ := γ) hK h₀ h1 hT.history.toIsSupportedHistory.delta_pos
    exact (h.strain ν h1 δ h2 S t hT).trans hσ
  finiteRank ν hν δ hδ S t hT i := by
    obtain ⟨h1, h2⟩ := le_and_le_inv_of_le h₀ hle hν hδ
    have hσ := mul_sigma_le (γ := γ) hK h₀ h1 hT.history.toIsSupportedHistory.delta_pos
    exact (h.finiteRank ν h1 δ h2 S t hT i).mono hσ
  perturbationVelocity ν hν δ hδ S t hT ψ hψ x hx hxR := by
    obtain ⟨h1, h2⟩ := le_and_le_inv_of_le h₀ hle hν hδ
    have hσ := mul_sigma_le (γ := γ) hK h₀ h1 hT.history.toIsSupportedHistory.delta_pos
    exact (h.perturbationVelocity ν h1 δ h2 S t hT ψ hψ x hx hxR).mono hσ hx.1.le hx.2.le
  perturbationVelocityHolder ν hν δ hδ S t hT ψ hψ x hx z hz hxR hzR := by
    obtain ⟨h1, h2⟩ := le_and_le_inv_of_le h₀ hle hν hδ
    have hσ := mul_sigma_le (γ := γ) hK h₀ h1 hT.history.toIsSupportedHistory.delta_pos
    exact (h.perturbationVelocityHolder ν h1 δ h2 S t hT ψ hψ x hx z hz hxR hzR).mono hσ

/-- **`InnerComparisons` with common constants**, for `γ ≤ 1/32`: the fields proved from
`P.Spec` and the certificates (`exists_lowerComparisons`,
`exists_remainderComparisons`, `exists_strainComparison`, the velocity comparisons
`exists_remainderVelocityComparison`, `exists_perturbationVelocityComparison`,
`exists_profileVelocityComparison` and their Hölder forms, `exists_farXiComparison`,
`exists_modeSourceComparison`), `residual` and `coupling` from `exists_residualComparison` and
`exists_couplingComparison`, and `finiteRank` from `exists_finiteRankComparison`, with the sum of
the constants and the sum of the thresholds. -/
theorem exists_innerComparisons (hP : P.Spec) (C : Certificates P D B)
    (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ InnerComparisons P D B χ ν₂ K ν₁ γ := by
  obtain ⟨K₁, n₁, hK₁, hn₁, hlow, -⟩ :=
    exists_lowerComparisons (χ := χ) (B := B) (ν₂ := ν₂) (γ := γ) hP C
  obtain ⟨K₂, n₂, hK₂, hn₂, hrc⟩ :=
    exists_remainderComparisons (B := B) (χ := χ) (ν₂ := ν₂) (γ := γ) hP C
  obtain ⟨K₃, n₃, hK₃, hn₃, hstr⟩ :=
    exists_strainComparison (χ := χ) (ν₂ := ν₂) (γ := γ) hP C
  obtain ⟨K₄, n₄, hK₄, hn₄, hrv⟩ :=
    exists_remainderVelocityComparison (B := B) (χ := χ) (ν₂ := ν₂) hP C hγ
  obtain ⟨K₅, n₅, hK₅, hn₅, hpv⟩ :=
    exists_perturbationVelocityComparison (χ := χ) (ν₂ := ν₂) hP C hγ
  obtain ⟨K₆, n₆, hK₆, hn₆, hprv⟩ :=
    exists_profileVelocityComparison (D := D) (χ := χ) (ν₂ := ν₂) hP hγ
  obtain ⟨K₇, n₇, hK₇, hn₇, hrvh⟩ :=
    exists_remainderVelocityHolderComparison (χ := χ) (ν₂ := ν₂) (γ := γ) hP C
  obtain ⟨K₈, n₈, hK₈, hn₈, hprvh⟩ := exists_profileVelocityHolderComparison (D := D) (B := B)
    (χ := χ) (ν₂ := ν₂) hP (hγ.trans (by norm_num))
  obtain ⟨K₉, n₉, hK₉, hn₉, hfx⟩ :=
    exists_farXiComparison (χ := χ) (ν₂ := ν₂) hP C hγ
  obtain ⟨K₁₀, n₁₀, hK₁₀, hn₁₀, hms⟩ :=
    exists_modeSourceComparison (χ := χ) (ν₂ := ν₂) (γ := γ) hP C
  obtain ⟨K₁₁, n₁₁, hK₁₁, hn₁₁, hpvh⟩ :=
    exists_perturbationVelocityHolderComparison (χ := χ) (ν₂ := ν₂) (γ := γ) hP C
  obtain ⟨K₁₂, n₁₂, hK₁₂, hn₁₂, hres⟩ :=
    exists_residualComparison (D := D) (χ := χ) (ν₂ := ν₂) hP B hγ
  obtain ⟨K₁₃, n₁₃, hK₁₃, hn₁₃, hcpl⟩ :=
    exists_couplingComparison (χ := χ) (ν₂ := ν₂) hP C hγ
  obtain ⟨K₁₄, n₁₄, hK₁₄, hn₁₄, hfr⟩ :=
    exists_finiteRankComparison (χ := χ) (ν₂ := ν₂) hP C hγ
  set K := K₁ + K₂ + K₃ + K₄ + K₅ + K₆ + K₇ + K₈ + K₉ + K₁₀ + K₁₁ + K₁₂ + K₁₃ + K₁₄
    with hKdef
  set ν₁ := n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ + n₈ + n₉ + n₁₀ + n₁₁ + n₁₂ + n₁₃ + n₁₄
    with hνdef
  have p₁ : 0 < n₁ := one_pos.trans_le hn₁
  have p₂ : 0 < n₂ := one_pos.trans_le hn₂
  have p₃ : 0 < n₃ := one_pos.trans_le hn₃
  have p₄ : 0 < n₄ := one_pos.trans_le hn₄
  have p₅ : 0 < n₅ := one_pos.trans_le hn₅
  have p₆ : 0 < n₆ := one_pos.trans_le hn₆
  have p₇ : 0 < n₇ := one_pos.trans_le hn₇
  have p₈ : 0 < n₈ := one_pos.trans_le hn₈
  have p₉ : 0 < n₉ := one_pos.trans_le hn₉
  have p₁₀ : 0 < n₁₀ := one_pos.trans_le hn₁₀
  have p₁₁ : 0 < n₁₁ := one_pos.trans_le hn₁₁
  have p₁₂ : 0 < n₁₂ := hn₁₂
  have p₁₃ : 0 < n₁₃ := hn₁₃
  have p₁₄ : 0 < n₁₄ := hn₁₄
  have k₁ : K₁ ≤ K := by linarith
  have l₁ : n₁ ≤ ν₁ := by linarith
  have k₂ : K₂ ≤ K := by linarith
  have l₂ : n₂ ≤ ν₁ := by linarith
  have k₃ : K₃ ≤ K := by linarith
  have l₃ : n₃ ≤ ν₁ := by linarith
  have k₄ : K₄ ≤ K := by linarith
  have l₄ : n₄ ≤ ν₁ := by linarith
  have k₅ : K₅ ≤ K := by linarith
  have l₅ : n₅ ≤ ν₁ := by linarith
  have k₆ : K₆ ≤ K := by linarith
  have l₆ : n₆ ≤ ν₁ := by linarith
  have k₇ : K₇ ≤ K := by linarith
  have l₇ : n₇ ≤ ν₁ := by linarith
  have k₈ : K₈ ≤ K := by linarith
  have l₈ : n₈ ≤ ν₁ := by linarith
  have k₉ : K₉ ≤ K := by linarith
  have l₉ : n₉ ≤ ν₁ := by linarith
  have k₁₀ : K₁₀ ≤ K := by linarith
  have l₁₀ : n₁₀ ≤ ν₁ := by linarith
  have k₁₁ : K₁₁ ≤ K := by linarith
  have l₁₁ : n₁₁ ≤ ν₁ := by linarith
  have k₁₂ : K₁₂ ≤ K := by linarith
  have l₁₂ : n₁₂ ≤ ν₁ := by linarith
  have k₁₃ : K₁₃ ≤ K := by linarith
  have l₁₃ : n₁₃ ≤ ν₁ := by linarith
  have k₁₄ : K₁₄ ≤ K := by linarith
  have l₁₄ : n₁₄ ≤ ν₁ := by linarith
  refine ⟨K, ν₁, by linarith, by linarith, ?_⟩
  exact {
    lower ν hν δ hδ S t hT i := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₁ l₁ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₁ p₁ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (hlow ν h1 δ h2 S t hT i).mono hσ
    source ν hν δ hδ S t hT := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₂ l₂ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₂ p₂ h1 hT.history.toIsSupportedHistory.delta_pos
      exact ((hrc ν h1 δ h2 S t hT).1).trans (ENNReal.ofReal_le_ofReal hσ)
    linearModes ν hν δ hδ S t hT i := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₂ l₂ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₂ p₂ h1 hT.history.toIsSupportedHistory.delta_pos
      exact ((hrc ν h1 δ h2 S t hT).2.1 i).trans hσ
    remainderStrain ν hν δ hδ S t hT := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₂ l₂ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₂ p₂ h1 hT.history.toIsSupportedHistory.delta_pos
      exact ((hrc ν h1 δ h2 S t hT).2.2).trans hσ
    residual ν hν δ hδ S t hT i := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₁₂ l₁₂ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₁₂ p₁₂ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (hres ν h1 δ h2 S t hT i).mono hσ
    coupling ν hν δ hδ S t hT ψ₁ hψ₁ i := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₁₃ l₁₃ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₁₃ p₁₃ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (hcpl ν h1 δ h2 S t hT ψ₁ hψ₁ i).mono hσ
    profileVelocity ν hν δ hδ S t hT := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₆ l₆ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₆ p₆ h1 hT.history.toIsSupportedHistory.delta_pos
      exact ⟨fun x hx hxR ↦ ((hprv ν h1 δ h2 S t hT).1 x hx hxR).mono hσ hx.1.le hx.2.le, (hprv ν h1
        δ h2 S t hT).2.trans hσ⟩
    profileVelocityHolder ν hν δ hδ S t hT x hx z hz hxR hzR := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₈ l₈ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₈ p₈ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (hprvh ν h1 δ h2 S t hT x hx z hz hxR hzR).mono hσ
    remainderVelocity ν hν δ hδ S t hT ψ₁ hψ₁ x hx hxR := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₄ l₄ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₄ p₄ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (hrv ν h1 δ h2 S t hT ψ₁ hψ₁ x hx hxR).mono hσ hx.1.le hx.2.le
    remainderVelocityHolder ν hν δ hδ S t hT ψ₁ hψ₁ x hx z hz hxR hzR := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₇ l₇ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₇ p₇ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (hrvh ν h1 δ h2 S t hT ψ₁ hψ₁ x hx z hz hxR hzR).mono hσ
    farXi ν hν δ hδ S t hT x hx hxν ρ hρ := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₉ l₉ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₉ p₉ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (hfx ν h1 δ h2 S t hT x hx hxν ρ hρ).trans hσ
    modeSource ν hν δ hδ S t hT := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₁₀ l₁₀ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₁₀ p₁₀ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (hms ν h1 δ h2 S t hT).trans (ENNReal.ofReal_le_ofReal hσ)
    strain ν hν δ hδ S t hT := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₃ l₃ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₃ p₃ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (hstr ν h1 δ h2 S t hT).trans hσ
    finiteRank ν hν δ hδ S t hT i := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₁₄ l₁₄ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₁₄ p₁₄ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (hfr ν h1 δ h2 S t hT i).mono hσ
    perturbationVelocity ν hν δ hδ S t hT ψ hψ x hx hxR := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₅ l₅ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₅ p₅ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (hpv ν h1 δ h2 S t hT ψ hψ x hx hxR).mono hσ hx.1.le hx.2.le
    perturbationVelocityHolder ν hν δ hδ S t hT ψ hψ x hx z hz hxR hzR := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₁₁ l₁₁ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₁₁ p₁₁ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (hpvh ν h1 δ h2 S t hT ψ hψ x hx z hz hxR hzR).mono hσ }

/-- **The strain pairings of `∂ₜ⁺W₁ - T^B`**, Part I, Section 6.4.9, for `γ ≤ 1/32`: from
`P.Spec` and the certificate bundle, at every bootstrap time of `(0, T₀)` and for every pair of
half-plane streams `ψ₁` of `ω₁` and `ψ` of `ω`, the integrands `f_* (∂ₜ⁺W₁ⱼ - T^B_j)`, `j = ω, η`,
are integrable on the quadrant and their strain pairings with `χ_ode` and `1` are at most `K σ`: the
comparison behind `StrainForcingBounds` (`exists_strainForcingBounds`). It is
`InnerComparisons.exists_strainForcingComparison` for the comparisons of
`exists_innerComparisons`. -/
theorem exists_strainForcingComparison (hP : P.Spec) (C : Certificates P D B)
    (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 0 < ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ →
      ∀ (S : SplitHistory) (t : ℝ), S.IsBootstrapTime P D χ ν B ν₂ δ t → t ∈ Ioo 0 S.horizon →
      ∀ ψ₁ ψ : ℝ^2 → ℝ, IsHalfPlaneStream (S.remainder t).omega ψ₁ →
        IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
        (∀ j : Fin 2, IntegrableOn (fun x ↦ strainKernel x *
          ((S.remainderDeriv P D χ ν t).component j.castSucc x -
            P.modifiedTendency D.approx (S.remainder t) (S.perturbation P χ ν t)
              (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t) ψ₁ ψ
              j.castSucc x)) quadrant) ∧
        ∀ q : ℝ^2 → ℝ, (q = odeCutoff ∨ q = 1) → ∀ j : Fin 2,
          4 / Real.pi * |strainPairing q (fun x ↦
            (S.remainderDeriv P D χ ν t).component j.castSucc x -
              P.modifiedTendency D.approx (S.remainder t) (S.perturbation P χ ν t)
                (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t)
                ψ₁ ψ j.castSucc x)| ≤ K * (δ + ν ^ (-γ)) := by
  obtain ⟨K, ν₁, hK, hν₁, IC⟩ :=
    exists_innerComparisons (χ := χ) (ν₂ := ν₂) hP C hγ
  exact IC.exists_strainForcingComparison hP C hγ hK (one_pos.trans_le hν₁)

/-- **`InnerComparisons` and `OnePointComparisons` with common constants**, for `γ ≤ 1/32`:
`InnerComparisons` from `exists_innerComparisons`; of `OnePointComparisons`, the
velocity-term difference `finiteRankVelocity` from its two near-origin halves
(`InnerComparisons.exists_finiteRankVelocity_of_parts` with
`exists_isVelocityStrainClose_remainder` and `exists_isVelocityStrainClose_finiteRankPart`) and
its axis form from it
(`exists_finiteRankVelocityAxis`), the ranges of the modes from the certificates
(`exists_abs_modeRange_mul_le`), `farXiProfile` from `exists_farXiProfileComparison`, and
`planarTables` from the relaxed tables (`exists_planarTables`). -/
theorem exists_onePointComparisons (hP : P.Spec) (C : Certificates P D B)
    (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ InnerComparisons P D B χ ν₂ K ν₁ γ ∧
      OnePointComparisons P D B χ ν₂ K ν₁ γ := by
  obtain ⟨K₀, n₀, hK₀, hn₀, IC⟩ := exists_innerComparisons (χ := χ) (ν₂ := ν₂) hP C hγ
  have p₀ : 0 < n₀ := one_pos.trans_le hn₀
  obtain ⟨K₁, n₁, r₁, hK₁, hn₁, hr₁, hrem⟩ :=
    exists_isVelocityStrainClose_remainder (B := B) (χ := χ) (ν₂ := ν₂) (γ := γ) hP C
  obtain ⟨K₂, n₂, r₂, hK₂, hn₂, hr₂, hmode⟩ :=
    exists_isVelocityStrainClose_finiteRankPart (B := B) (χ := χ) (ν₂ := ν₂) (γ := γ) hP C
  obtain ⟨K₃, n₃, hK₃, hn₃, hfv⟩ := IC.exists_finiteRankVelocity_of_parts hP C hK₀ p₀ hK₁ hK₂
    (add_pos hn₁ hn₂) (lt_min hr₁ hr₂)
    (fun ν hν δ hδ S t hT ψ hψ x hx hxr ↦ by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le hn₁ (by linarith) hν hδ
      exact hrem ν h1 δ h2 S t hT ψ hψ x hx (hxr.trans_le (min_le_left _ _)))
    (fun ν hν δ hδ S t hT x hx hxr ↦ by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le hn₂ (by linarith) hν hδ
      exact hmode ν h1 δ h2 S t hT x hx (hxr.trans_le (min_le_right _ _)))
  have p₃ : 0 < n₃ := one_pos.trans_le hn₃
  obtain ⟨K₄, hK₄, hfva⟩ := exists_finiteRankVelocityAxis C hK₃ p₃.le
    (fun ν hν δ hδ S t hT ψ hψ x hx hxS ↦ by
      simpa only [PerturbationState.component_zero] using
        (hfv ν hν δ hδ S t hT ψ hψ 0 x ⟨hx, fun h ↦ absurd h (by decide)⟩ hxS).1)
  obtain ⟨K₅, hK₅, hmr⟩ := exists_abs_modeRange_mul_le hP C
  obtain ⟨K₆, n₆, hK₆, hn₆, hfxp⟩ :=
    exists_farXiProfileComparison (χ := χ) (ν₂ := ν₂) hP C hγ
  have p₆ : 0 < n₆ := one_pos.trans_le hn₆
  obtain ⟨K₇, n₇, hK₇, hn₇, hpt⟩ := exists_planarTables (χ := χ) (ν₂ := ν₂) (γ := γ) hP C
  have p₇ : 0 < n₇ := one_pos.trans_le hn₇
  set K := K₀ + K₃ + K₄ + K₅ + K₆ + K₇ with hKdef
  set ν₁ := n₀ + n₃ + n₆ + n₇ with hνdef
  have k₀ : K₀ ≤ K := by linarith
  have k₃ : K₃ ≤ K := by linarith
  have k₄ : K₄ ≤ K := by linarith
  have k₅ : K₅ ≤ K := by linarith
  have k₆ : K₆ ≤ K := by linarith
  have k₇ : K₇ ≤ K := by linarith
  have l₀ : n₀ ≤ ν₁ := by linarith
  have l₃ : n₃ ≤ ν₁ := by linarith
  have l₆ : n₆ ≤ ν₁ := by linarith
  have l₇ : n₇ ≤ ν₁ := by linarith
  have IC' := IC.mono p₀ k₀ l₀
  refine ⟨K, ν₁, by linarith, by linarith, IC', ?_⟩
  exact {
    finiteRankVelocity ν hν δ hδ S t hT ψ hψ i x hx hxS := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₃ l₃ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₃ p₃ h1 hT.history.toIsSupportedHistory.delta_pos
      obtain ⟨e1, e2⟩ := hfv ν h1 δ h2 S t hT ψ hψ i x hx hxS
      exact ⟨e1.trans hσ, e2.trans hσ⟩
    finiteRankVelocityAxis ν hν δ hδ S t hT ψ hψ x hx hxS := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₃ l₃ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₄ p₃ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (hfva ν h1 δ h2 S t hT ψ hψ x hx hxS).trans hσ
    modeRange i j x hx := by
      obtain ⟨e1, e2, e3⟩ := hmr i j x hx
      exact ⟨e1.trans k₅, e2.trans k₅, e3.trans k₅⟩
    farXiProfile ν hν δ hδ S t hT x hx hxν hxS ρ hρ := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₆ l₆ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₆ p₆ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (hfxp ν h1 δ h2 S t hT x hx hxν hxS ρ hρ).trans hσ
    planarTables ν hν δ hδ S t hT ψ hψ x hx hxS := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₇ l₇ hν hδ
      have hδ0 := hT.history.toIsSupportedHistory.delta_pos
      have hσ := mul_sigma_le (γ := γ) k₇ p₇ h1 hδ0
      have hσ0 : 0 ≤ K₇ * (δ + ν ^ (-γ)) :=
        mul_nonneg hK₇ (add_nonneg hδ0.le (Real.rpow_nonneg (p₇.le.trans h1) _))
      exact (hpt ν h1 δ h2 S t hT ψ hψ x hx).scaleState_mono hx (by linarith)
        (by linarith) }

/-- Obtain the seven perturbative terms on a common cylinder, without using either
unsigned planar forcing comparison. The constant and radius can exceed prescribed floors. -/
theorem exists_twoPointDiscrepancies (hP : P.Spec) (C : Certificates P D B)
    (hγ : γ ≤ 1 / 32) (ζ : ℝ^2 → ℝ) (w : ℝ^2 → ℝ^2) {Klo nlo : ℝ}
    (hKlo : 0 ≤ Klo) (hnlo : 1 ≤ nlo) :
    ∃ K n, Klo ≤ K ∧ nlo ≤ n ∧ 4 * B.spaceTime.support < n ∧
      TwoPointDiscrepancies P D B χ ν₂ ζ w K n γ := by
  obtain ⟨K₀, n₀, hK₀, hn₀, IC, OC⟩ :=
    exists_onePointComparisons (χ := χ) (ν₂ := ν₂) hP C hγ
  have p₀ : 0 < n₀ := one_pos.trans_le hn₀
  obtain ⟨MF, -, hF⟩ := exists_holder_modeRange_le hP C
  obtain ⟨KW, nW, hKW, hnW, hW⟩ :=
    exists_finiteRankVelocityHolder (B := B) (χ := χ) (ν₂ := ν₂) hP C hγ
  have IC' := IC.mono p₀ (show K₀ ≤ K₀ + KW by linarith) (show n₀ ≤ n₀ + nW by linarith)
  obtain ⟨K₁, n₁, hK₁, hn₁, htend⟩ := IC'.exists_tendencyComparison hP C (by linarith)
    (by linarith) (fun i j x hx z hz _ ↦ hF i j x hx z hz)
    (fun ν hν δ hδ S t hT ψ hψ j q hq hq1 hq2 ↦ by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le hnW (by linarith) hν hδ
      have hσ := mul_sigma_le (γ := γ) (show KW ≤ K₀ + KW by linarith) hnW h1
        hT.history.toIsSupportedHistory.delta_pos
      exact (hW ν h1 δ h2 S t hT ψ hψ j q hq hq1 hq2).trans hσ)
  obtain ⟨K₂, n₂, hK₂, hn₂, htp⟩ := IC.exists_tendencyPointComparison OC hP C hK₀ hn₀
  obtain ⟨K₃, n₃, hK₃, hn₃, hvel⟩ :=
    exists_velocityDifferenceComparison (χ := χ) (ν₂ := ν₂) hP C hγ
  obtain ⟨K₄, n₄, hK₄, hn₄, hgr⟩ := exists_gapRateComparison (χ := χ) (ν₂ := ν₂) hP C hγ
  obtain ⟨K₅, n₅, hK₅, hn₅, hgrm⟩ :=
    exists_gapRateMixedComparison (χ := χ) (ν₂ := ν₂) hP C hγ ζ w
  obtain ⟨K₆, n₆, hK₆, hn₆, htr⟩ := exists_transportComparison (χ := χ) (ν₂ := ν₂) hP C hγ
  obtain ⟨K₇, n₇, hK₇, hn₇, htail⟩ := exists_planarTailComparison (χ := χ) (ν₂ := ν₂) hP C hγ
  set K := K₁ + K₂ + K₃ + K₄ + K₅ + K₆ + K₇ + Klo with hKdef
  set ν₁ := n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ + nlo + (4 * |B.spaceTime.support| + 1)
    with hνdef
  have hL := le_abs_self B.spaceTime.support
  have p₁ : 0 < n₁ := one_pos.trans_le hn₁
  have p₂ : 0 < n₂ := one_pos.trans_le hn₂
  have p₃ : 0 < n₃ := one_pos.trans_le hn₃
  have p₄ : 0 < n₄ := one_pos.trans_le hn₄
  have p₅ : 0 < n₅ := one_pos.trans_le hn₅
  have p₆ : 0 < n₆ := one_pos.trans_le hn₆
  have p₇ : 0 < n₇ := one_pos.trans_le hn₇
  have hL0 := abs_nonneg B.spaceTime.support
  have k₁ : K₁ ≤ K := by linarith
  have k₂ : K₂ ≤ K := by linarith
  have k₃ : K₃ ≤ K := by linarith
  have k₄ : K₄ ≤ K := by linarith
  have k₅ : K₅ ≤ K := by linarith
  have k₆ : K₆ ≤ K := by linarith
  have k₇ : K₇ ≤ K := by linarith
  have l₁ : n₁ ≤ ν₁ := by linarith
  have l₂ : n₂ ≤ ν₁ := by linarith
  have l₃ : n₃ ≤ ν₁ := by linarith
  have l₄ : n₄ ≤ ν₁ := by linarith
  have l₅ : n₅ ≤ ν₁ := by linarith
  have l₆ : n₆ ≤ ν₁ := by linarith
  have l₇ : n₇ ≤ ν₁ := by linarith
  refine ⟨K, ν₁, by linarith, by linarith, by linarith, ?_⟩
  exact {
    gapRate ν hν δ hδ S t hT ψ hψ j q hq hqS hq1 hq2 := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₄ l₄ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₄ p₄ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (hgr ν h1 δ h2 S t hT ψ hψ j q hq hqS hq1 hq2).trans hσ
    gapRateMixed r hζ hr hw ν hν δ hδ S t hT ψ hψ j q hq hqS hqR := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₅ l₅ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₅ p₅ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (hgrm r hζ hr hw ν h1 δ h2 S t hT ψ hψ j q hq hqS hqR).trans hσ
    transport ν hν δ hδ S t hT ψ hψ j q hq hqS hq1 hq2 := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₆ l₆ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₆ p₆ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (htr ν h1 δ h2 S t hT ψ hψ j q hq hqS hq1 hq2).trans hσ
    tendency ν hν δ hδ S t hT ψ hψ j q hq hqS hq1 hq2 := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₁ l₁ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₁ p₁ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (htend ν h1 δ h2 S t hT ψ hψ j q hq hqS hq1 hq2).trans hσ
    velocity ν hν δ hδ S t hT ψ hψ y hy hyS := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₃ l₃ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₃ p₃ h1 hT.history.toIsSupportedHistory.delta_pos
      obtain ⟨e1, e2⟩ := hvel ν h1 δ h2 S t hT ψ hψ y hy hyS
      exact ⟨e1.trans (mul_le_mul_of_nonneg_right hσ hy.1.le),
        e2.trans (mul_le_mul_of_nonneg_right hσ hy.2.le)⟩
    tendencyPoint ν hν δ hδ S t hT ψ hψ j y hy hyS := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₂ l₂ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₂ p₂ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (htp ν h1 δ h2 S t hT ψ hψ j y hy hyS).trans hσ
    planarTail ν hν δ hδ S t hT ψ₁ ψ hψ₁ hψ j y hy hyR := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₇ l₇ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₇ p₇ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (htail ν h1 δ h2 S t hT ψ₁ ψ hψ₁ hψ j y hy hyR).trans hσ }

/-- **`TwoPointComparisons` with common constants**, for `γ ≤ γ₀ = farPairExponent` and any cutoff
`ζ` and far field `w` (the field `gapRateMixed` carries the premises on them): `velocity`,
`gapRate`, `gapRateMixed`, `transport` and `planarTail` from the certificates
(`exists_velocityDifferenceComparison`, `exists_gapRateComparison`,
`exists_gapRateMixedComparison`, `exists_transportComparison`, `exists_planarTailComparison`),
`tendencyPoint` from `InnerComparisons` and `OnePointComparisons`
(`InnerComparisons.exists_tendencyPointComparison`), `tendency` from `InnerComparisons`, the Hölder
bound of the ranges of the modes (`exists_holder_modeRange_le`) and the Hölder form of the
finite-rank velocity comparison (`exists_finiteRankVelocityHolder`), through
`InnerComparisons.exists_tendencyComparison`, `planar` from the
relaxed Hölder tables (`exists_twoPointPlanar`), and `far` from the velocity regularity of the far
pairs (`exists_twoPointFar`, with `ν^{-γ₀} ≤ ν^{-γ}` for `ν ≥ 1`). The threshold also exceeds
`4 L`, as `isTwoPointBound` needs. -/
theorem exists_twoPointComparisons (hP : P.Spec) (C : Certificates P D B)
    (hγf : γ ≤ farPairExponent) (ζ : ℝ^2 → ℝ) (w : ℝ^2 → ℝ^2) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ 4 * B.spaceTime.support < ν₁ ∧
      TwoPointComparisons P D B χ ν₂ ζ w K ν₁ γ := by
  have hγ : γ ≤ 1 / 32 := hγf.trans (by norm_num [farPairExponent, growExponent])
  obtain ⟨K₈, n₈, hK₈, hn₈, hpl⟩ := exists_twoPointPlanar (χ := χ) (ν₂ := ν₂) (γ := γ) hP C
  have p₈ : 0 < n₈ := one_pos.trans_le hn₈
  obtain ⟨K₉, n₉, hK₉, hn₉, hfar⟩ := exists_twoPointFar (χ := χ) (ν₂ := ν₂) hP C
  obtain ⟨K, ν₁, hK, hn, hL, hd⟩ := exists_twoPointDiscrepancies (χ := χ) (ν₂ := ν₂) hP C hγ ζ w
    (add_nonneg hK₈ hK₉) (show 1 ≤ n₈ + n₉ by linarith)
  have k₈ : K₈ ≤ K := by linarith
  have k₉ : K₉ ≤ K := by linarith
  have l₈ : n₈ ≤ ν₁ := by linarith
  have l₉ : n₉ ≤ ν₁ := by linarith
  have hν₁ : 1 ≤ ν₁ := by linarith
  refine ⟨K, ν₁, by linarith, hν₁, hL, ?_⟩
  exact {
    toTwoPointDiscrepancies := hd
    planar ν hν δ hδ S t hT ψ₁ ψ hψ₁ hψ j q hq hqS hqν := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₈ l₈ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₈ p₈ h1 hT.history.toIsSupportedHistory.delta_pos
      exact (hpl ν h1 δ h2 S t hT ψ₁ ψ hψ₁ hψ j q hq hqν).trans (add_le_add le_rfl hσ)
    far ν hν δ hδ S t hT ψ₁ ψ hψ₁ hψ j hj q hq hqS hqν := by
      obtain ⟨h1, h2⟩ := le_and_le_inv_of_le hn₉ l₉ hν hδ
      have hσ := mul_sigma_le (γ := γ) k₉ hn₉ h1 hT.history.toIsSupportedHistory.delta_pos
      have hr : ν ^ (-farPairExponent) ≤ ν ^ (-γ) :=
        Real.rpow_le_rpow_of_exponent_le (hν₁.trans hν) (neg_le_neg hγf)
      exact (hfar ν h1 δ h2 S t hT ψ₁ ψ hψ₁ hψ j hj q hq hqS hqν).trans (add_le_add le_rfl
        ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) hK₉).trans hσ)) }

/-- One threshold and error constant for the thirteen non-Hölder estimates, obtained
without using the planar or far two-point comparison. -/
theorem exists_nonHolderComponentEstimates (hP : P.Spec) (C : Certificates P D B)
    (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 32) {Klo nlo : ℝ} (hKlo : 0 ≤ Klo) :
    ∃ K n, Klo ≤ K ∧ nlo ≤ n ∧ 4 * B.spaceTime.support < n ∧
      ∀ ν, n ≤ ν → ∀ δ, δ ≤ n⁻¹ → ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ →
      ∀ c : EnergyComponent, (∀ j, c ≠ .holder j) → ∃ a F, S.IsComponentEstimate P B χ ν c a F
        (K * (δ + ν ^ (-γ))) := by
  obtain ⟨K₁, n₁, hK₁, hn₁, IC, OC⟩ :=
    exists_onePointComparisons (χ := χ) (ν₂ := ν₂) hP C hγ
  have p₁ : 0 < n₁ := one_pos.trans_le hn₁
  obtain ⟨hd, ha, hg⟩ := IC.activeBounds OC hP C hK₁ p₁
  obtain ⟨Kc, nc, hKc, hnc, hcmp⟩ :=
    exists_strainForcingComparison (χ := χ) (ν₂ := ν₂) hP C hγ
  obtain ⟨Ks, ns, hKs, hns, hSF⟩ := exists_strainForcingBounds (χ := χ) (ν₂ := ν₂) hP C
    (hγ.trans (by norm_num)) hKc hnc
    (fun ν hν δ hδ S t hT ht ψ₁ ψ hψ₁ hψ ↦ (hcmp ν hν δ hδ S t hT ht ψ₁ ψ hψ₁ hψ).2)
    (fun ν hν δ hδ S t hT ht ψ₁ ψ hψ₁ hψ ↦ (hcmp ν hν δ hδ S t hT ht ψ₁ ψ hψ₁ hψ).1)
  obtain ⟨K₃, n₃, hK₃, hn₃, hsc⟩ := exists_hasScalarEvolution_isScalarBound hP C χ ν₂ hγ0
    (hγ.trans (by norm_num)) hKs hns hSF
  have p₃ : 0 < n₃ := one_pos.trans_le hn₃
  let K := max Klo (max (onePointError P D B K₁) K₃)
  let n := max nlo (max n₁ (max n₃ (4 * B.spaceTime.support + 1)))
  have l₁ : n₁ ≤ n := (le_max_left ..).trans (le_max_right ..)
  have l₃ : n₃ ≤ n := ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  have hL : 4 * B.spaceTime.support < n := (lt_add_one _).trans_le
    (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..))
  refine ⟨K, n, le_max_left .., le_max_left .., hL, ?_⟩
  intro ν hν δ hδ S hS
  obtain ⟨hl₁, hr₁⟩ := le_and_le_inv_of_le p₁ l₁ hν hδ
  obtain ⟨hl₃, hr₃⟩ := le_and_le_inv_of_le p₃ l₃ hν hδ
  have hν0 := p₁.trans_le hl₁
  have hσ₁ := mul_sigma_le (γ := γ) (K := onePointError P D B K₁) (K' := K)
    ((le_max_left ..).trans (le_max_right ..))
    p₁ hl₁ hS.toIsSupportedHistory.delta_pos
  have hσ₃ := mul_sigma_le (γ := γ) (K := K₃) (K' := K) ((le_max_right ..).trans (le_max_right ..))
    p₃ hl₃ hS.toIsSupportedHistory.delta_pos
  obtain ⟨G, hG, hGb⟩ := hsc ν hl₃ δ hr₃ S hS
  exact hS.nonHolderEstimate_of_forcings hP C (hL.trans_le hν) hν0
    (mul_nonneg (hKlo.trans (le_max_left ..)) (add_nonneg hS.toIsSupportedHistory.delta_pos.le
      (Real.rpow_nonneg hν0.le _))) (fun i ↦ (hd ν hl₁ δ hr₁ S hS i).mono hσ₁)
    ((ha ν hl₁ δ hr₁ S hS).mono hσ₁) (fun i ↦ (hg ν hl₁ δ hr₁ S hS i).mono hσ₁)
    ⟨G, hG, fun k ↦ (hGb k).mono hσ₃⟩

/-- **The bootstrap estimates of 3D Euler**, Part I, Sections 6.4.4-6.5, for
`0 < γ ≤ farPairExponent`: from `P.Spec` and the certificate bundle there are `C₁` and `ν₁ ≥ 1`
with `BootstrapEstimates`.
The inner estimate is `innerEstimate_of_forcingBounds` with `γ₀ = γ`, the ball cutoff `ζ` of radii
`1/1024`, `1/512` and the far field `w = c̄_l x` of the Hölder components: the seven active bounds
from `InnerComparisons.activeBounds`, the three two-point bounds from
`TwoPointComparisons.isTwoPointBound`, the six scalars from
`exists_hasScalarEvolution_isScalarBound` with the strain forcing bounds of
`exists_strainForcingBounds`, all with the largest of their error constants. This is the
theorem of step 4: with it the energy estimates of Part I, Sections 6.4.4-6.4.9 are proved and
are not hypotheses of the Euler theorems. -/
theorem exists_bootstrapEstimates (hP : P.Spec) (C : Certificates P D B)
    (hγ0 : 0 < γ) (hγf : γ ≤ farPairExponent) :
    ∃ C₁ ν₁, 1 ≤ ν₁ ∧ BootstrapEstimates P D B χ ν₂ C₁ ν₁ γ := by
  have hγ : γ ≤ 1 / 32 := hγf.trans (by norm_num [farPairExponent, growExponent])
  obtain ⟨ζ, hζ, -⟩ := exists_isBallCutoff (E := ℝ^2) (by norm_num : (0 : ℝ) < 1 / 1024)
    (by norm_num : (1 : ℝ) / 1024 < 1 / 512)
  obtain ⟨K₂, n₂, hK₂, hn₂, hL₂, TC⟩ :=
    exists_twoPointComparisons (χ := χ) (ν₂ := ν₂) hP C hγf ζ fun x ↦ P.spatialRate • x
  have p₂ : 0 < n₂ := one_pos.trans_le hn₂
  have hh := TC.isTwoPointBound hP C hK₂ p₂ hL₂ hζ le_rfl (fun _ _ ↦ rfl) fun _ _ ↦ 0
  obtain ⟨K, n, hK, hn, hL, hother⟩ := exists_nonHolderComponentEstimates (χ := χ) (ν₂ := ν₂) hP C
    hγ0 hγ (Klo := max 0 (twoPointConstant K₂)) (nlo := n₂) (le_max_left ..)
  have hn' := hn₂.trans hn
  have hK' := (le_max_left ..).trans hK
  refine ⟨_, n, hn', ⟨innerEstimate_of_componentEstimates (γ₀ := γ) le_rfl hK' hn' ?_⟩⟩
  intro ν hν δ hδ S hS c
  by_cases hc : ∃ j, c = .holder j
  · obtain ⟨j, rfl⟩ := hc
    obtain ⟨h1, h2⟩ := le_and_le_inv_of_le p₂ hn hν hδ
    have hp := p₂.trans_le h1
    have hd := hS.toIsSupportedHistory.delta_pos
    exact ⟨_, _, hS.isComponentEstimate_holder hP C (hL.trans_le hν) hp hζ (by norm_num)
      (by norm_num) (lipschitzWith_smul P.spatialRate) (fun x _ hx ↦ by simp [hx])
      (fun x hx ↦ by simp [hx]) (fun _ _ ↦ 0) j (mul_nonneg hK' (add_nonneg hd.le
        (Real.rpow_nonneg hp.le _))) ((hh ν h1 δ h2 S hS j).mono
          (mul_sigma_le ((le_max_right ..).trans hK) p₂ h1 hd))⟩
  · exact hother ν hν δ hδ S hS c (fun j hj ↦ hc ⟨j, hj⟩)

end Euler.BoundaryBlowup
