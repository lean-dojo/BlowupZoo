/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.Rate
public import EulerBlowup.Boundary.Velocity.RescaledVelocityEstimates
public import PDE.Analysis.Calculus.Radial.AngularHessian
public import EulerBlowup.Boundary.Stability.HistoryRegularity
public import EulerBlowup.Boundary.Stability.FarField
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The velocity and the outer forcing of a bootstrap history in the far field

## Motivation

How fast does the velocity of the full solution decay beyond the circle `|x| = ν/2`, and how
large is the forcing of the outer equation of `ξ₁` there? This module proves the analytic
estimates (6.97) and (6.100)-(6.101) behind Proposition 6.15 of Chen and Hou, Part I, on the
active support of a bootstrap history of 3D Euler, with constants fixed before `ν` (step 4 of
the Euler outline; questions `bb-steps` and `bb-euler`).

## The idea

The rescaled velocity `u_tot` of the full solution satisfies
`|∇u_tot| + |u_tot,0/x₀| + |u_tot,1/x₁| ≲ ⟨x⟩^{-1/32}`. The total vorticity is
`ω_tot = ω̄₀ + ω₁ + ω̂₂`; the truncated profile `ω̄₀`, the energy component `ω₁` (through
`E_{4,m}`) and the finite-rank part `ω̂₂` (through `FiniteRankVorticityBound`) lie in the weighted
class `‖w₂ f‖_{X₁} < ∞`, `|f(y)| ≲ |y|`, `w₂ = |x|²/(1 + |x|²)`, and the 3D velocity estimate of
that class (6.61b) applies inside the radius `R₄ = (4⁴ C_l)⁻¹`, which contains the disc of radius
`2 S(t)` under Assumption 1'. Beyond the circle `⟨x⟩^{-1/32} ≤ 2 ν^{-1/32}`, and this gives the
decay in the form (6.97).

The forcing `ρ G`, `G = 2 c_ω ∂ᵧθ̄₀ - V·∇∂ᵧθ̄₀ - ∂ᵧu_tot·∇θ_tot`, of the outer equation
(6.94)-(6.95) for `ξ₁ ρ` with the far weights `ρ` and `V = c_l x + u_tot` satisfies
`μ_j |ρ G| ≲ ν^{-1/32}` on the outer domain within the support: the far weights grow at most like
`⟨x⟩^{1/2}`, the truncated temperature `θ̄₀ = χ_ν (m_ν + θ̄)` has `‖∇θ̄₀‖ ≲ ⟨x⟩^{-2/3}`,
`‖∇²θ̄₀‖ ≲ ⟨x⟩^{-5/3}` uniformly in `ν` (the cutoff derivatives live on `|x| ≥ ν`, where
`m_ν ≲ ν^{1/3}`), and beyond the modes `∇θ_tot = ∇θ̄₀ + (η₁, ξ₁)` with `η₁`, `ξ₁` bounded in the
weighted norms of `E_{4,m}`. So the first two terms of `ρ G` are `O(⟨x⟩^{1/2 - 2/3})`, with
`|c_ω| ≲ 1` and `|V| ≲ ⟨x⟩`, and the third term is `O(⟨x⟩^{-1/32})` by the velocity decay and
`ρ |∇θ_tot| ≲ 1`. All three are `O(ν^{-1/32})` beyond the circle.

The bounds of the truncated temperature come from the Leibniz rule. The cutoff
`χ_ν(x) = χ̃(|x|/ν)²` is radial and constant for `|x| < ν` and for `|x| > 2ν`; in the transition
its first and second derivatives are `O(ν⁻¹)` and `O(ν⁻²)`, that is `O(⟨x⟩⁻¹)` and `O(⟨x⟩⁻²)`.
The profile temperature has `|θ̄| ≲ ⟨x⟩^{1/3}`, `‖∇θ̄‖ ≲ ⟨x⟩^{-2/3}` and `‖∇²θ̄‖ ≲ ⟨x⟩^{-5/3}`.

## Main results

The statements of the form `∃ C ν₁', ∀ ν ≥ ν₁', ...` hold for all profiles with `P.Spec`, all
finite-rank data and all cutoffs, with the hypothesis `FiniteRankVorticityBound`. Their constants
exist, are chosen before `ν`, `δ`, the history and the time, and are not computed.

* `SplitHistory.IsSupportedHistory.total_vorticity_mem_weighted`: the total vorticity with the
  solution stream as a supported rescaled stream in the weighted class, with the bound
  `perturbationClassBound C_V` plus the bound of the profile (all supported histories, at a time
  with `E_{4,m}(t) ≤ E_*`).
* `SplitHistory.IsSupportedHistory.norm_lt_cutoffRadius`: the disc `|x| ≤ 2 S(t)` lies inside
  the radius `R₄` (all supported histories).
* `exists_abs_velocity_le`: the velocity estimate on the disc of radius `2 S(t)` (all supported
  histories, under the bootstrap assumption and (6.91) on `[0, t)`).
* `exists_abs_velocity_le_of_outerDomain`: the form (6.97) used by the damping (6.98) on the outer
  domain `|x| ≥ ν/2`, `|u_tot,j| ≤ C_u ν^{-1/32} xⱼ` and `|∇u_tot| ≤ C_u ν^{-1/32}` (the same
  scope, at the points with `|x| ≤ 2 S(t)`).
* `exists_norm_iteratedFDeriv_truncationCutoff_le`: the cutoff `χ_ν` to second order (all
  truncation cutoffs, all `ν ≥ 1`, all `x ≠ 0`).
* `temperatureLevel`: the level `m_ν` (definition); `truncatedProfile_snd`:
  `θ̄₀ = χ_ν (m_ν + θ̄)`.
* `FrozenProfile.Spec.exists_temperature_bounds`, `temperatureLevel_le`,
  `exists_norm_iteratedFDeriv_truncatedTemperature_le`: the profile temperature, the level `m_ν`
  and the truncated temperature to second order (all profiles with `P.Spec`, all truncation
  cutoffs, all `ν ≥ 1`).
* `farWeight_le_growWeight`, `farWeight_le_rpow`: `ρ ≤ 3 φ_{g,2}` and `ρ ≤ ⟨x⟩^{1/2}` (both far
  weights; the first on the quadrant, the second at all points).
* `SplitHistory.abs_remainder_xi_mul_farWeight_le`: the far bound `|ξ₁| ρ_j ≤ E_*/μ_{g,3}` on the
  outer domain from `E_{4,m}(t) ≤ E_*` (all split histories, at a time with that bound).
* `SplitHistory.outerForcing`, `SplitHistory.IsBootstrapHistory.partialDeriv_temperature_eq`,
  `exists_abs_outerForcing_le`: the forcing of the outer equation (definition), the identity
  `∇θ_tot = ∇θ̄₀ + (η₁, ξ₁)` beyond the modes, and the bound (6.101) of the forcing (all bootstrap
  histories, under the bootstrap assumption and (6.91) on `[0, t]`, at the points of the outer
  domain with `|x| ≤ 2 S(t)`).

## Relations

The perturbation vorticity `ω = ω₁ + ω̂₂` is in the weighted class with the bound
`perturbationClassBound C_V` by `SplitHistory.IsSupportedHistory.perturbation_omega_mem_weighted`
of `Rate.lean`, which also has `FiniteRankVorticityBound`. The velocity estimate (6.61b) of the
weighted class is `exists_abs_rescaledVelocity_le_of_weight`
(`Velocity/RescaledVelocityEstimates.lean`), the strain bound is `exists_abs_rescaledStrain_le`
(`Velocity/StrainComparison.lean`), and the truncated vorticity is in the class by
`exists_sourceNorm_truncatedProfile_le` (`ProfileBounds.lean`). The cutoff `truncationCutoff` and
`IsTruncationCutoff.exists_abs_deriv_le` are in `ProfileBounds.lean`, the regularity of the cutoff
and of the truncated profile (`contDiff_truncationCutoff`, `contDiffOn_truncatedProfile`) in
`HistoryRegularity.lean`; the derivatives of a radial function are bounded by
`PDE.Analysis.Radial.norm_fderiv_comp_norm` and
`PDE.Analysis.Radial.norm_fderiv_fderiv_comp_norm_le` of PDEAtlas. The far weights and the two
parts of the energy are in `ModifiedEnergy.lean` (`modifiedEnergy₄_eq_max`, `le_innerEnergy`,
`le_outerEnergy`), the power form of the far weights in `FarField.lean`. The finite-rank part
vanishes beyond the box of the modes by `FiniteRankData.duhamelSum_component_eq_zero`
(`BoussinesqBlowup/Boundary/FiniteRank/Regularity.lean`).

`FarFieldCharacteristics.lean` uses `SplitHistory.outerForcing`,
`SplitHistory.IsBootstrapHistory.partialDeriv_temperature_eq`,
`exists_abs_velocity_le_of_outerDomain` and `exists_abs_outerForcing_le` for Proposition 6.15
(`outerEstimate_of_characteristics`). `SublinearVelocity.lean` uses `exists_abs_velocity_le` for
the sublinear growth of the velocity (`exists_velocityGrowth`). `FarCouplingComparison.lean`
uses the truncated temperature, `farWeight_le_rpow`, `one_add_norm_rpow_le`, the identity of the
temperature gradient and the far bound of `ξ₁`. That far bound is also used in
`FarXiProfileComparison.lean`, `ComparisonForcingHolder.lean` and `TwoPointTendency.lean`.
`ProfileDerivatives.lean` uses `temperatureLevel`, `temperatureLevel_le` and
`FrozenProfile.Spec.exists_temperature_bounds`; `LowerComparison.lean` uses `farWeight_le_rpow`;
`OnePointBounds.lean`, `StrainForcingComparison.lean` and `TwoPointTendency.lean` use
`SplitHistory.IsSupportedHistory.norm_lt_cutoffRadius`. No other module uses
`SplitHistory.IsSupportedHistory.total_vorticity_mem_weighted`,
`exists_norm_iteratedFDeriv_truncationCutoff_le` or `farWeight_le_growWeight`.

## What stays open

The weighted bound `FiniteRankVorticityBound` of `ω̂₂` is a hypothesis of `exists_abs_velocity_le`,
`exists_abs_velocity_le_of_outerDomain` and `exists_abs_outerForcing_le`.
`finiteRankVorticityBound_of_certificates` (`FiniteRankVorticity.lean`) proves it from `P.Spec`,
the bundle and the vorticity budgets `ModeVorticityCertificates` of the modes, which are a
hypothesis of the Euler theorems (the field `modeVorticity` of `CylinderCertificates`). The
support of the modes enters through the hypothesis `SpaceTimeCertificates`, which the bundle
provides (`Certificates.spaceTime`). The constants and the thresholds are not computed. The
velocity decay and the forcing bound are proved on the active support `|x| ≤ 2 S(t)` only; beyond
it the outer component vanishes, and `FarFieldCharacteristics.lean` treats that region.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.61b), (6.64), (6.92),
  (6.94)-(6.101), Proposition 6.15.
-/

@[expose] public noncomputable section

open PDE (norm_partialDeriv_le_norm_fderiv partialDeriv_sub)

open EuclideanSpace (abs_apply_le_norm)
open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport
open HalfPlane (lifeSpan)
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

namespace SplitHistory

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ} {ν : ℝ}

/-- **The total vorticity in the weighted class**: on the horizon of a supported history with
`E_{4,m}(t) ≤ E_*`, the finite-rank bounds of `FiniteRankVorticityBound` at `t` and the profile
bounds `‖w₂ ω̄₀‖_{X₁} ≤ M_P`, `|ω̄₀(y)| ≤ M_P |y|`, the total vorticity slice `ω_tot = ω + ω̄₀`
with the solution stream is a supported rescaled stream with support radius `2 S(t)`,
`C_l (1 + 2 S(t)) < 2δ`, and `ω_tot` lies in the weighted class with the bound
`perturbationClassBound C_V + M_P`. These are the hypotheses of the velocity estimates of the
weighted class, so the estimates apply to the total velocity (`exists_abs_velocity_le`,
`exists_abs_outerForcing_le`). Proof: the perturbation `ω` is in the class by
`perturbation_omega_mem_weighted` and the profile by hypothesis; both vanish beyond `2 S(t)`
(the profile beyond `2ν ≤ 2 S(t)`); the bounds add by the triangle inequality. -/
theorem IsSupportedHistory.total_vorticity_mem_weighted {ν₂ δ : ℝ}
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 1 ≤ ν) {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hE : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold) {CV MP : ℝ}
    (hV₁ : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (S.finiteRankPart P D χ ν t).omega x) ≤
      ENNReal.ofReal CV)
    (hV₂ : ∀ y : ℝ^2, 0 < y 1 → |(S.finiteRankPart P D χ ν t).omega y| ≤ CV * ‖y‖)
    (hMP : 0 ≤ MP)
    (hPX : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (truncatedProfile P χ ν).1 x) ≤
      ENNReal.ofReal MP)
    (hPL : ∀ y : ℝ^2, 0 ≤ y 1 → |(truncatedProfile P χ ν).1 y| ≤ MP * ‖y‖) :
    IsSupportedRescaledStream (S.scale t) (2 * S.support t) (fun x ↦ S.sol.vorticity x t)
        (fun q ↦ S.sol.streamFunction q t) ∧
      S.scale t * (1 + 2 * S.support t) < 2 * δ ∧
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * S.sol.vorticity x t) ≤
        ENNReal.ofReal (perturbationClassBound CV + MP) ∧
      ∀ y : ℝ^2, 0 < y 1 → |S.sol.vorticity y t| ≤ (perturbationClassBound CV + MP) * ‖y‖ := by
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν
  set M := perturbationClassBound CV with hMdef
  have hM0 : 0 ≤ M := perturbationClassBound_nonneg CV
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := h.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht
  have hsol := hA.solution
  have hc : 0 < S.scale t := hsol.scale_pos t ht'
  have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
  have hνS : ν ≤ S.support t := h.support_ge.trans (S.support_zero_le t)
  have hcS : S.scale t * (1 + S.support t) < δ := (h.support t ht).trans_le (min_le_left _ _)
  -- the perturbation `ω = ω₁ + ω̂₂` is in the weighted class
  obtain ⟨hωX, hωL⟩ := h.perturbation_omega_mem_weighted hP ht hE hV₁ hV₂
  -- the decomposition `ω_tot = ω + ω̄₀`
  set ω := (S.perturbation P χ ν t).omega
  set ωp := (truncatedProfile P χ ν).1
  have hdec : ∀ y, S.sol.vorticity y t = ω y + ωp y := fun y ↦ by
    change S.sol.vorticity y t = (S.sol.vorticity y t - ωp y) + ωp y
    ring
  -- the supported stream: `ω` vanishes beyond `2 S(t)` and `ω̄₀` beyond `2ν ≤ 2 S(t)`
  refine ⟨{ scale_pos := hc
            one_le := by linarith
            stream := hsol.stream t ht'
            continuous := (hA.slices t ht').1.1.continuous
            odd := (hA.symmetric t ht').1
            support := fun y hy hyS ↦ by
              have h0 : ω y = 0 := h.perturbation_omega_eq_zero hν0 ht hy hyS
              have h1 : ωp y = 0 := truncatedProfile_fst_eq_zero hχ hν0 (by linarith)
              rw [hdec y, h0, h1, add_zero] }, ?_, ?_, fun y hy ↦ ?_⟩
  -- the smallness: `C_l (1 + 2 S) ≤ 2 C_l (1 + S) < 2δ`
  · have : S.scale t * (1 + 2 * S.support t) ≤ 2 * (S.scale t * (1 + S.support t)) := by
      have := mul_le_mul_of_nonneg_left (show 1 + 2 * S.support t ≤ 2 * (1 + S.support t) by
        linarith) hc.le
      linarith
    linarith
  -- the weighted norm and the linear bound of the sum, by the triangle inequality
  · have h2 : sourceNorm (fun x ↦ -(‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ωp x)) ≤ ENNReal.ofReal MP := by
      rw [sourceNorm_neg]; exact hPX
    have h3 := sourceNorm_sub_le hM0 hMP hωX h2
    have heq : (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * S.sol.vorticity x t) = fun x ↦
        ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω x - -(‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ωp x) := by
      funext x; rw [hdec x]; ring
    rw [heq]
    exact h3
  · rw [hdec y]
    calc |ω y + ωp y| ≤ |ω y| + |ωp y| := abs_add_le _ _
      _ ≤ M * ‖y‖ + MP * ‖y‖ := add_le_add (hωL y hy) (hPL y hy.le)
      _ = (M + MP) * ‖y‖ := by ring

end SplitHistory

variable {P : FrozenProfile} {D : FiniteRankData}

/-- **The disc of (6.61b) contains the active support**: on the horizon of a supported history,
`|x| ≤ 2 S(t)` implies `|x| < R₄ = (4⁴ C_l)⁻¹`, since `C_l (1 + S(t)) < 4⁻⁶`. The velocity
estimates hold inside `R₄`, so they hold at every point of the active support. -/
theorem SplitHistory.IsSupportedHistory.norm_lt_cutoffRadius {S : SplitHistory} {χ : ℝ → ℝ}
    {ν ν₂ δ : ℝ} (hS : S.IsSupportedHistory P D χ ν ν₂ δ) {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    {x : ℝ^2} (hxS : ‖x‖ ≤ 2 * S.support t) : ‖x‖ < cutoffRadius (S.scale t) 4 := by
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := hS.admissible
  have hc : 0 < S.scale t := hA.solution.scale_pos t (Icc_subset_lifeSpan hT₀ ht)
  have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
  have hcS6 : S.scale t * (1 + S.support t) < 1 / 4 ^ 6 :=
    (hS.support t ht).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [cutoffRadius, ← one_div, lt_div_iff₀ (by positivity)]
  have h2 : ‖x‖ * S.scale t ≤ 2 * S.support t * S.scale t :=
    mul_le_mul_of_nonneg_right hxS hc.le
  nlinarith

/-- **The velocity estimate (6.61b) for the total velocity**, from `P.Spec` and the weighted
bound of the vorticity of `Ŵ₂`: there are `C_u` (depending on the profile, the cutoff and `C_V`
only) and `ν₁' ≥ ν₁` such that for `ν ≥ ν₁'`, `δ ≤ ν₁'⁻¹`, every supported history and every time
of the horizon under the bootstrap assumption and (6.91) on `[0, t)`, at every point `x` of the
open upper half-plane inside `R₄ = (4⁴ C_l)⁻¹`, the rescaled velocity of the solution obeys
`|∂ₖ u_tot,j(x)| ≤ C_u ⟨x⟩^{-1/32}`, `|u_tot,0(x)| ≤ C_u |x₀| ⟨x⟩^{-1/32}` and
`|u_tot,1(x)| ≤ C_u x₁ ⟨x⟩^{-1/32}`; this disc contains the active support `|x| ≤ 2 S(t)`
(`IsSupportedHistory.norm_lt_cutoffRadius`). The total vorticity `ω_tot = ω + ω̄₀` vanishes on
the closed half-plane beyond `2 S(t)` and lies in the weighted class with the bound
`perturbationClassBound C_V` plus the profile bound. Assumption 2 is not used. The forcing bound
`exists_abs_outerForcing_le`, the decay `exists_abs_velocity_le_of_outerDomain` and the sublinear
growth of the velocity (`exists_velocityGrowth` in `SublinearVelocity.lean`) use this estimate.
Proof: `total_vorticity_mem_weighted` and the estimate (6.61b) of the weighted class
(`exists_abs_rescaledVelocity_le_of_weight`) for the solution stream; the threshold `ν₁'` is
chosen so that `C_l (1 + 2 S(t)) < 2δ` is below the smallness threshold of that estimate. -/
theorem exists_abs_velocity_le (hP : P.Spec) {χ : ℝ → ℝ} {ν₂ CV ν₁ : ℝ} (hν₁ : 1 ≤ ν₁)
    (hV : FiniteRankVorticityBound P D χ ν₂ CV ν₁) :
    ∃ Cu ν₁', 0 ≤ Cu ∧ ν₁ ≤ ν₁' ∧ ∀ ν, ν₁' ≤ ν → ∀ δ, δ ≤ ν₁'⁻¹ →
      ∀ S : SplitHistory, S.IsSupportedHistory P D χ ν ν₂ δ →
      ∀ t ∈ Icc 0 S.horizon, runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold →
        (∀ s ∈ Ico 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < nonlinearModeBound k) →
        ∀ x : ℝ^2, 0 < x 1 → ‖x‖ < cutoffRadius (S.scale t) 4 →
          (∀ k j : Fin 2, |(∂[k] (fun y ↦ S.velocity t y j)) x| ≤
              Cu * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) ∧
            |S.velocity t x 0| ≤ Cu * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ∧
            |S.velocity t x 1| ≤ Cu * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by
  -- if `χ` is not a truncation cutoff, no history is admissible and nothing is to prove
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨0, ν₁, le_rfl, le_rfl, fun ν _ δ _ S hS ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := hS.admissible
    exact absurd hA.cutoff hχ
  obtain ⟨νV, CVel, hνV, -, hCVel, hVel⟩ := exists_abs_rescaledVelocity_le_of_weight
  obtain ⟨MP, hMP, hPM⟩ := exists_sourceNorm_truncatedProfile_le hP hχ
  set M := perturbationClassBound CV with hMdef
  have hM0 : 0 ≤ M := perturbationClassBound_nonneg CV
  refine ⟨CVel * (M + MP), max ν₁ (4 / νV), by positivity, le_max_left _ _,
    fun ν hν δ hδ S hS t ht hrun hmode x hx hxR ↦ ?_⟩
  have hνν₁ : ν₁ ≤ ν := (le_max_left _ _).trans hν
  have hν1 : 1 ≤ ν := hν₁.trans hνν₁
  have hδν₁ : δ ≤ ν₁⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_left _ _))
  have hδV : δ ≤ νV / 4 := by
    have h := hδ.trans (inv_anti₀ (by positivity) (le_max_right _ _))
    rwa [inv_div] at h
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := hS.admissible
  have hc : 0 < S.scale t := hA.solution.scale_pos t (Icc_subset_lifeSpan hT₀ ht)
  have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
  have hcS : S.scale t * (1 + S.support t) < δ := (hS.support t ht).trans_le (min_le_left _ _)
  have hc2S : S.scale t * (1 + 2 * S.support t) < νV := by
    have : S.scale t * (1 + 2 * S.support t) ≤ 2 * (S.scale t * (1 + S.support t)) := by
      have := mul_le_mul_of_nonneg_left (show 1 + 2 * S.support t ≤ 2 * (1 + S.support t) by
        linarith) hc.le
      linarith
    linarith
  -- the total vorticity in the weighted class
  have hEt : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold :=
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t ⟨ht.1, le_rfl⟩).trans hrun.le
  obtain ⟨hV₁, hV₂⟩ := hV ν hνν₁ δ hδν₁ S hS t ht hrun hmode
  obtain ⟨hPX, hPL⟩ := hPM ν hν1
  obtain ⟨hIS, -, hwX, hwL⟩ :=
    hS.total_vorticity_mem_weighted hP hχ hν1 ht hEt hV₁ hV₂ hMP hPX hPL
  -- the estimate (6.61b) of the weighted class for the stream of the solution
  obtain ⟨h1, h2, h3⟩ := hVel hIS hc2S (by positivity) hwX hwL x hx hxR
  exact ⟨fun k j ↦ (h1 k j).trans (le_of_eq (by ring)), h2.trans (le_of_eq (by ring)),
    h3.trans (le_of_eq (by ring))⟩

/-- `⟨x⟩^{-1/32} ≤ 2 ν^{-1/32}` beyond the circle `|x| = ν/2`. -/
theorem one_add_norm_rpow_le {ν : ℝ} (hν : 0 < ν) {x : ℝ^2} (hx : ν / 2 ≤ ‖x‖) :
    (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ 2 * ν ^ (-(1 / 32) : ℝ) := by
  have h1 : (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ (ν / 2) ^ (-(1 / 32) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_nonneg x]) (by norm_num)
  have h2 : (ν / 2) ^ (-(1 / 32) : ℝ) = ν ^ (-(1 / 32) : ℝ) / 2 ^ (-(1 / 32) : ℝ) :=
    Real.div_rpow hν.le (by norm_num) _
  have h3 : (1 / 2 : ℝ) ≤ 2 ^ (-(1 / 32) : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (-1 : ℝ) ≤ -(1 / 32))
    rwa [Real.rpow_neg_one, ← one_div] at this
  have h4 : 0 < ν ^ (-(1 / 32) : ℝ) := Real.rpow_pos_of_pos hν _
  rw [h2] at h1
  refine h1.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **The velocity decay (6.97) on the outer domain**: under the hypotheses of
`exists_abs_velocity_le`, at the points of the quadrant with `ν/2 ≤ |x| ≤ 2 S(t)`,
`|∂ₖ u_tot,j(x)| ≤ C_u ν^{-1/32}`, `|u_tot,0(x)| ≤ C_u ν^{-1/32} x₀` and
`|u_tot,1(x)| ≤ C_u ν^{-1/32} x₁`, the form used by the damping (6.98). Part I states the bound on
the support only; beyond it the outer component vanishes. `outerEstimate_of_characteristics`
(`FarFieldCharacteristics.lean`) uses it for the damping of the outer components on the active
support. Proof: `exists_abs_velocity_le` and `⟨x⟩^{-1/32} ≤ 2 ν^{-1/32}` for `|x| ≥ ν/2`
(`one_add_norm_rpow_le`), with the constant `2 C_u`. -/
theorem exists_abs_velocity_le_of_outerDomain (hP : P.Spec) {χ : ℝ → ℝ} {ν₂ CV ν₁ : ℝ}
    (hν₁ : 1 ≤ ν₁) (hV : FiniteRankVorticityBound P D χ ν₂ CV ν₁) :
    ∃ Cu ν₁', 0 ≤ Cu ∧ ν₁ ≤ ν₁' ∧ ∀ ν, ν₁' ≤ ν → ∀ δ, δ ≤ ν₁'⁻¹ →
      ∀ S : SplitHistory, S.IsSupportedHistory P D χ ν ν₂ δ →
      ∀ t ∈ Icc 0 S.horizon, runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold →
        (∀ s ∈ Ico 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < nonlinearModeBound k) →
        ∀ x ∈ outerDomain ν, ‖x‖ ≤ 2 * S.support t →
          (∀ k j : Fin 2, |(∂[k] (fun y ↦ S.velocity t y j)) x| ≤ Cu * ν ^ (-(1 / 32) : ℝ)) ∧
            |S.velocity t x 0| ≤ Cu * ν ^ (-(1 / 32) : ℝ) * x 0 ∧
            |S.velocity t x 1| ≤ Cu * ν ^ (-(1 / 32) : ℝ) * x 1 := by
  obtain ⟨Cu, ν₁', hCu, hν₁', hU⟩ := exists_abs_velocity_le hP hν₁ hV
  refine ⟨2 * Cu, ν₁', by positivity, hν₁', fun ν hν δ hδ S hS t ht hrun hmode x hx hxS ↦ ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos (hν₁.trans (hν₁'.trans hν))
  obtain ⟨h1, h2, h3⟩ := hU ν hν δ hδ S hS t ht hrun hmode x hx.1.2
    (hS.norm_lt_cutoffRadius ht hxS)
  have hr := one_add_norm_rpow_le hν0 hx.2
  have hx0 := hx.1.1
  have hx1 := hx.1.2
  refine ⟨fun k j ↦ (h1 k j).trans ?_, h2.trans ?_, h3.trans ?_⟩
  · calc Cu * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ Cu * (2 * ν ^ (-(1 / 32) : ℝ)) :=
          mul_le_mul_of_nonneg_left hr hCu
      _ = 2 * Cu * ν ^ (-(1 / 32) : ℝ) := by ring
  · rw [abs_of_pos hx0]
    calc Cu * x 0 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ Cu * x 0 * (2 * ν ^ (-(1 / 32) : ℝ)) :=
          mul_le_mul_of_nonneg_left hr (by positivity)
      _ = 2 * Cu * ν ^ (-(1 / 32) : ℝ) * x 0 := by ring
  · calc Cu * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ Cu * x 1 * (2 * ν ^ (-(1 / 32) : ℝ)) :=
          mul_le_mul_of_nonneg_left hr (by positivity)
      _ = 2 * Cu * ν ^ (-(1 / 32) : ℝ) * x 1 := by ring

/-! ### The truncation cutoff to second order -/

section Cutoff

variable {χ : ℝ → ℝ}

/-- The second derivative of a truncation cutoff is bounded. -/
theorem IsTruncationCutoff.exists_abs_deriv_deriv_le (hχ : IsTruncationCutoff χ) :
    ∃ L, 0 ≤ L ∧ ∀ z, |deriv (deriv χ) z| ≤ L := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le (by simp)
  have hcont : Continuous (deriv (deriv χ)) := by
    have h1 : ContDiff ℝ 1 (deriv χ) := by
      have := hχ2
      exact (contDiff_succ_iff_deriv (n := 1)).1 this |>.2.2
    exact h1.continuous_deriv le_rfl
  obtain ⟨L₀, hL₀⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max L₀ 0, le_max_right _ _, fun z ↦ ?_⟩
  by_cases hz : |z| ≤ 3
  · have h := hL₀ z (abs_le.1 hz)
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · push Not at hz
    have hev : deriv χ =ᶠ[nhds z] fun _ ↦ 0 := by
      have hU : {w : ℝ | 2 < |w|} ∈ nhds z :=
        (isOpen_lt continuous_const continuous_abs).mem_nhds (show (2 : ℝ) < |z| by linarith)
      filter_upwards [hU] with w hw
      have hzero : χ =ᶠ[nhds w] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hw] with v hv
        exact hχ.eq_zero v hv.le
      rw [hzero.deriv_eq, deriv_const]
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _

/-- The radial profile `h(s) = χ̃(s/ν)²` of the truncation cutoff and its first derivative. -/
theorem hasDerivAt_cutoffProfile (hχ : IsTruncationCutoff χ) (ν s : ℝ) :
    HasDerivAt (fun s ↦ χ (s / ν) ^ 2) (2 * χ (s / ν) * deriv χ (s / ν) / ν) s := by
  have hχd : Differentiable ℝ χ := hχ.contDiff.differentiable (by simp)
  have h1 : HasDerivAt (fun s ↦ χ (s / ν)) (deriv χ (s / ν) * (1 / ν)) s :=
    (hχd (s / ν)).hasDerivAt.comp s ((hasDerivAt_id s).div_const ν)
  convert h1.pow 2 using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- The second derivative of the radial profile `h(s) = χ̃(s/ν)²` of the truncation cutoff. -/
theorem deriv_deriv_cutoffProfile (hχ : IsTruncationCutoff χ) (ν s : ℝ) :
    deriv (deriv (fun s ↦ χ (s / ν) ^ 2)) s =
      2 * (deriv χ (s / ν) ^ 2 + χ (s / ν) * deriv (deriv χ) (s / ν)) / ν ^ 2 := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le (by simp)
  have hχd : Differentiable ℝ χ := hχ2.differentiable (by norm_num)
  have hχd' : Differentiable ℝ (deriv χ) := by
    have h1 : ContDiff ℝ 1 (deriv χ) := (contDiff_succ_iff_deriv (n := 1)).1 hχ2 |>.2.2
    exact h1.differentiable (by norm_num)
  have hfun : deriv (fun s ↦ χ (s / ν) ^ 2) = fun s ↦ 2 * χ (s / ν) * deriv χ (s / ν) / ν :=
    funext fun s ↦ (hasDerivAt_cutoffProfile hχ ν s).deriv
  rw [hfun]
  have h1 : HasDerivAt (fun s ↦ χ (s / ν)) (deriv χ (s / ν) * (1 / ν)) s :=
    (hχd (s / ν)).hasDerivAt.comp s ((hasDerivAt_id s).div_const ν)
  have h2 : HasDerivAt (fun s ↦ deriv χ (s / ν)) (deriv (deriv χ) (s / ν) * (1 / ν)) s := by
    have hd : HasDerivAt (deriv χ) (deriv (deriv χ) (s / ν)) (s / ν) := (hχd' (s / ν)).hasDerivAt
    exact hd.comp s ((hasDerivAt_id s).div_const ν)
  have h3 : HasDerivAt (fun s ↦ 2 * χ (s / ν) * deriv χ (s / ν) / ν)
      ((2 * (deriv χ (s / ν) * (1 / ν)) * deriv χ (s / ν) +
        2 * χ (s / ν) * (deriv (deriv χ) (s / ν) * (1 / ν))) / ν) s :=
    ((h1.const_mul 2).mul h2).div_const ν
  rw [h3.deriv]
  rcases eq_or_ne ν 0 with hν | hν
  · simp [hν]
  · field_simp

/-- **The truncation cutoff `χ_ν = χ̃(|x|/ν)²` to second order**: for `ν ≥ 1` and `x ≠ 0`, its
derivatives vanish for `|x| < ν`, and `‖∇χ_ν(x)‖ ≤ L ⟨x⟩⁻¹`, `‖∇²χ_ν(x)‖ ≤ L ⟨x⟩⁻²`. The constant
`L` does not depend on `ν`; the bounds give the cutoff terms of the truncated temperature
(`exists_norm_iteratedFDeriv_truncatedTemperature_le`). Proof: `χ_ν` is the radial function
`h(|x|)`, `h(s) = χ̃(s/ν)²`, and it is constant near `x` unless `ν ≤ |x| ≤ 2ν`. In this transition
`|h'| ≤ 2 L₁/ν`, `|h''| ≲ ν⁻²` and `1/ν ≤ 3/⟨x⟩`, and the gradient and the Hessian of a radial
function are bounded by `|h'|` and by `|h''| + 2 |h'|/|x|`. -/
theorem exists_norm_iteratedFDeriv_truncationCutoff_le (hχ : IsTruncationCutoff χ) :
    ∃ L, 0 ≤ L ∧ ∀ ν, 1 ≤ ν → ∀ x : ℝ^2, x ≠ 0 →
      (‖x‖ < ν → ∀ k, k ≠ 0 → iteratedFDeriv ℝ k (truncationCutoff χ ν) x = 0) ∧
      ‖iteratedFDeriv ℝ 1 (truncationCutoff χ ν) x‖ ≤ L / (1 + ‖x‖) ∧
      ‖iteratedFDeriv ℝ 2 (truncationCutoff χ ν) x‖ ≤ L / (1 + ‖x‖) ^ 2 := by
  obtain ⟨L₁, hL₁, hL₁'⟩ := hχ.exists_abs_deriv_le
  obtain ⟨L₂, hL₂, hL₂'⟩ := hχ.exists_abs_deriv_deriv_le
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le (by simp)
  set L := 6 * L₁ + 9 * (2 * L₁ ^ 2 + 2 * L₂ + 4 * L₁) with hLdef
  refine ⟨L, by positivity, fun ν hν x hx ↦ ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν
  set r := ‖x‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hx
  -- local constancy below `ν` and beyond `2ν`
  have hconst : ∀ c : ℝ, truncationCutoff χ ν =ᶠ[nhds x] (fun _ ↦ c) →
      ∀ k, k ≠ 0 → iteratedFDeriv ℝ k (truncationCutoff χ ν) x = 0 := fun c hc k hk ↦ by
    rw [(hc.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds, iteratedFDeriv_const_of_ne hk]
    rfl
  have hlow : r < ν → ∀ k, k ≠ 0 → iteratedFDeriv ℝ k (truncationCutoff χ ν) x = 0 := by
    intro hrν
    refine hconst 1 ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖x‖ < ν from hrν)] with y hy
    exact truncationCutoff_eq_one hχ hν0 (le_of_lt hy)
  refine ⟨hlow, ?_⟩
  by_cases hmid : ν ≤ r ∧ r ≤ 2 * ν
  -- in the transition `ν ≤ |x| ≤ 2ν`: `1/ν ≤ 3/⟨x⟩`, since `1 + |x| ≤ 3ν`
  · obtain ⟨h1, h2⟩ := hmid
    have hinv : 1 / ν ≤ 3 / (1 + r) := by
      rw [div_le_div_iff₀ hν0 (by positivity)]
      linarith
    have hinv2 : 1 / ν ^ 2 ≤ 9 / (1 + r) ^ 2 := by
      have := mul_le_mul hinv hinv (by positivity) (by positivity)
      calc 1 / ν ^ 2 = 1 / ν * (1 / ν) := by ring
        _ ≤ 3 / (1 + r) * (3 / (1 + r)) := this
        _ = 9 / (1 + r) ^ 2 := by rw [div_mul_div_comm]; norm_num [sq]
    -- the radial profile `h(s) = χ̃(s/ν)²` has `|h'| ≤ 2 L₁/ν`
    have hd1 : |deriv (fun s ↦ χ (s / ν) ^ 2) r| ≤ 2 * L₁ / ν := by
      rw [(hasDerivAt_cutoffProfile hχ ν r).deriv]
      have hχr := hχ.mem_Icc (r / ν)
      have hc1 : |χ (r / ν)| ≤ 1 := by rw [abs_of_nonneg hχr.1]; exact hχr.2
      rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos hν0]
      have := (hL₁' (r / ν)).1
      have h3 : 2 * |χ (r / ν)| * |deriv χ (r / ν)| ≤ 2 * L₁ := by
        calc 2 * |χ (r / ν)| * |deriv χ (r / ν)| ≤ 2 * 1 * L₁ := by gcongr
          _ = 2 * L₁ := by ring
      exact div_le_div_of_nonneg_right h3 hν0.le
    have hdiff : DifferentiableAt ℝ (fun s ↦ χ (s / ν) ^ 2) r :=
      (hasDerivAt_cutoffProfile hχ ν r).differentiableAt
    have hc2 : ContDiffAt ℝ 2 (fun s ↦ χ (s / ν) ^ 2) r :=
      ((hχ2.comp (contDiff_id.div_const ν)).pow 2).contDiffAt
    constructor
    -- first order: `‖∇χ_ν(x)‖ = |h'(|x|)|`
    · rw [norm_iteratedFDeriv_one]
      change ‖fderiv ℝ (fun y : ℝ^2 ↦ (fun s ↦ χ (s / ν) ^ 2) ‖y‖) x‖ ≤ L / (1 + r)
      rw [PDE.Analysis.Radial.norm_fderiv_comp_norm hx hdiff]
      calc |deriv (fun s ↦ χ (s / ν) ^ 2) r| ≤ 2 * L₁ * (1 / ν) := by
            rw [mul_one_div]; exact hd1
        _ ≤ 2 * L₁ * (3 / (1 + r)) := by gcongr
        _ = 6 * L₁ / (1 + r) := by ring
        _ ≤ L / (1 + r) := by
            gcongr
            rw [hLdef]
            nlinarith [sq_nonneg L₁]
    -- second order: `‖∇²χ_ν(x)‖ ≤ |h''(|x|)| + 2 |h'(|x|)|/|x|`, and both terms are `O(ν⁻²)`
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      change ‖fderiv ℝ (fderiv ℝ (fun y : ℝ^2 ↦ (fun s ↦ χ (s / ν) ^ 2) ‖y‖)) x‖ ≤
        L / (1 + r) ^ 2
      refine (PDE.Analysis.Radial.norm_fderiv_fderiv_comp_norm_le hx hc2).trans ?_
      rw [deriv_deriv_cutoffProfile hχ ν r]
      have hχr := hχ.mem_Icc (r / ν)
      have hc1 : |χ (r / ν)| ≤ 1 := by rw [abs_of_nonneg hχr.1]; exact hχr.2
      have e1 : |2 * (deriv χ (r / ν) ^ 2 + χ (r / ν) * deriv (deriv χ) (r / ν)) / ν ^ 2| ≤
          2 * (L₁ ^ 2 + L₂) * (1 / ν ^ 2) := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ν ^ 2), abs_mul, abs_two]
        have h1 := (hL₁' (r / ν)).1
        have h2 := hL₂' (r / ν)
        have h3 : |deriv χ (r / ν) ^ 2 + χ (r / ν) * deriv (deriv χ) (r / ν)| ≤ L₁ ^ 2 + L₂ := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          · rw [abs_mul]
            calc |χ (r / ν)| * |deriv (deriv χ) (r / ν)| ≤ 1 * L₂ := by gcongr
              _ = L₂ := one_mul _
        rw [mul_one_div]
        gcongr
      have e2 : |deriv (fun s ↦ χ (s / ν) ^ 2) r| * (2 / r) ≤ 4 * L₁ * (1 / ν ^ 2) := by
        have h2r : 2 / r ≤ 2 / ν := div_le_div_of_nonneg_left (by norm_num) hν0 h1
        calc |deriv (fun s ↦ χ (s / ν) ^ 2) r| * (2 / r) ≤ (2 * L₁ / ν) * (2 / ν) :=
              mul_le_mul hd1 h2r (by positivity) (by positivity)
          _ = 4 * L₁ * (1 / ν ^ 2) := by ring
      calc |2 * (deriv χ (r / ν) ^ 2 + χ (r / ν) * deriv (deriv χ) (r / ν)) / ν ^ 2| +
            |deriv (fun s ↦ χ (s / ν) ^ 2) r| * (2 / r)
          ≤ (2 * L₁ ^ 2 + 2 * L₂ + 4 * L₁) * (1 / ν ^ 2) := by nlinarith
        _ ≤ (2 * L₁ ^ 2 + 2 * L₂ + 4 * L₁) * (9 / (1 + r) ^ 2) := by gcongr
        _ = 9 * (2 * L₁ ^ 2 + 2 * L₂ + 4 * L₁) / (1 + r) ^ 2 := by ring
        _ ≤ L / (1 + r) ^ 2 := by
            gcongr
            rw [hLdef]
            linarith
  -- outside the transition the cutoff is constant near `x`, and its derivatives vanish
  · have hz : ∀ k, k ≠ 0 → iteratedFDeriv ℝ k (truncationCutoff χ ν) x = 0 := by
      rcases not_and_or.1 hmid with h | h
      · exact hlow (lt_of_not_ge h)
      · push Not at h
        refine hconst 0 ?_
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show 2 * ν < ‖x‖ from h)] with y hy
        exact truncationCutoff_eq_zero hχ hν0 (le_of_lt hy)
    rw [hz 1 one_ne_zero, hz 2 two_ne_zero, norm_zero, norm_zero]
    exact ⟨by positivity, by positivity⟩

end Cutoff

/-! ### The truncated temperature -/

section Temperature

/-- The level `m_ν = 2 max_{|x| ≤ 2ν} |θ̄(x)|` of the truncated temperature, Part I (6.64). -/
def temperatureLevel (P : FrozenProfile) (ν : ℝ) : ℝ :=
  2 * ⨆ x ∈ Metric.closedBall (0 : ℝ^2) (2 * ν) ∩ {x | 0 ≤ x 1}, |P.temperature x|

/-- The truncated temperature is `θ̄₀ = χ_ν (m_ν + θ̄)`. -/
theorem truncatedProfile_snd (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ) :
    (truncatedProfile P χ ν).2 =
      fun x ↦ truncationCutoff χ ν x * (temperatureLevel P ν + P.temperature x) :=
  rfl

variable {P : FrozenProfile}

/-- **The decay of the profile temperature to second order** in the form used by the far field:
`|θ̄| ≲ ⟨x⟩^{1/3}`, `‖∇θ̄‖ ≲ ⟨x⟩^{-2/3}`, `‖∇²θ̄‖ ≲ ⟨x⟩^{-5/3}` on the open upper half-plane, from
`|∇ⁱθ̄| ≲ ⟨x⟩^{1 + 2ᾱ₁ - i}` and `ᾱ₁ < -1/3`; the first bound holds on the closed half-plane,
by the continuity of `θ̄` up to the wall. The bounds of the level `m_ν` and of the truncated
temperature rest on it, here and in `ProfileDerivatives.lean`. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.exists_temperature_bounds
    (hP : P.Spec) :
    ∃ C, 0 ≤ C ∧ (∀ x : ℝ^2, 0 ≤ x 1 → |P.temperature x| ≤ C * (1 + ‖x‖) ^ (1 / 3 : ℝ)) ∧
      ∀ x ∈ upperHalfPlane,
        ‖iteratedFDeriv ℝ 1 P.temperature x‖ ≤ C * (1 + ‖x‖) ^ (-(2 / 3) : ℝ) ∧
        ‖iteratedFDeriv ℝ 2 P.temperature x‖ ≤ C * (1 + ‖x‖) ^ (-(5 / 3) : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := hP.temperature_decay
  have ha := hP.farFieldExponent_mem
  set C := max C₀ 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  have hle : ∀ (i : ℕ) (e : ℝ), (1 + 2 * P.farFieldExponent - i) ≤ e → ∀ x ∈ upperHalfPlane,
      i ≤ 3 → ‖iteratedFDeriv ℝ i P.temperature x‖ ≤ C * (1 + ‖x‖) ^ e := by
    intro i e he x hx hi
    have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    refine (hC₀ i hi x hx).trans ?_
    calc C₀ * (1 + ‖x‖) ^ (1 + 2 * P.farFieldExponent - i) ≤
          C * (1 + ‖x‖) ^ (1 + 2 * P.farFieldExponent - i) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ C * (1 + ‖x‖) ^ e :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 he) hC0
  refine ⟨C, hC0, fun x hx ↦ ?_, fun x hx ↦ ⟨hle 1 _ (by push_cast; linarith [ha.2]) x hx
    (by norm_num), hle 2 _ (by push_cast; linarith [ha.2]) x hx (by norm_num)⟩⟩
  have hint : ∀ w : ℝ^2, 0 < w 1 → |P.temperature w| ≤ C * (1 + ‖w‖) ^ (1 / 3 : ℝ) := by
    intro w hw
    have := hle 0 (1 / 3) (by push_cast; linarith [ha.2]) w hw (by norm_num)
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  refine le_of_forall_upper (F := fun w ↦ |P.temperature w|) (G := fun w ↦ C *
    (1 + ‖w‖) ^ (1 / 3 : ℝ)) (hP.temperature_regular.contDiffOn.continuousOn.abs) hx ?_ hint
  exact (continuousAt_const.mul ((continuous_const.add continuous_norm).continuousAt.rpow_const
    (Or.inr (by norm_num))))

/-- **The level `m_ν` of the truncated temperature**: `0 ≤ m_ν ≤ 2 C (1 + 2ν)^{1/3}` with the
constant of `exists_temperature_bounds`. -/
theorem temperatureLevel_le {C : ℝ} (hC : 0 ≤ C)
    (hθ : ∀ x : ℝ^2, 0 ≤ x 1 → |P.temperature x| ≤ C * (1 + ‖x‖) ^ (1 / 3 : ℝ)) {ν : ℝ}
    (hν : 0 ≤ ν) :
    0 ≤ temperatureLevel P ν ∧ temperatureLevel P ν ≤ 2 * (C * (1 + 2 * ν) ^ (1 / 3 : ℝ)) := by
  have hb : 0 ≤ C * (1 + 2 * ν) ^ (1 / 3 : ℝ) := by positivity
  have hsup : (⨆ x ∈ Metric.closedBall (0 : ℝ^2) (2 * ν) ∩ {x | 0 ≤ x 1}, |P.temperature x|) ≤
      C * (1 + 2 * ν) ^ (1 / 3 : ℝ) := by
    refine Real.iSup_le (fun x ↦ Real.iSup_le (fun hx ↦ ?_) hb) hb
    have hx1 : 0 ≤ x 1 := hx.2
    have hxn : ‖x‖ ≤ 2 * ν := by simpa using hx.1
    refine (hθ x hx1).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hnn : 0 ≤ (⨆ x ∈ Metric.closedBall (0 : ℝ^2) (2 * ν) ∩ {x | 0 ≤ x 1},
      |P.temperature x|) :=
    Real.iSup_nonneg fun x ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _
  exact ⟨by unfold temperatureLevel; positivity, by unfold temperatureLevel; linarith⟩

/-- `a^e / a^n = a^{e - n}` for `a > 0`. -/
theorem rpow_div_pow_eq_rpow_sub {a : ℝ} (ha : 0 < a) (e : ℝ) (n : ℕ) :
    a ^ e / a ^ n = a ^ (e - n) := by
  rw [Real.rpow_sub ha, Real.rpow_natCast]

variable {χ : ℝ → ℝ}

/-- **The truncated temperature to second order**: for `ν ≥ 1` and `x` in the open upper
half-plane, `θ̄₀ = χ_ν (m_ν + θ̄)` is `C²` at `x` with `‖∇θ̄₀(x)‖ ≤ K ⟨x⟩^{-2/3}` and
`‖∇²θ̄₀(x)‖ ≤ K ⟨x⟩^{-5/3}`, `K` independent of `ν`: the cutoff derivatives are nonzero only for
`|x| ≥ ν`, where `m_ν + |θ̄| ≲ ⟨x⟩^{1/3}`. The forcing bound `exists_abs_outerForcing_le` and the
comparison `exists_farXiComparison` (`FarCouplingComparison.lean`) use these bounds. Proof: the
Leibniz rule for the product `χ_ν (m_ν + θ̄)`, with the cutoff bounds
`exists_norm_iteratedFDeriv_truncationCutoff_le`, the level bound `temperatureLevel_le` and the
decay `exists_temperature_bounds` of `θ̄`. -/
theorem exists_norm_iteratedFDeriv_truncatedTemperature_le (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ν, 1 ≤ ν → ∀ x ∈ upperHalfPlane,
      ContDiffAt ℝ 2 (truncatedProfile P χ ν).2 x ∧
      ‖iteratedFDeriv ℝ 1 (truncatedProfile P χ ν).2 x‖ ≤ K * (1 + ‖x‖) ^ (-(2 / 3) : ℝ) ∧
      ‖iteratedFDeriv ℝ 2 (truncatedProfile P χ ν).2 x‖ ≤ K * (1 + ‖x‖) ^ (-(5 / 3) : ℝ) := by
  obtain ⟨C, hC, hθ0, hθ⟩ := hP.exists_temperature_bounds
  obtain ⟨L, hL, hcut⟩ := exists_norm_iteratedFDeriv_truncationCutoff_le hχ
  refine ⟨C + 5 * L * C + (C + 2 * L * C + 5 * L * C), by positivity,
    fun ν hν x hx ↦ ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν
  have hx0 : x ≠ 0 := fun h ↦ by
    have h1 : (0 : ℝ) < x 1 := hx
    simp [h] at h1
  set r := ‖x‖ with hr
  have hr1 : 0 < 1 + r := by positivity
  -- the two factors: `θ̄₀ = c g` with `c = χ_ν` and `g = m_ν + θ̄`
  set m := temperatureLevel P ν with hm
  obtain ⟨hm0, hmle⟩ := temperatureLevel_le hC hθ0 hν0.le
  set g : ℝ^2 → ℝ := fun y ↦ m + P.temperature y with hg
  set c := truncationCutoff χ ν with hc
  have hU := isOpen_upperHalfPlane.mem_nhds hx
  have hcθ : ContDiffOn ℝ 4 P.temperature upperHalfPlane :=
    hP.temperature_regular.contDiffOn.mono upperHalfPlane_subset_closed
  have hcc : ContDiffOn ℝ 2 c upperHalfPlane :=
    ((contDiff_truncationCutoff hχ).contDiffOn).of_le (by norm_num)
  have hcg : ContDiffOn ℝ 2 g upperHalfPlane := (contDiffOn_const.add hcθ).of_le (by norm_num)
  have heq : (truncatedProfile P χ ν).2 = fun y ↦ c y * g y := rfl
  have hθx : ContDiffAt ℝ 2 P.temperature x := (hcθ.of_le (by norm_num)).contDiffAt hU
  -- the derivatives of `g` are those of `θ̄`
  have hDg : ∀ k : ℕ, k ≠ 0 → k ≤ 2 →
      iteratedFDeriv ℝ k g x = iteratedFDeriv ℝ k P.temperature x := by
    intro k hk hk2
    have hθk : ContDiffAt ℝ k P.temperature x := hθx.of_le (by exact_mod_cast hk2)
    rw [show g = (fun _ ↦ m) + P.temperature from rfl,
      iteratedFDeriv_add_apply contDiffAt_const hθk, iteratedFDeriv_const_of_ne hk]
    simp
  -- the cutoff terms: `|x| < ν`, where the derivatives of `χ_ν` vanish, or `|g| ≤ 5 C ⟨x⟩^{1/3}`
  have hgx : r < ν ∨ |g x| ≤ 5 * C * (1 + r) ^ (1 / 3 : ℝ) := by
    by_cases hrν : r < ν
    · exact Or.inl hrν
    · push Not at hrν
      refine Or.inr ?_
      have h1 : (1 + 2 * ν) ^ (1 / 3 : ℝ) ≤ 2 * (1 + r) ^ (1 / 3 : ℝ) := by
        calc (1 + 2 * ν) ^ (1 / 3 : ℝ) ≤ (2 * (1 + r)) ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          _ = 2 ^ (1 / 3 : ℝ) * (1 + r) ^ (1 / 3 : ℝ) :=
              Real.mul_rpow (by norm_num) hr1.le
          _ ≤ 2 * (1 + r) ^ (1 / 3 : ℝ) := by
              gcongr
              calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
      have h2 := hθ0 x (le_of_lt hx)
      calc |g x| = |m + P.temperature x| := rfl
        _ ≤ m + |P.temperature x| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_of_nonneg hm0]
        _ ≤ 2 * (C * (2 * (1 + r) ^ (1 / 3 : ℝ))) + C * (1 + r) ^ (1 / 3 : ℝ) := by
            gcongr
            exact hmle.trans (by gcongr)
        _ = 5 * C * (1 + r) ^ (1 / 3 : ℝ) := by ring
  -- so `‖∇ᵏχ_ν‖ |g| ≤ 5 L C ⟨x⟩^{1/3 - k}` for `k = 1, 2`
  obtain ⟨hlow, hc1, hc2⟩ := hcut ν hν x hx0
  have hct : ∀ k : ℕ, k ≠ 0 → ‖iteratedFDeriv ℝ k c x‖ ≤ L / (1 + r) ^ k →
      ‖iteratedFDeriv ℝ k c x‖ * ‖g x‖ ≤ 5 * L * C * (1 + r) ^ ((1 / 3 : ℝ) - k) := by
    intro k hk hkb
    rcases hgx with hrν | hb
    · rw [hlow hrν k hk, norm_zero, zero_mul]
      positivity
    · rw [Real.norm_eq_abs, ← rpow_div_pow_eq_rpow_sub hr1]
      calc ‖iteratedFDeriv ℝ k c x‖ * |g x| ≤ L / (1 + r) ^ k * (5 * C * (1 + r) ^ (1 / 3 : ℝ)) :=
            mul_le_mul hkb hb (abs_nonneg _) (by positivity)
        _ = 5 * L * C * ((1 + r) ^ (1 / 3 : ℝ) / (1 + r) ^ k) := by ring
  have hc0 : ‖iteratedFDeriv ℝ 0 c x‖ ≤ 1 := by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have := truncationCutoff_mem_Icc hχ ν x
    rw [abs_of_nonneg this.1]; exact this.2
  -- the Leibniz rule on the open half-plane
  have hW : ∀ (k : ℕ) (f : ℝ^2 → ℝ),
      iteratedFDerivWithin ℝ k f upperHalfPlane x = iteratedFDeriv ℝ k f x :=
    fun k f ↦ iteratedFDerivWithin_of_isOpen k isOpen_upperHalfPlane hx
  have hLb : ∀ k : ℕ, k ≤ 2 → ‖iteratedFDeriv ℝ k (truncatedProfile P χ ν).2 x‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i c x‖ *
        ‖iteratedFDeriv ℝ (k - i) g x‖ := by
    intro k hk
    have h := norm_iteratedFDerivWithin_mul_le hcc hcg isOpen_upperHalfPlane.uniqueDiffOn hx
      (n := k) (by exact_mod_cast hk)
    simp only [hW] at h
    rw [heq]
    exact h
  have hg1 : ‖iteratedFDeriv ℝ 1 g x‖ ≤ C * (1 + r) ^ (-(2 / 3) : ℝ) := by
    rw [hDg 1 one_ne_zero (by norm_num)]; exact (hθ x hx).1
  have hg2 : ‖iteratedFDeriv ℝ 2 g x‖ ≤ C * (1 + r) ^ (-(5 / 3) : ℝ) := by
    rw [hDg 2 two_ne_zero le_rfl]; exact (hθ x hx).2
  have hr23 : (1 + r) ^ ((1 / 3 : ℝ) - (1 : ℕ)) = (1 + r) ^ (-(2 / 3) : ℝ) := by norm_num
  have hr53 : (1 + r) ^ ((1 / 3 : ℝ) - (2 : ℕ)) = (1 + r) ^ (-(5 / 3) : ℝ) := by norm_num
  have hcg1 := hct 1 one_ne_zero (by simpa using hc1)
  have hcg2 := hct 2 two_ne_zero hc2
  rw [hr23] at hcg1
  rw [hr53] at hcg2
  have hp : 0 ≤ (1 + r) ^ (-(2 / 3) : ℝ) := by positivity
  have hp' : 0 ≤ (1 + r) ^ (-(5 / 3) : ℝ) := by positivity
  have hK1 : 0 ≤ (C + 2 * L * C + 5 * L * C) * (1 + r) ^ (-(2 / 3) : ℝ) := by positivity
  have hK2 : 0 ≤ (C + 5 * L * C) * (1 + r) ^ (-(5 / 3) : ℝ) := by positivity
  refine ⟨by rw [heq]; exact (hcc.mul hcg).contDiffAt hU,
    (hLb 1 (by norm_num)).trans ?_, (hLb 2 le_rfl).trans ?_⟩
  -- first order: the two terms `χ_ν ∇g` and `∇χ_ν g`
  · have hs : ∑ i ∈ Finset.range (1 + 1), ((1 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i c x‖ *
        ‖iteratedFDeriv ℝ (1 - i) g x‖ = ‖iteratedFDeriv ℝ 0 c x‖ * ‖iteratedFDeriv ℝ 1 g x‖ +
          ‖iteratedFDeriv ℝ 1 c x‖ * ‖iteratedFDeriv ℝ 0 g x‖ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
        Nat.choose_self, Nat.cast_one, one_mul]
    rw [hs]
    have e1 : ‖iteratedFDeriv ℝ 0 c x‖ * ‖iteratedFDeriv ℝ 1 g x‖ ≤ C * (1 + r) ^ (-(2 / 3) : ℝ) :=
      (mul_le_mul hc0 hg1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have e2 : ‖iteratedFDeriv ℝ 1 c x‖ * ‖iteratedFDeriv ℝ 0 g x‖ ≤
        5 * L * C * (1 + r) ^ (-(2 / 3) : ℝ) := by
      rw [norm_iteratedFDeriv_zero]; exact hcg1
    nlinarith
  -- second order: the three terms `χ_ν ∇²g`, `2 ∇χ_ν ∇g` and `∇²χ_ν g`
  · have hs : ∑ i ∈ Finset.range (2 + 1), ((2 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i c x‖ *
        ‖iteratedFDeriv ℝ (2 - i) g x‖ = ‖iteratedFDeriv ℝ 0 c x‖ * ‖iteratedFDeriv ℝ 2 g x‖ +
          2 * (‖iteratedFDeriv ℝ 1 c x‖ * ‖iteratedFDeriv ℝ 1 g x‖) +
          ‖iteratedFDeriv ℝ 2 c x‖ * ‖iteratedFDeriv ℝ 0 g x‖ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
        Nat.choose_self, Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat, one_mul]
      change ‖iteratedFDeriv ℝ 0 c x‖ * ‖iteratedFDeriv ℝ 2 g x‖ +
          2 * ‖iteratedFDeriv ℝ 1 c x‖ * ‖iteratedFDeriv ℝ 1 g x‖ +
          ‖iteratedFDeriv ℝ 2 c x‖ * ‖iteratedFDeriv ℝ 0 g x‖ = _
      ring
    rw [hs]
    have e1 : ‖iteratedFDeriv ℝ 0 c x‖ * ‖iteratedFDeriv ℝ 2 g x‖ ≤ C * (1 + r) ^ (-(5 / 3) : ℝ) :=
      (mul_le_mul hc0 hg2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have e2 : ‖iteratedFDeriv ℝ 1 c x‖ * ‖iteratedFDeriv ℝ 1 g x‖ ≤
        L * C * (1 + r) ^ (-(5 / 3) : ℝ) := by
      have h1 : ‖iteratedFDeriv ℝ 1 c x‖ ≤ L / (1 + r) := hc1
      calc ‖iteratedFDeriv ℝ 1 c x‖ * ‖iteratedFDeriv ℝ 1 g x‖ ≤
            L / (1 + r) * (C * (1 + r) ^ (-(2 / 3) : ℝ)) :=
            mul_le_mul h1 hg1 (norm_nonneg _) (by positivity)
        _ = L * C * ((1 + r) ^ (-(2 / 3) : ℝ) / (1 + r) ^ 1) := by ring
        _ = L * C * (1 + r) ^ (-(5 / 3) : ℝ) := by
            rw [rpow_div_pow_eq_rpow_sub hr1]; norm_num
    have e3 : ‖iteratedFDeriv ℝ 2 c x‖ * ‖iteratedFDeriv ℝ 0 g x‖ ≤
        5 * L * C * (1 + r) ^ (-(5 / 3) : ℝ) := by
      rw [norm_iteratedFDeriv_zero]; exact hcg2
    nlinarith

end Temperature

/-! ### The far weights against the weights of `η` -/

/-- The far weights are at most three times `φ_{g,2}` on the quadrant: `p₆₅ |x|^{1/7}` is a
multiple `2.39` of the last term of `φ₂ ≤ φ_{g,2}`, and `p₉₂ |x|^{α_{g,n}}` a multiple
`p₉₁/p₈₁ = 2.2` of the last term of `φ_{g,2}`. The forcing bound uses it to bound `ρ |η₁|` by the
component `μ_{g,2} φ_{g,2} η₁` of the energy. -/
theorem farWeight_le_growWeight (j : Fin 2) {x : ℝ^2} (hx : x ∈ quadrant) :
    farWeight j x ≤ 3 * growWeight 1 x := by
  have hx0 : 0 < x 0 := hx.1
  fin_cases j
  · simp only [farWeight, growWeight, decayWeight, decayCoeff, decayExponent, growCoeff,
      growWeightExponent, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [Fin.castLE, Fin.natAdd, Fin.isValue]
    norm_num [abs_of_pos hx0]
    have h1 : 0 ≤ x 0 ^ (-(1 / 2) : ℝ) * (19257 / 50000 * ‖x‖ ^ (-(5 / 2) : ℝ) +
      8253 / 62500 * ‖x‖ ^ (-(3 / 2) : ℝ) + 90783 / 500000 * ‖x‖ ^ (-(1 / 6) : ℝ)) := by positivity
    have h2 : 0 ≤ ‖x‖ ^ (-(1 / 4) : ℝ) := by positivity
    have h3 : 0 ≤ ‖x‖ ^ (1 / 4 : ℝ) := by positivity
    have h4 : 0 ≤ ‖x‖ ^ (growExponent : ℝ) := by positivity
    have h5 : 0 ≤ ‖x‖ ^ (1 / 7 : ℝ) := by positivity
    linarith
  · simp only [farWeight, growWeight, decayWeight, decayCoeff, decayExponent, growCoeff,
      growWeightExponent, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [Fin.castLE, Fin.natAdd, Fin.isValue]
    norm_num [abs_of_pos hx0]
    have h1 : 0 ≤ x 0 ^ (-(1 / 2) : ℝ) * (19257 / 50000 * ‖x‖ ^ (-(5 / 2) : ℝ) +
      8253 / 62500 * ‖x‖ ^ (-(3 / 2) : ℝ) + 90783 / 500000 * ‖x‖ ^ (-(1 / 6) : ℝ)) := by positivity
    have h2 : 0 ≤ ‖x‖ ^ (-(1 / 4) : ℝ) := by positivity
    have h3 : 0 ≤ ‖x‖ ^ (1 / 4 : ℝ) := by positivity
    have h4 : 0 ≤ ‖x‖ ^ (growExponent : ℝ) := by positivity
    have h5 : 0 ≤ ‖x‖ ^ (1 / 7 : ℝ) := by positivity
    linarith

/-- The far weights are at most `⟨x⟩^{1/2}`: their exponents `1/7`, `α_{g,n}` are below `1/2` and
their coefficients below `1`. -/
theorem farWeight_le_rpow (j : Fin 2) (x : ℝ^2) : farWeight j x ≤ (1 + ‖x‖) ^ (1 / 2 : ℝ) := by
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hle : ‖x‖ ^ farExponent j ≤ (1 + ‖x‖) ^ (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow (norm_nonneg x) (by linarith) (farExponent_nonneg j)).trans
      (Real.rpow_le_rpow_of_exponent_le h1 (by
        fin_cases j <;> norm_num [farExponent, growExponent]))
  have hc : 0 ≤ farCoeff j ∧ farCoeff j ≤ 1 := by
    fin_cases j <;> norm_num [farCoeff, decayCoeff, growCoeff]
  rw [farWeight_eq]
  calc farCoeff j * ‖x‖ ^ farExponent j ≤ 1 * (1 + ‖x‖) ^ (1 / 2 : ℝ) :=
        mul_le_mul hc.2 hle (by positivity) zero_le_one
    _ = (1 + ‖x‖) ^ (1 / 2 : ℝ) := one_mul _

/-! ### The forcing of the outer equation -/

namespace SplitHistory

variable (S : SplitHistory) (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ)

/-- **The forcing `ρ G` of the outer equation** (6.94)-(6.95) for `ξ₁ ρ` with the far weight
`ρ = farWeight j`: with the transport field `V = c_l x + u_tot` of the rescaled system,
`G = 2 c_ω ∂ᵧθ̄₀ - V·∇∂ᵧθ̄₀ - ∂ᵧu_tot·∇θ_tot`, in ordinary partial derivatives (the outer domain
lies in the open quadrant). On the active support it is the forcing
`SplitHistory.outerForcingField` of the outer characteristics (`FarFieldCharacteristics.lean`). -/
def outerForcing (j : Fin 2) (x : ℝ^2) (t : ℝ) : ℝ :=
  farWeight j x * (2 * S.cω t * (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x -
    ((S.cl t * x 0 + S.velocity t x 0) *
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2)) x +
      (S.cl t * x 1 + S.velocity t x 1) *
        (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2)) x) -
    ((∂[(1 : Fin 2)] (fun y ↦ S.velocity t y 0)) x *
        (∂[(0 : Fin 2)] (fun y ↦ S.sol.temperature y t)) x +
      (∂[(1 : Fin 2)] (fun y ↦ S.velocity t y 1)) x *
        (∂[(1 : Fin 2)] (fun y ↦ S.sol.temperature y t)) x))

variable {S P χ ν} {D : FiniteRankData}

/-- **The temperature gradient beyond the modes**: on the horizon of a bootstrap history, at a
point of the open upper half-plane outside the disc of radius `2 L₂` (where `Ŵ₂ = 0`),
`∇θ_tot = ∇θ̄₀ + (η₁, ξ₁)`. Here `L₂` is the support size of the modes: they vanish outside the
box `[-L₂, L₂] × [0, L₂]`. With this identity the equation of `ξ₁` beyond the modes is the
`y`-derivative of the temperature equation (`FarFieldCharacteristics.lean`), and `ρ |∇θ_tot|` is
bounded by the energy. Proof: `W₁ = W - Ŵ₂` on the horizon, `Ŵ₂` vanishes at the point, and the
components `η`, `ξ` of `W` are the derivatives of `θ - θ̄₀` on the open half-plane. -/
theorem IsBootstrapHistory.partialDeriv_temperature_eq {ν₂ δ : ℝ}
    (h : S.IsBootstrapHistory P D χ ν ν₂ δ) (hP : P.Spec) (hχ : IsTruncationCutoff χ) {sd : ℝ}
    {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D sd b) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) {x : ℝ^2} (hx : 0 < x 1) (hxL : 2 * b.support < ‖x‖) :
    (∂[(0 : Fin 2)] (fun y ↦ S.sol.temperature y t)) x =
        (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) x + (S.remainder t).eta x ∧
      (∂[(1 : Fin 2)] (fun y ↦ S.sol.temperature y t)) x =
        (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x + (S.remainder t).xi x := by
  obtain ⟨_, k, _, _, _, T, hA, hT₀⟩ := h.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht
  have hk := hA.order
  have hθ : ContDiff ℝ 2 fun y ↦ S.sol.temperature y t :=
    ((hA.slices t ht').2.1).of_le (by exact_mod_cast (show 2 ≤ k + 1 by omega))
  have hθd : DifferentiableAt ℝ (fun y ↦ S.sol.temperature y t) x :=
    (hθ.differentiable (by norm_num)) x
  have hpd : DifferentiableAt ℝ (truncatedProfile P χ ν).2 x :=
    ((((contDiffOn_truncatedProfile hP hχ).2.mono upperHalfPlane_subset_closed).contDiffAt
      (isOpen_upperHalfPlane.mem_nhds hx)).differentiableAt (by norm_num))
  set Θ : ℝ^2 → ℝ := fun y ↦ S.sol.temperature y t - (truncatedProfile P χ ν).2 y
  have hrem := h.split.eq_sub t ht
  have hzero : ∀ i : Fin 3, (S.finiteRankPart P D χ ν t).component i x = 0 := fun i ↦
    FiniteRankData.duhamelSum_component_eq_zero (fun m τ j z hτ hz hzL ↦ hb.support.2 m τ j z
      hτ hz hzL) ht.1 i hx.le (lt_abs_or_lt_of_two_mul_lt_norm hx.le hxL)
  have hη : (S.remainder t).eta x = (∂[(0 : Fin 2)] Θ) x := by
    rw [hrem, PerturbationState.sub_eta, Pi.sub_apply,
      show (S.finiteRankPart P D χ ν t).eta x = 0 from hzero 1, sub_zero]
    exact PerturbationState.ofScalars_eta_eqOn
      (fun y ↦ S.sol.vorticity y t - (truncatedProfile P χ ν).1 y) Θ hx
  have hξ : (S.remainder t).xi x = (∂[(1 : Fin 2)] Θ) x := by
    rw [hrem, PerturbationState.sub_xi, Pi.sub_apply,
      show (S.finiteRankPart P D χ ν t).xi x = 0 from hzero 2, sub_zero]
    exact PerturbationState.ofScalars_xi_eqOn
      (fun y ↦ S.sol.vorticity y t - (truncatedProfile P χ ν).1 y) Θ hx
  rw [hη, hξ, partialDeriv_sub hθd hpd, partialDeriv_sub hθd hpd]
  constructor <;> ring

end SplitHistory

/-- **The far bound of `ξ₁` from the energy**: at a time with `E_{4,m}(t) ≤ E_*`, on the outer
domain `|x| ≥ ν/2` of the quadrant, `|ξ₁(x)| ρ_j(x) ≤ E_*/μ_{g,3}` for both far weights `ρ_j`.
Beyond the circle this is all that the energy says about `ξ₁`; the forcing bound and the
comparisons of the terms with `ξ₁` use it. Proof: the outer part of `E_{4,m}`
(`modifiedEnergy₄_eq_max`, `le_outerEnergy`), whose two couplings `1` and `μ_{g,3}` are at least
`μ_{g,3}`. -/
theorem SplitHistory.abs_remainder_xi_mul_farWeight_le {S : SplitHistory} {χ : ℝ → ℝ} {ν t : ℝ}
    (hEt : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold) (j : Fin 2) {x : ℝ^2}
    (hx : x ∈ outerDomain ν) :
    |(S.remainder t).xi x| * farWeight j x ≤ energyThreshold / growScale 2 := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hg2 := growScale_pos 2
  have hEm : outerEnergy ν (S.remainder t) ≤ ENNReal.ofReal energyThreshold := by
    have h := hEt
    change modifiedEnergy₄ ν (S.remainder t) (S.perturbation P χ ν t) ≤ _ at h
    rw [modifiedEnergy₄_eq_max] at h
    exact (le_max_right _ _).trans h
  have h := (le_outerEnergy (W₁ := S.remainder t) j hx).trans hEm
  rw [ENNReal.ofReal_le_ofReal_iff hE0, abs_mul, abs_of_nonneg (farWeight_nonneg j x)] at h
  have hs : (growScale 2 : ℝ) ≤ outerScale j := by
    fin_cases j
    · exact (show (growScale 2 : ℝ) ≤ 1 from growScale_le_one 2)
    · exact (show (growScale 2 : ℝ) ≤ growScale 2 from le_rfl)
  rw [le_div_iff₀ hg2]
  have hp : 0 ≤ |(S.remainder t).xi x| * farWeight j x :=
    mul_nonneg (abs_nonneg _) (farWeight_nonneg j x)
  calc |(S.remainder t).xi x| * farWeight j x * growScale 2 ≤
        |(S.remainder t).xi x| * farWeight j x * outerScale j :=
        mul_le_mul_of_nonneg_left hs hp
    _ = outerScale j * (|(S.remainder t).xi x| * farWeight j x) := by ring
    _ ≤ energyThreshold := h

/-- **The forcing bound (6.100)-(6.101)**: from `P.Spec`, the support of the modes and the
weighted bound of the vorticity of `Ŵ₂`, there are `C_G` (depending on the profile, the cutoff,
`C_V` and the modes only) and `ν₁' ≥ ν₁` such that for `ν ≥ ν₁'`, `δ ≤ ν₁'⁻¹`, every bootstrap
history and every time of the horizon under the bootstrap assumption and (6.91), at every point
of the outer domain with `|x| ≤ 2 S(t)`, the weighted forcing of the outer equation obeys
`μ_j |ρ G| ≤ C_G ν^{-1/32}`. With `r = |x|`: `ρ ≤ ⟨x⟩^{1/2}`, `‖∇θ̄₀‖ ≲ ⟨x⟩^{-2/3}`,
`‖∇²θ̄₀‖ ≲ ⟨x⟩^{-5/3}` (including the cutoff terms with `m_ν`), `|V| ≲ ⟨x⟩` and
`|∇u_tot| ≲ ⟨x⟩^{-1/32}` by (6.97), `|c_ω| ≲ 1` from the normalization and the strain bound of the
weighted class, and `ρ |∇θ_tot| ≲ 1` from `∇θ_tot = ∇θ̄₀ + (η₁, ξ₁)` beyond the modes, the
components `μ_{g,2} φ_{g,2} η₁` and `μ_j ρ ξ₁` of `E_{4,m}` and `ρ ≤ 3 φ_{g,2}`. So the three terms
of `ρ G` are `O(⟨x⟩^{-1/32})`, and `⟨x⟩^{-1/32} ≤ 2 ν^{-1/32}` beyond the circle. This is the
forcing bound of the far-field estimate `OuterEstimate`; `outerEstimate_of_characteristics`
(`FarFieldCharacteristics.lean`) uses it. The threshold `ν₁'` includes `ν ≥ 4 L₂ + 1`, so that
the modes vanish on the outer domain. -/
theorem exists_abs_outerForcing_le (hP : P.Spec) {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) {χ : ℝ → ℝ} {ν₂ CV ν₁ : ℝ} (hν₁ : 1 ≤ ν₁)
    (hV : FiniteRankVorticityBound P D χ ν₂ CV ν₁) :
    ∃ CG ν₁', 0 ≤ CG ∧ ν₁ ≤ ν₁' ∧ ∀ ν, ν₁' ≤ ν → ∀ δ, δ ≤ ν₁'⁻¹ →
      ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ →
      ∀ t ∈ Icc 0 S.horizon, runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold →
        (∀ s ∈ Icc 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < nonlinearModeBound k) →
        ∀ j : Fin 2, ∀ x ∈ outerDomain ν, ‖x‖ ≤ 2 * S.support t →
          outerScale j * |S.outerForcing P χ ν j x t| ≤ CG * ν ^ (-(1 / 32) : ℝ) := by
  -- if `χ` is not a truncation cutoff, no history is admissible and nothing is to prove
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨0, ν₁, le_rfl, le_rfl, fun ν _ δ _ S hS ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := hS.admissible
    exact absurd hA.cutoff hχ
  obtain ⟨Cu, νU, hCu, hνU, hU⟩ := exists_abs_velocity_le hP hν₁ hV
  obtain ⟨νF, CF, hνF, -, hCF, hF⟩ := exists_abs_rescaledStrain_le
  obtain ⟨MP, hMP, hPM⟩ := exists_sourceNorm_truncatedProfile_le hP hχ
  obtain ⟨K, hK, hTb⟩ := exists_norm_iteratedFDeriv_truncatedTemperature_le hP hχ
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  set M := perturbationClassBound CV with hMdef
  have hM0 : 0 ≤ M := perturbationClassBound_nonneg CV
  have hg1 := growScale_pos 1
  have hg2 := growScale_pos 2
  -- the constants: `|c_ω| ≤ C_ω`, `ρ (|∂ₓθ_tot| + |∂ᵧθ_tot|) ≤ B` and `|ρ G| ≤ A ⟨x⟩^{-1/32}`
  set Cω := |P.spatialRate| / 2 + CF * (M + MP) with hCω
  have hCω0 : 0 ≤ Cω := by positivity
  set B := 2 * K + 3 * E / growScale 1 + E / growScale 2 with hB
  have hB0 : 0 ≤ B := by positivity
  set A := 2 * Cω * K + 2 * (|P.spatialRate| + Cu) * K + Cu * B with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨2 * A, max (max νU (4 / νF)) (4 * b.support + 1), by positivity,
    hνU.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun ν hν δ hδ S hS t ht hrun hmode j x hx hxS ↦ ?_⟩
  have hνU' : νU ≤ ν := ((le_max_left _ _).trans (le_max_left _ _)).trans hν
  have hν1 : 1 ≤ ν := hν₁.trans (hνU.trans hνU')
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν1
  have hδU : δ ≤ νU⁻¹ := hδ.trans (inv_anti₀ (lt_of_lt_of_le one_pos (hν₁.trans hνU))
    ((le_max_left _ _).trans (le_max_left _ _)))
  have hδν₁ : δ ≤ ν₁⁻¹ := hδU.trans (inv_anti₀ (lt_of_lt_of_le one_pos hν₁) hνU)
  have hδF : δ ≤ νF / 4 := by
    have h := hδ.trans (inv_anti₀ (by positivity) ((le_max_right _ _).trans (le_max_left _ _)))
    rwa [inv_div] at h
  have hνL : 4 * b.support + 1 ≤ ν := (le_max_right _ _).trans hν
  have hx0 : 0 < x 0 := hx.1.1
  have hx1 : 0 < x 1 := hx.1.2
  have hxν : ν / 2 ≤ ‖x‖ := hx.2
  have hxL : 2 * b.support < ‖x‖ := by linarith
  set r := ‖x‖ with hr
  have hr1 : 0 < 1 + r := by positivity
  have hr1' : (1 : ℝ) ≤ 1 + r := by linarith [norm_nonneg x]
  -- the velocity
  obtain ⟨hdu, hu0, hu1⟩ := hU ν hνU' δ hδU S hS.toIsSupportedHistory t ht hrun
    (fun s hs ↦ hmode s (Ico_subset_Icc_self hs)) x hx1 (hS.norm_lt_cutoffRadius ht hxS)
  have hrp : (1 + r) ^ (-(1 / 32) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr1' (by norm_num)
  have hrp0 : 0 ≤ (1 + r) ^ (-(1 / 32) : ℝ) := by positivity
  have hx0r : x 0 ≤ r := (le_abs_self _).trans (abs_apply_le_norm x 0)
  have hx1r : x 1 ≤ r := (le_abs_self _).trans (abs_apply_le_norm x 1)
  -- the rate `c_ω`: the normalization `c_ω = c_l/2 + u_x(0)` and the strain of the weighted class
  have hEt : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold :=
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t ⟨ht.1, le_rfl⟩).trans hrun.le
  obtain ⟨hV₁, hV₂⟩ := hV ν (hνU.trans hνU') δ hδν₁ S hS.toIsSupportedHistory t ht hrun
    fun s hs ↦ hmode s (Ico_subset_Icc_self hs)
  obtain ⟨hPX, hPL⟩ := hPM ν hν1
  obtain ⟨hIS, hc2, hwX, hwL⟩ :=
    hS.total_vorticity_mem_weighted hP hχ hν1 ht hEt hV₁ hV₂ hMP hPX hPL
  have hstrain := (hF hIS (by linarith) hwX hwL).1
  obtain ⟨_, _, _, _, _, T, hAd, hT₀⟩ := hS.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht
  have hnorm := (hAd.solution.normalization t ht').2.2.1
  have hcl := hS.cl_eq ht
  have hcω : |S.cω t| ≤ Cω := by
    rw [hnorm, hcl]
    have : |P.spatialRate / 2 + rescaledStrain (S.scale t) (fun q ↦ S.sol.streamFunction q t)|
        ≤ |P.spatialRate| / 2 + CF * (M + MP) := by
      refine (abs_add_le _ _).trans (add_le_add (by rw [abs_div, abs_two]) hstrain)
    exact this
  -- the truncated temperature
  obtain ⟨hTc, hT1, hT2⟩ := hTb ν hν1 x hx1
  set θ₀ := (truncatedProfile P χ ν).2 with hθ₀
  have hd1 : ∀ i : Fin 2, |(∂[i] θ₀) x| ≤ K * (1 + r) ^ (-(2 / 3) : ℝ) := fun i ↦ by
    have := norm_partialDeriv_le_norm_fderiv i θ₀ x
    rw [Real.norm_eq_abs, ← norm_iteratedFDeriv_one] at this
    exact this.trans hT1
  have hd2 : ∀ i : Fin 2, |(∂[i] (∂[(1 : Fin 2)] θ₀)) x| ≤ K * (1 + r) ^ (-(5 / 3) : ℝ) :=
    fun i ↦ (abs_partialDeriv_partialDeriv_le hTc i 1).trans hT2
  -- the weight
  have hρ0 : 0 ≤ farWeight j x := farWeight_nonneg j x
  have hρ1 : farWeight j x ≤ (1 + r) ^ (1 / 2 : ℝ) := farWeight_le_rpow j x
  have hρ2 : farWeight j x ≤ 3 * growWeight 1 x := farWeight_le_growWeight j hx.1
  have hr16 : (1 + r) ^ (1 / 2 : ℝ) * (1 + r) ^ (-(2 / 3) : ℝ) ≤ (1 + r) ^ (-(1 / 32) : ℝ) := by
    rw [← Real.rpow_add hr1]
    exact Real.rpow_le_rpow_of_exponent_le hr1' (by norm_num)
  have hr76 : (1 + r) ^ (1 / 2 : ℝ) * (1 + r) ^ (-(5 / 3) : ℝ) * (1 + r) ≤
      (1 + r) ^ (-(1 / 32) : ℝ) := by
    rw [← Real.rpow_add hr1]
    nth_rewrite 2 [← Real.rpow_one (1 + r)]
    rw [← Real.rpow_add hr1]
    exact Real.rpow_le_rpow_of_exponent_le hr1' (by norm_num)
  have hr23 : (1 + r) ^ (1 / 2 : ℝ) * (1 + r) ^ (-(2 / 3) : ℝ) ≤ 1 :=
    hr16.trans hrp
  -- the energy components `η₁ φ_{g,2}` and `ξ₁ ρ`
  have hEm : innerEnergy ν (S.remainder t) (S.perturbation P χ ν t) ≤ ENNReal.ofReal E ∧
      outerEnergy ν (S.remainder t) ≤ ENNReal.ofReal E := by
    have h := hEt
    change modifiedEnergy₄ ν (S.remainder t) (S.perturbation P χ ν t) ≤ _ at h
    rw [modifiedEnergy₄_eq_max] at h
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  have hη : |(S.remainder t).eta x| * growWeight 1 x ≤ E / growScale 1 := by
    have h := (le_innerEnergy (W₁ := S.remainder t) (W := S.perturbation P χ ν t) (ν := ν)
      (.grow 1) (p := x) ⟨hx.1, fun h ↦ absurd h (by decide)⟩).trans hEm.1
    rw [ENNReal.ofReal_le_ofReal_iff hE0] at h
    simp only [EnergyComponent.scale, EnergyComponent.value, PerturbationState.component_one,
      abs_mul, abs_of_pos (growWeight_pos 1 hx.1)] at h
    rw [le_div_iff₀ hg1]
    linarith
  have hξ : |(S.remainder t).xi x| * farWeight j x ≤ E / growScale 2 :=
    SplitHistory.abs_remainder_xi_mul_farWeight_le hEt j hx
  -- the temperature gradient: `∇θ_tot = ∇θ̄₀ + (η₁, ξ₁)` beyond the modes, so `ρ |∇θ_tot| ≲ 1`
  obtain ⟨hθx, hθy⟩ := hS.partialDeriv_temperature_eq hP hχ hb ht hx1 hxL
  have hρθ0 : farWeight j x * |(∂[(0 : Fin 2)] (fun y ↦ S.sol.temperature y t)) x| ≤
      K + 3 * E / growScale 1 := by
    rw [hθx]
    calc farWeight j x * |(∂[(0 : Fin 2)] θ₀) x + (S.remainder t).eta x|
        ≤ farWeight j x * |(∂[(0 : Fin 2)] θ₀) x| + farWeight j x * |(S.remainder t).eta x| := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hρ0
      _ ≤ K + 3 * E / growScale 1 := by
          have e1 : farWeight j x * |(∂[(0 : Fin 2)] θ₀) x| ≤ K := by
            calc farWeight j x * |(∂[(0 : Fin 2)] θ₀) x| ≤
                  (1 + r) ^ (1 / 2 : ℝ) * (K * (1 + r) ^ (-(2 / 3) : ℝ)) :=
                  mul_le_mul hρ1 (hd1 0) (abs_nonneg _) (by positivity)
              _ = K * ((1 + r) ^ (1 / 2 : ℝ) * (1 + r) ^ (-(2 / 3) : ℝ)) := by ring
              _ ≤ K * 1 := mul_le_mul_of_nonneg_left hr23 hK
              _ = K := mul_one K
          have e2 : farWeight j x * |(S.remainder t).eta x| ≤ 3 * E / growScale 1 := by
            calc farWeight j x * |(S.remainder t).eta x| ≤
                  3 * growWeight 1 x * |(S.remainder t).eta x| :=
                  mul_le_mul_of_nonneg_right hρ2 (abs_nonneg _)
              _ = 3 * (|(S.remainder t).eta x| * growWeight 1 x) := by ring
              _ ≤ 3 * (E / growScale 1) := by linarith
              _ = 3 * E / growScale 1 := by ring
          linarith
  have hρθ1 : farWeight j x * |(∂[(1 : Fin 2)] (fun y ↦ S.sol.temperature y t)) x| ≤
      K + E / growScale 2 := by
    rw [hθy]
    calc farWeight j x * |(∂[(1 : Fin 2)] θ₀) x + (S.remainder t).xi x|
        ≤ farWeight j x * |(∂[(1 : Fin 2)] θ₀) x| + farWeight j x * |(S.remainder t).xi x| := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hρ0
      _ ≤ K + E / growScale 2 := by
          have e1 : farWeight j x * |(∂[(1 : Fin 2)] θ₀) x| ≤ K := by
            calc farWeight j x * |(∂[(1 : Fin 2)] θ₀) x| ≤
                  (1 + r) ^ (1 / 2 : ℝ) * (K * (1 + r) ^ (-(2 / 3) : ℝ)) :=
                  mul_le_mul hρ1 (hd1 1) (abs_nonneg _) (by positivity)
              _ = K * ((1 + r) ^ (1 / 2 : ℝ) * (1 + r) ^ (-(2 / 3) : ℝ)) := by ring
              _ ≤ K * 1 := mul_le_mul_of_nonneg_left hr23 hK
              _ = K := mul_one K
          have e2 : farWeight j x * |(S.remainder t).xi x| ≤ E / growScale 2 := by
            rw [mul_comm]; exact hξ
          linarith
  -- the three terms `2 c_ω ∂ᵧθ̄₀`, `V·∇∂ᵧθ̄₀` and `∂ᵧu_tot·∇θ_tot` of `G`, with `|V| ≲ ⟨x⟩`
  have hV0 : |S.cl t * x 0 + S.velocity t x 0| ≤ (|P.spatialRate| + Cu) * (1 + r) := by
    rw [hcl]
    have h1 : |S.velocity t x 0| ≤ Cu * r := by
      refine hu0.trans ?_
      rw [abs_of_pos hx0]
      calc Cu * x 0 * (1 + r) ^ (-(1 / 32) : ℝ) ≤ Cu * x 0 * 1 :=
            mul_le_mul_of_nonneg_left hrp (by positivity)
        _ ≤ Cu * r := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hx0r hCu
    calc |P.spatialRate * x 0 + S.velocity t x 0| ≤ |P.spatialRate| * r + Cu * r := by
          refine (abs_add_le _ _).trans (add_le_add ?_ h1)
          rw [abs_mul, abs_of_pos hx0]
          exact mul_le_mul_of_nonneg_left hx0r (abs_nonneg _)
      _ ≤ (|P.spatialRate| + Cu) * (1 + r) := by linarith [abs_nonneg P.spatialRate]
  have hV1 : |S.cl t * x 1 + S.velocity t x 1| ≤ (|P.spatialRate| + Cu) * (1 + r) := by
    rw [hcl]
    have h1 : |S.velocity t x 1| ≤ Cu * r := by
      refine hu1.trans ?_
      calc Cu * x 1 * (1 + r) ^ (-(1 / 32) : ℝ) ≤ Cu * x 1 * 1 :=
            mul_le_mul_of_nonneg_left hrp (by positivity)
        _ ≤ Cu * r := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hx1r hCu
    calc |P.spatialRate * x 1 + S.velocity t x 1| ≤ |P.spatialRate| * r + Cu * r := by
          refine (abs_add_le _ _).trans (add_le_add ?_ h1)
          rw [abs_mul, abs_of_pos hx1]
          exact mul_le_mul_of_nonneg_left hx1r (abs_nonneg _)
      _ ≤ (|P.spatialRate| + Cu) * (1 + r) := by linarith [abs_nonneg P.spatialRate]
  set q := (1 + r) ^ (-(1 / 32) : ℝ) with hq
  have T1 : farWeight j x * |2 * S.cω t * (∂[(1 : Fin 2)] θ₀) x| ≤ 2 * Cω * K * q := by
    rw [abs_mul, abs_mul, abs_two]
    calc farWeight j x * (2 * |S.cω t| * |(∂[(1 : Fin 2)] θ₀) x|) =
          2 * |S.cω t| * (farWeight j x * |(∂[(1 : Fin 2)] θ₀) x|) := by ring
      _ ≤ 2 * Cω * (K * q) := by
          refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
          calc farWeight j x * |(∂[(1 : Fin 2)] θ₀) x| ≤
                (1 + r) ^ (1 / 2 : ℝ) * (K * (1 + r) ^ (-(2 / 3) : ℝ)) :=
                mul_le_mul hρ1 (hd1 1) (abs_nonneg _) (by positivity)
            _ = K * ((1 + r) ^ (1 / 2 : ℝ) * (1 + r) ^ (-(2 / 3) : ℝ)) := by ring
            _ ≤ K * q := mul_le_mul_of_nonneg_left hr16 hK
      _ = 2 * Cω * K * q := by ring
  have hVD : ∀ (v : ℝ) (i : Fin 2), |v| ≤ (|P.spatialRate| + Cu) * (1 + r) →
      farWeight j x * |v * (∂[i] (∂[(1 : Fin 2)] θ₀)) x| ≤ (|P.spatialRate| + Cu) * K * q := by
    intro v i hv
    rw [abs_mul]
    calc farWeight j x * (|v| * |(∂[i] (∂[(1 : Fin 2)] θ₀)) x|) ≤
          (1 + r) ^ (1 / 2 : ℝ) * ((|P.spatialRate| + Cu) * (1 + r) *
            (K * (1 + r) ^ (-(5 / 3) : ℝ))) :=
          mul_le_mul hρ1 (mul_le_mul hv (hd2 i) (abs_nonneg _) (by positivity)) (by positivity)
            (by positivity)
      _ = (|P.spatialRate| + Cu) * K *
          ((1 + r) ^ (1 / 2 : ℝ) * (1 + r) ^ (-(5 / 3) : ℝ) * (1 + r)) := by ring
      _ ≤ (|P.spatialRate| + Cu) * K * q :=
          mul_le_mul_of_nonneg_left hr76 (by positivity)
  have T2 := hVD _ 0 hV0
  have T2' := hVD _ 1 hV1
  have hUD : ∀ (i : Fin 2) (w : ℝ) (Bw : ℝ), farWeight j x * |w| ≤ Bw →
      farWeight j x * |(∂[(1 : Fin 2)] (fun y ↦ S.velocity t y i)) x * w| ≤ Cu * q * Bw := by
    intro i w Bw hw
    rw [abs_mul]
    calc farWeight j x * (|(∂[(1 : Fin 2)] (fun y ↦ S.velocity t y i)) x| * |w|) =
          |(∂[(1 : Fin 2)] (fun y ↦ S.velocity t y i)) x| * (farWeight j x * |w|) := by ring
      _ ≤ Cu * q * Bw :=
          mul_le_mul (hdu 1 i) hw (by positivity) (by positivity)
  have T3 := hUD 0 _ _ hρθ0
  have T3' := hUD 1 _ _ hρθ1
  -- assembly: the couplings are at most `1`, and `⟨x⟩^{-1/32} ≤ 2 ν^{-1/32}` beyond the circle
  have hos : outerScale j ≤ 1 := by
    fin_cases j
    · exact (show (1 : ℝ) ≤ 1 from le_rfl)
    · exact (show (growScale 2 : ℝ) ≤ 1 from growScale_le_one 2)
  have hG : |S.outerForcing P χ ν j x t| ≤ A * q := by
    unfold SplitHistory.outerForcing
    rw [abs_mul, abs_of_nonneg hρ0]
    set a1 := 2 * S.cω t * (∂[(1 : Fin 2)] θ₀) x
    set a2 := (S.cl t * x 0 + S.velocity t x 0) * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] θ₀)) x
    set a3 := (S.cl t * x 1 + S.velocity t x 1) * (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] θ₀)) x
    set a4 := (∂[(1 : Fin 2)] (fun y ↦ S.velocity t y 0)) x *
      (∂[(0 : Fin 2)] (fun y ↦ S.sol.temperature y t)) x
    set a5 := (∂[(1 : Fin 2)] (fun y ↦ S.velocity t y 1)) x *
      (∂[(1 : Fin 2)] (fun y ↦ S.sol.temperature y t)) x
    have habs : |a1 - (a2 + a3) - (a4 + a5)| ≤ |a1| + |a2| + |a3| + |a4| + |a5| := by
      have := abs_sub (a1 - (a2 + a3)) (a4 + a5)
      have := abs_sub a1 (a2 + a3)
      have := abs_add_le a2 a3
      have := abs_add_le a4 a5
      linarith
    have hq0 : 0 ≤ q := hrp0
    calc farWeight j x * |a1 - (a2 + a3) - (a4 + a5)| ≤
          farWeight j x * |a1| + farWeight j x * |a2| + farWeight j x * |a3| +
            farWeight j x * |a4| + farWeight j x * |a5| := by
          have := mul_le_mul_of_nonneg_left habs hρ0
          linarith
      _ ≤ 2 * Cω * K * q + (|P.spatialRate| + Cu) * K * q + (|P.spatialRate| + Cu) * K * q +
            Cu * q * (K + 3 * E / growScale 1) + Cu * q * (K + E / growScale 2) := by
          linarith
      _ = A * q := by rw [hA, hB]; ring
  have hqν : q ≤ 2 * ν ^ (-(1 / 32) : ℝ) := one_add_norm_rpow_le hν0 hxν
  calc outerScale j * |S.outerForcing P χ ν j x t| ≤ 1 * (A * q) :=
        mul_le_mul hos hG (abs_nonneg _) zero_le_one
    _ = A * q := one_mul _
    _ ≤ A * (2 * ν ^ (-(1 / 32) : ℝ)) := mul_le_mul_of_nonneg_left hqν hA0
    _ = 2 * A * ν ^ (-(1 / 32) : ℝ) := by ring

end Euler.BoundaryBlowup
