/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.SplitHistory
public import EulerBlowup.Boundary.Stability.ProfileBounds
public import BoussinesqBlowup.Boundary.FiniteRank.Regularity
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets

/-!
# Regularity of split histories in wall coordinates

## Motivation

The continuity argument of the bootstrap of `E_{4,m}` has two regularity hypotheses besides the
continuity of the energy: the jet identity `ξ_xx(0) = η_xy(0)` of the perturbation, and the
continuity of `ξ₁` on the circle `|x| = ν/2`, where the inner and the outer components of the
energy meet. Do the split histories have them? (step 4 of the Euler outline; questions
`bb-steps` and `bb-euler`)

## The idea

The regularity of a split history that the bootstrap of `E_{4,m}` uses besides the continuity of
`E_{4,m}`, Part I, Sections 6.4-6.5:

* the cutoff `χ_ν = χ̃(|x|/ν)²` is `C⁴` (it is `1` near the origin), so the truncated profile
  `(ω̄₀, θ̄₀) = (χ_ν ω̄, χ_ν (m_ν + θ̄))` of (6.64) is `C⁴` on the closed upper half-plane;
* `ξ_xx(0) = η_xy(0)` for the perturbation `W(t) = (ω - ω̄₀, ∇(θ - θ̄₀))`, as origin limits
  (`originLimit`): both are the origin limit of `∂ₓ∂ₓ∂ᵧ(θ - θ̄₀)` on the open upper half-plane;
* `ξ₁(t)` is continuous at the points of the circle `|x| = ν/2` of the quadrant: when
  `2 L₂ < ν/2`, `Ŵ₂(t)` vanishes near the circle (its modes vanish on the closed half-plane
  outside the box `[-L₂, L₂] × [0, L₂]`, (6.92)) and `ξ₁ = ξ`.

## Main results

* `contDiff_truncationCutoff`: the cutoff `truncationCutoff χ ν` of the profile is `C⁴` (all
  truncation cutoffs `χ`, all `ν`).
* `contDiffOn_truncatedProfile`: the truncated profile is `C⁴` on the closed upper half-plane
  (all profiles with `P.Spec`, all truncation cutoffs).
* `SplitHistory.xxDerivAtOrigin_perturbation_xi`: `ξ_xx(0) = η_xy(0)` for the perturbation of a
  split history whose temperature slice is `C²` (all such histories and times).
* `SplitHistory.continuousAt_remainder_xi`: `ξ₁(t)` is continuous on the circle `|x| = ν/2` of
  the quadrant when `2 L₂ < ν/2` (all split histories with the split on the horizon and the
  space-time certificates of the modes).

## Relations

The cutoff `truncationCutoff` is defined in `ProfileBounds.lean` and the truncated profile in
`Interfaces/Statements.lean`; the support of the modes is the field `support` of
`SpaceTimeSpec`. `exists_modifiedEnergy₄_lt_of_certificates` (`NonlinearStability.lean`) passes
the jet identity and the continuity on the circle to the abstract bootstrap
`modifiedEnergy₄_lt_of_certificates` (`Bootstrap.lean`). `contDiffOn_truncatedProfile` is used
by more than ten modules of this folder, wherever the truncated profile is differentiated;
`FiniteRankBounds.lean` and `NonlinearModes.lean` also use the jet identity.

## What stays open

Nothing in this module. The regularity `C²` of the temperature slice is a hypothesis of the two
statements about histories; admissible histories have it.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.64), (6.92), Section 6.5.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup
open PDE (eqOn_partialDeriv)
open scoped ENNReal Topology ContDiff

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ} {ν : ℝ}

/-! ### The truncated profile -/

/-- **The cutoff `χ_ν = χ̃(|x|/ν)²` of the truncated profile is `C⁴`**: away from the origin the
norm is smooth, and on the ball of radius `|ν|` the cutoff is `1` (for `ν = 0` it is constant). -/
theorem contDiff_truncationCutoff (hχ : IsTruncationCutoff χ) :
    ContDiff ℝ 4 (truncationCutoff χ ν) := by
  have hχ4 : ContDiff ℝ 4 χ := hχ.contDiff.of_le (by simp)
  by_cases hν : ν = 0
  · subst hν
    have h : truncationCutoff χ 0 = fun _ ↦ χ 0 ^ 2 := by
      funext x; simp [truncationCutoff]
    rw [h]
    exact contDiff_const
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0
    have hν' : 0 < |ν| := abs_pos.2 hν
    have h1 : truncationCutoff χ ν =ᶠ[𝓝 0] fun _ ↦ 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ^2) hν'] with y hy
      have hy' : ‖y‖ < |ν| := by simpa using hy
      have hq : |‖y‖ / ν| ≤ 1 := by
        rw [abs_div, abs_norm, div_le_one hν']
        exact hy'.le
      simp [truncationCutoff, hχ.eq_one _ hq]
    exact contDiffAt_const.congr_of_eventuallyEq h1
  · have hn : ContDiffAt ℝ 4 (fun y : ℝ^2 ↦ ‖y‖) x := contDiffAt_norm ℝ hx0
    exact (hχ4.contDiffAt.comp x (hn.div_const ν)).pow 2

/-- **The truncated profile is `C⁴` on the closed upper half-plane**: `ω̄₀ = χ_ν ω̄` and
`θ̄₀ = χ_ν (m_ν + θ̄)` of Part I (6.64), with the `C^{4,1}` profile of `P.Spec`. -/
theorem contDiffOn_truncatedProfile (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ContDiffOn ℝ 4 (truncatedProfile P χ ν).1 {x | 0 ≤ x 1} ∧
      ContDiffOn ℝ 4 (truncatedProfile P χ ν).2 {x | 0 ≤ x 1} := by
  have hc := (contDiff_truncationCutoff (ν := ν) hχ).contDiffOn (s := {x : ℝ^2 | 0 ≤ x 1})
  exact ⟨hc.mul hP.vorticity_regular.contDiffOn,
    hc.mul (contDiffOn_const.add hP.temperature_regular.contDiffOn)⟩

/-! ### The jets of the perturbation at the origin -/

namespace SplitHistory

variable (S : SplitHistory)

/-- **`ξ_xx(0) = η_xy(0)` for the perturbation** `W(t) = (ω - ω̄₀, ∇(θ - θ̄₀))` of a split history:
on the open upper half-plane `∂ₓ∂ₓξ = ∂ₓ∂ₓ∂ᵧ(θ - θ̄₀) = ∂ₓ∂ᵧ∂ₓ(θ - θ̄₀) = ∂ₓ∂ᵧη` for a `C²`
temperature slice, and the origin limits only see the open upper half-plane. -/
theorem xxDerivAtOrigin_perturbation_xi (hP : P.Spec) (hχ : IsTruncationCutoff χ) {t : ℝ}
    (hθ : ContDiff ℝ 2 fun x ↦ S.sol.temperature x t) :
    xxDerivAtOrigin (S.perturbation P χ ν t).xi =
      mixedDerivAtOrigin (S.perturbation P χ ν t).eta := by
  set Θ : ℝ^2 → ℝ := fun x ↦ S.sol.temperature x t - (truncatedProfile P χ ν).2 x
  have hΘ : ContDiffOn ℝ 2 Θ upperHalfPlane :=
    hθ.contDiffOn.sub ((((contDiffOn_truncatedProfile hP hχ).2).mono
      upperHalfPlane_subset_closed).of_le (by norm_num))
  have hcomm := Boussinesq.eqOn_partialDeriv_comm hΘ
  have hξ := PerturbationState.ofScalars_xi_eqOn
    (fun x ↦ S.sol.vorticity x t - (truncatedProfile P χ ν).1 x) Θ
  have hη := PerturbationState.ofScalars_eta_eqOn
    (fun x ↦ S.sol.vorticity x t - (truncatedProfile P χ ν).1 x) Θ
  change xxDerivAtOrigin (PerturbationState.ofScalars _ Θ).xi =
    mixedDerivAtOrigin (PerturbationState.ofScalars _ Θ).eta
  rw [xxDerivAtOrigin_congr hξ, mixedDerivAtOrigin_congr hη]
  exact originLimit_congr (eqOn_partialDeriv isOpen_upperHalfPlane hcomm.symm 0)

/-! ### `ξ₁` near the circle `|x| = ν/2` -/

/-- **`ξ₁(t)` is continuous on the circle `|x| = ν/2`** of the quadrant, for a split history
whose temperature slice is `C²`, when `2 L₂ < ν/2` for the support size `L₂` of the modes: the
points of the closed half-plane with `|y| > 2 L₂` lie outside the box `[-L₂, L₂] × [0, L₂]`, so
near the circle `Ŵ₂(t) = 0` and `ξ₁ = ξ = ∂ᵧ(θ - θ̄₀)`. -/
theorem continuousAt_remainder_xi (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hsplit : S.IsSplit P D χ ν) {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) (hL : 2 * b.support < ν / 2) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) (hθ : ContDiff ℝ 2 fun x ↦ S.sol.temperature x t) {x : ℝ^2}
    (hx : x ∈ inflowSet ν) : ContinuousAt (S.remainder t).xi x := by
  set Θ : ℝ^2 → ℝ := fun x ↦ S.sol.temperature x t - (truncatedProfile P χ ν).2 x
  have hx1 : 0 < x 1 := hx.1.2
  have hU : {y : ℝ^2 | 0 < y 1 ∧ 2 * b.support < ‖y‖} ∈ 𝓝 x :=
    (isOpen_upperHalfPlane.inter (isOpen_lt continuous_const continuous_norm)).mem_nhds
      ⟨hx1, show 2 * b.support < ‖x‖ by rw [hx.2]; exact hL⟩
  have heq : (S.remainder t).xi =ᶠ[𝓝 x] ∂[(1 : Fin 2)] Θ := by
    filter_upwards [hU] with y hy
    have h0 : (S.finiteRankPart P D χ ν t).component 2 y = 0 :=
      FiniteRankData.duhamelSum_component_eq_zero (fun m τ j z hτ hz hzL ↦ hb.support.2 m τ j z
        hτ hz hzL) ht.1 2 hy.1.le (lt_abs_or_lt_of_two_mul_lt_norm hy.1.le hy.2)
    rw [hsplit.eq_sub t ht, PerturbationState.sub_xi, Pi.sub_apply,
      show (S.finiteRankPart P D χ ν t).xi y = 0 from h0, sub_zero]
    exact PerturbationState.ofScalars_xi_eqOn
      (fun x ↦ S.sol.vorticity x t - (truncatedProfile P χ ν).1 x) Θ hy.1
  have hΘ : ContDiffAt ℝ 2 Θ x :=
    (hθ.contDiffOn.sub ((((contDiffOn_truncatedProfile hP hχ).2).mono
      upperHalfPlane_subset_closed).of_le (by norm_num))).contDiffAt
      (isOpen_upperHalfPlane.mem_nhds hx1)
  have hd : ContinuousAt (∂[(1 : Fin 2)] Θ) x :=
    (hΘ.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const
  exact hd.congr heq.symm

end SplitHistory

end Euler.BoundaryBlowup
