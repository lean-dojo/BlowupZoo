/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.PressureMollifyAux
public import NavierStokes.Unforced.Uniqueness.FundSolMeanValue
import PDE.Analysis.LinearAlgebra.LinearMap

/-!
# Mollified fields: divergence and potential

## Motivation

The pressure defect is compared for a test field and for its mollification. For that one
needs the divergence of the mollified field and the potential of that divergence
(question `unforced`). This module computes them, for the uniqueness step of the chain `space`.

## The idea

Mollification is convolution with a smooth compactly supported function, so it commutes
with derivatives: the divergence of the mollified field is the mollification of the
divergence. The potential of a mollified function `ζ` is the convolution of `ζ` with the
potential of the mollifier, by associativity of convolution. Outside the ball of radius `ρ`
the potential of the mollifier is the kernel. So at a point at distance at least `ρ` from
the support of `ζ`, the potential of the mollified function equals the potential of `ζ`, and
the difference of the two potentials has compact support.

## Main results

* **general lemma** `Breakdown.Internal.PressureMollify.contDiff_mollify`,
  `Breakdown.Internal.PressureMollify.hasCompactSupport_mollify`: the mollification of a
  smooth compactly supported field is smooth, and compactly supported for `ρ > 0`.
* **general lemma** `Breakdown.Internal.PressureMollify.divergenceAt_mollify`: the divergence of
  `mollify ρ ϕ` is the convolution of `div ϕ` with the mollifier.
* **general lemma** `Breakdown.Internal.PressureMollify.potential_convolution_mollifier`: the
  potential of `ζ * mollifier ρ` is `ζ * potential (mollifier ρ)`.
* **general lemma** `Breakdown.Internal.PressureMollify.potential_mollified_eq`: at a point `x₀`
  with `|x₀ - s| ≥ ρ` for all `s` in the support of `ζ`, the potential of `ζ * mollifier ρ` equals
  the potential of `ζ`.
* **general lemma** `Breakdown.Internal.PressureMollify.hasCompactSupport_potential_sub`: the
  difference of the two potentials has compact support.

And four further lemmas.

## Relations

The module uses `Breakdown.FundSol.potential_mollifier_eq_kernel` of
`NavierStokes.Unforced.Uniqueness.FundSolMeanValue` and
`NavierStokes.Unforced.Uniqueness.PressureMollifyAux`.
`NavierStokes.Unforced.Uniqueness.PressureMollify`,
`NavierStokes.Unforced.Frac.SpacePressureMollify` and
`NavierStokes.Unforced.Frac.SpaceForced` use the results.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Convolution
open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Internal.PressureMollify

theorem contDiff_mollify (ρ : ℝ) {ϕ : Space → Space} (hϕ : ContDiff ℝ ∞ ϕ)
    (hc : HasCompactSupport ϕ) : ContDiff ℝ ∞ (FundSol.mollify ρ ϕ) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (FundSol.contDiff_mollifier_aux ρ).continuous.locallyIntegrable hϕ

theorem hasCompactSupport_mollify {ρ : ℝ} (hρ : 0 < ρ) {ϕ : Space → Space}
    (hc : HasCompactSupport ϕ) : HasCompactSupport (FundSol.mollify ρ ϕ) :=
  (FundSol.hasCompactSupport_mollifier hρ).convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) hc

theorem divergenceAt_mollify_apply (ρ : ℝ) {ϕ : Space → Space} (hϕ : ContDiff ℝ ∞ ϕ)
    (hc : HasCompactSupport ϕ) (x : Space) :
    divergenceAt (FundSol.mollify ρ ϕ) x =
      (FundSol.mollifier ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] divergenceAt ϕ) x := by
  have hm : LocallyIntegrable (FundSol.mollifier ρ) volume :=
    (FundSol.contDiff_mollifier_aux ρ).continuous.locallyIntegrable
  have hd : Continuous (fderiv ℝ ϕ) := hϕ.continuous_fderiv infty_ne_zero
  have hdc : HasCompactSupport (fderiv ℝ ϕ) := hc.fderiv (𝕜 := ℝ)
  have hF : HasFDerivAt (FundSol.mollify ρ ϕ)
      ((FundSol.mollifier ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR Space, volume]
        fderiv ℝ ϕ) x) x :=
    hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hm
      (hϕ.of_le (by exact_mod_cast le_top)) x
  have : CompleteSpace (Space →L[ℝ] Space) := complete_of_proper
  rw [divergenceAt_eq_comp, Function.comp_apply, hF.fderiv, convolution_def, convolution_def,
    ← divergenceMap.integral_comp_comm (hdc.convolutionExists_right _ hm hd x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp [divergenceMap_apply, divergenceAt]

/-- For a smooth field `ϕ` with compact support, the divergence of `FundSol.mollify ρ ϕ` is the
convolution of `divergenceAt ϕ` with `FundSol.mollifier ρ`. -/
theorem divergenceAt_mollify (ρ : ℝ) {ϕ : Space → Space} (hϕ : ContDiff ℝ ∞ ϕ)
    (hc : HasCompactSupport ϕ) :
    divergenceAt (FundSol.mollify ρ ϕ) =
      (divergenceAt ϕ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] FundSol.mollifier ρ) := by
  funext x
  rw [divergenceAt_mollify_apply ρ hϕ hc x, ← convolution_flip, flip_lsmul_real]

/-- For `ρ > 0` and a smooth `ζ` with compact support, the potential of `ζ ⋆ FundSol.mollifier ρ` is
`ζ ⋆ FundSol.potential (FundSol.mollifier ρ)`. Here `FundSol.potential g` is the convolution of `g`
with the kernel `-1/(4π|z|)`. -/
theorem potential_convolution_mollifier {ρ : ℝ} (hρ : 0 < ρ) {ζ : Space → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (x₀ : Space) :
    FundSol.potential (ζ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] FundSol.mollifier ρ) x₀ =
      (ζ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] FundSol.potential (FundSol.mollifier ρ)) x₀ := by
  have hm : Continuous (FundSol.mollifier ρ) := (FundSol.contDiff_mollifier_aux ρ).continuous
  have hmc := FundSol.hasCompactSupport_mollifier hρ
  have hK := FundSol.locallyIntegrable_kernel
  have hKn : LocallyIntegrable (fun x => ‖FundSol.kernel x‖) volume := fun x => (hK x).norm
  have hmK : Continuous ((fun x => ‖FundSol.mollifier ρ x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      fun x => ‖FundSol.kernel x‖) :=
    hmc.norm.continuous_convolution_left _ hm.norm hKn
  exact convolution_assoc (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun a b c => by simp [mul_assoc]) hζ.continuous.aestronglyMeasurable
    hm.aestronglyMeasurable FundSol.measurable_kernel.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y =>
      hζc.convolutionExists_left_of_continuous_right _ hζ.continuous.locallyIntegrable hm y)
    (Filter.Eventually.of_forall fun y =>
      hmc.norm.convolutionExists_left _ hm.norm hKn y)
    (hζc.norm.convolutionExists_left_of_continuous_right _ hζ.continuous.norm.locallyIntegrable
      hmK x₀)

/-- For `ρ > 0` and smooth `ζ` with compact support, the potentials of `ζ ⋆ FundSol.mollifier ρ` and
`ζ` agree at distance at least `ρ` from the support of `ζ`. In symbols, `FundSol.potential (ζ ⋆
FundSol.mollifier ρ) x₀ = FundSol.potential ζ x₀` if `ρ ≤ ‖x₀ - s‖` for all `s` in `tsupport ζ`. -/
theorem potential_mollified_eq {ρ : ℝ} (hρ : 0 < ρ) {ζ : Space → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) {x₀ : Space}
    (hx : ∀ s ∈ tsupport ζ, ρ ≤ ‖x₀ - s‖) :
    FundSol.potential (ζ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] FundSol.mollifier ρ) x₀ =
      FundSol.potential ζ x₀ := by
  rw [potential_convolution_mollifier hρ hζ hζc, convolution_def]
  conv_rhs => rw [FundSol.potential, convolution_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  by_cases hs : s ∈ tsupport ζ
  · simp only
    rw [FundSol.potential_mollifier_eq_kernel hρ (hx s hs)]
  · simp [image_eq_zero_of_notMem_tsupport hs]

/-- For `ρ > 0` and a smooth `ζ` with compact support, `FundSol.potential (ζ ⋆ FundSol.mollifier ρ)
- FundSol.potential ζ` has compact support. -/
theorem hasCompactSupport_potential_sub {ρ : ℝ} (hρ : 0 < ρ) {ζ : Space → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) :
    HasCompactSupport (FundSol.potential (ζ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      FundSol.mollifier ρ) - FundSol.potential ζ) := by
  refine HasCompactSupport.intro (hζc.isCompact.add (isCompact_closedBall (0 : Space) ρ))
    fun x hx => ?_
  have h : ∀ s ∈ tsupport ζ, ρ ≤ ‖x - s‖ := by
    intro s hs
    by_contra hlt'
    have hlt := not_le.1 hlt'
    apply hx
    have hmem : x - s ∈ Metric.closedBall (0 : Space) ρ := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hlt.le
    simpa using Set.add_mem_add hs hmem
  rw [Pi.sub_apply, potential_mollified_eq hρ hζ hζc h, sub_self]

end Breakdown.Internal.PressureMollify
