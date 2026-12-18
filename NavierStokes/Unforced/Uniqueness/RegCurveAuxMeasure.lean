/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegToolkit
public import PDE.Analysis.Complex.Definitions

/-!
# The weighted measures `(1 + |ξ|)ᵏ dξ` on the frequency space

We define the weighted measures `(1 + |ξ|)ᵏ dξ` on the frequency space `ℝ³` and embed the Sobolev
classes into their `L¹` spaces. The measure is `Breakdown.SmoothFlow.weightedVolume`, and
`Breakdown.SmoothFlow.memLp_weightedVolume_of_hsNormSq` says that a measurable symbol with
`‖f‖_{H^{k+2}}` finite is integrable for the measure of weight `k`.
`NavierStokes.Unforced.Uniqueness.RegCurve` uses both, and its measure
`Breakdown.SmoothFlow.weightL1Measure` has the same definition.

## Motivation

The smoothness in time of a solution is proved in the spaces `L¹((1 + |ξ|)ᵏ dξ)`, which control
`k` derivatives of the physical field. This module defines the measures and embeds the Sobolev
classes. It serves the regularity step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

The measure has the density `(1 + |ξ|)ᵏ` against Lebesgue measure, so an integral for it is the
Lebesgue integral of the function times the weight. By the Cauchy–Schwarz inequality,
`∫ (1 + |ξ|)ᵏ |f| dξ ≤ C ‖f‖_{H^{k+2}}`, because `(1 + |ξ|)^{2k} (1 + |ξ|²)^{-(k+2)}` is
integrable on `ℝ³`.

## Main results

* **definition** `Breakdown.SmoothFlow.weightedVolume`: the measure `(1 + |ξ|)ᵏ dξ` on `ℝ³`.
* **general lemma** `Breakdown.SmoothFlow.lintegral_weightedVolume`: the integral of a nonnegative
  function `g` for this measure is `∫ (1 + |ξ|)ᵏ g(ξ) dξ`.
* **general lemma** `Breakdown.SmoothFlow.memLp_weightedVolume_of_hsNormSq`: a measurable symbol
  with `‖f‖_{H^{k+2}}` finite is integrable for the measure of weight `k`.
* **general lemma** `Breakdown.SmoothFlow.weighted_ac`, `Breakdown.SmoothFlow.volume_ac`,
  `Breakdown.SmoothFlow.lintegral_weighted`, in the last section of the file: basic facts that
  several modules use. Each has its own docstring.

## Relations

Uses `Breakdown.SmoothFlow.weightedFreqL1_le` of `NavierStokes.Unforced.Uniqueness.RegToolkit`.
The measure is used by ten modules, among them `NavierStokes.Unforced.Uniqueness.RegCurveAuxBilin`,
`NavierStokes.Unforced.Uniqueness.RegCurveAuxMult` and
`NavierStokes.Unforced.Uniqueness.RegPhysAuxPressurePart1`. The measure
`Breakdown.SmoothFlow.weightL1Measure` of `NavierStokes.Unforced.Uniqueness.RegCurve` has the same
definition.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

/-- The measure `(1 + |ξ|)ᵏ dξ` on `ℝ³`. -/
def weightedVolume (k : ℕ) : Measure Space :=
  volume.withDensity (fun ξ => ENNReal.ofReal ((1 + ‖ξ‖) ^ k))

/-- The integral of a function `g` with values in `[0, ∞]` for the measure `weightedVolume k` is
`∫ (1 + |ξ|)ᵏ g(ξ) dξ`. -/
theorem lintegral_weightedVolume (k : ℕ) (g : Space → ℝ≥0∞) :
    ∫⁻ ξ, g ξ ∂weightedVolume k = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * g ξ := by
  unfold weightedVolume
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

/-- A symbol `f` that is measurable up to a null set with `hsNormSq (k + 2) f` finite is integrable
for the measure `weightedVolume k`, that is `(1 + |ξ|)ᵏ dξ`. -/
theorem memLp_weightedVolume_of_hsNormSq {k : ℕ} {f : Space → Coef}
    (hm : AEStronglyMeasurable f volume) (hs : hsNormSq (k + 2) f < ⊤) :
    MemLp f 1 (weightedVolume k) := by
  obtain ⟨C, hC⟩ := weightedFreqL1_le k
  have hm' : AEStronglyMeasurable f (weightedVolume k) :=
    hm.mono_ac (withDensity_absolutelyContinuous _ _)
  refine (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 ?_
  rw [eLpNorm_one_eq_lintegral_eNorm hm', lintegral_weightedVolume]
  exact lt_of_le_of_lt (hC f)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hs.ne))

end Breakdown.SmoothFlow

/-! ### Lemmas shared by several modules -/

namespace Breakdown.SmoothFlow

section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal FourierTransform Topology

/-- The measure `weightedVolume k` on `ℝ³`, with the density `(1 + ‖ξ‖) ^ k`, is absolutely
continuous with respect to Lebesgue measure. -/
theorem weighted_ac (k : ℕ) : weightedVolume k ≪ (volume : Measure Space) :=
  withDensity_absolutelyContinuous _ _

/-- Lebesgue measure on `ℝ³` is absolutely continuous with respect to `weightedVolume k`, the
measure with the density `(1 + ‖ξ‖) ^ k`. The density is measurable and positive everywhere. -/
theorem volume_ac (k : ℕ) : (volume : Measure Space) ≪ weightedVolume k :=
  withDensity_absolutelyContinuous' (measurable_weight k).aemeasurable
    (Eventually.of_forall fun ξ => (ENNReal.ofReal_pos.mpr (by positivity)).ne')

/-- For an almost everywhere measurable `g : ℝ³ → [0, ∞]`,
`∫⁻ ξ, g ξ ∂weightedVolume k = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * g ξ`. -/
theorem lintegral_weighted {k : ℕ} {g : Space → ℝ≥0∞} (hg : AEMeasurable g) :
    ∫⁻ ξ, g ξ ∂weightedVolume k = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * g ξ :=
  lintegral_withDensity_eq_lintegral_mul₀ (measurable_weight k).aemeasurable hg

end

end Breakdown.SmoothFlow
