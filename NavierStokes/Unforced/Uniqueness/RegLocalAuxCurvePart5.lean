/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegLocalAuxCurvePart4

/-!
# The convolution of two square integrable functions is continuous

## Motivation

The joint continuity of the advection symbol needs the continuity in the frequency of each
convolution. This module proves it. It serves the local existence of the regularity step of the
chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

The convolution of the library, `(p ∗ q)(ξ) = ∫ p(η) q(ξ - η) dη`, is the convolution of
Mathlib for the multiplication of complex numbers. The second factor `q` is approximated in `L²`
by a continuous function `g` with compact support. The convolution `p ∗ g` is continuous, and
`|(p ∗ q)(ξ) - (p ∗ g)(ξ)| ≤ ‖p‖_{L²} ‖q - g‖_{L²}` at every `ξ`. So `p ∗ q` is a uniform limit of
continuous functions.

## Main results

* **general lemma** `Breakdown.SmoothFlow.continuous_convC`: for functions `p`, `q` on `ℝ³` that are
  measurable up to null sets and have finite `L²` norms, `ξ ↦ (p ∗ q)(ξ)` is continuous.

## Relations

Uses `NavierStokes.Unforced.Uniqueness.RegLocalAuxCurvePart4`. Used by
`Breakdown.SmoothFlow.continuousOn_advectionBilin_curve` in
`NavierStokes.Unforced.Uniqueness.RegLocalAuxCurvePart3`.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private theorem memLp_two_of {q : Space → ℂ} (hq : AEStronglyMeasurable q volume)
    (hq2 : ∫⁻ η, ‖q η‖ₑ ^ 2 ≠ ⊤) : MemLp q 2 volume := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  rw [eLpNorm_two_eq hq]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hq2

private theorem lintegral_sq_ne_top_of_memLp {g : Space → ℂ} (hg : MemLp g 2 volume) :
    ∫⁻ η, ‖g η‖ₑ ^ 2 ≠ ⊤ := by
  have h := hg.eLpNorm_lt_top
  rw [eLpNorm_two_eq hg.aestronglyMeasurable] at h
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
  exact lt_irrefl _ h

/-- For functions `p`, `q` on `ℝ³` that are measurable up to null sets and have finite `L²` norms,
`ξ ↦ (p ∗ q)(ξ)` is continuous. -/
theorem continuous_convC {p q : Space → ℂ} (hp : AEStronglyMeasurable p volume)
    (hq : AEStronglyMeasurable q volume) (hp2 : ∫⁻ η, ‖p η‖ₑ ^ 2 ≠ ⊤) (hq2 : ∫⁻ η, ‖q η‖ₑ ^ 2 ≠ ⊤) :
    Continuous (convC p q) := by
  have hpL := memLp_two_of hp hp2
  have hqL := memLp_two_of hq hq2
  have hloc : LocallyIntegrable p volume := hpL.locallyIntegrable (by norm_num)
  set P : ℝ≥0∞ := (∫⁻ η, ‖p η‖ₑ ^ 2) ^ (1 / 2 : ℝ) with hP
  have hPtop : P ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hp2).ne
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  have hpos : 0 < ε / (2 * (P.toReal + 1)) := by positivity
  obtain ⟨g, hgc, hgq, hgcont, hgL⟩ :=
    hqL.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (ENNReal.ofReal_pos.2 hpos).ne'
  refine ⟨convC p g, ?_, fun y => hεu ?_⟩
  · rw [convC_eq_convolution]
    exact hgc.continuous_convolution_right (L := ContinuousLinearMap.mul ℂ ℂ) hloc hgcont
  · rw [← edist_lt_ofReal, eDist_eq_eNorm_sub,
      convC_sub_right hp hq hgcont.aestronglyMeasurable hp2 hq2 (lintegral_sq_ne_top_of_memLp hgL) y]
    refine lt_of_le_of_lt (enorm_convC_le _ _ hp (hq.sub hgcont.aestronglyMeasurable) y) ?_
    have e : (∫⁻ η, ‖(q - g) η‖ₑ ^ 2) ^ (1 / 2 : ℝ) = eLpNorm (q - g) 2 volume :=
      (eLpNorm_two_eq (hq.sub hgcont.aestronglyMeasurable)).symm
    rw [e]
    calc P * eLpNorm (q - g) 2 volume ≤ ENNReal.ofReal P.toReal * ENNReal.ofReal (ε / (2 * (P.toReal + 1))) := by
          rw [ENNReal.ofReal_toReal hPtop]
          gcongr
      _ = ENNReal.ofReal (P.toReal * (ε / (2 * (P.toReal + 1)))) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      _ < ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_lt_ofReal_iff hε]
          have hP0 : 0 ≤ P.toReal := ENNReal.toReal_nonneg
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith

end Breakdown.SmoothFlow
