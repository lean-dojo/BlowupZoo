/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegLocalAuxSymm

/-!
# The convolution of two square integrable functions: a bound and linearity

## Motivation

The advection symbol is a sum of convolutions of square integrable functions. This module gives
the two facts about such convolutions that the continuity proofs use. It serves the local
existence of the regularity step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

For square integrable `p` and `q` the function `η ↦ p(η) q(ξ - η)` is integrable by the
Cauchy–Schwarz inequality, and `|(p ∗ q)(ξ)| ≤ ‖p‖_{L²} ‖q‖_{L²}` because the reflection and
translation `η ↦ ξ - η` preserves the `L²` norm. Integrability makes the convolution linear in
each factor.

## Main results

* **general lemma** `Breakdown.SmoothFlow.integrable_convC_integrand`: if moreover both `L²` norms
  are finite, `η ↦ p(η) q(ξ - η)` is integrable.
* **general lemma** `Breakdown.SmoothFlow.convC_sub_left`, `Breakdown.SmoothFlow.convC_sub_right`:
  for square integrable functions, `p ∗ q - p' ∗ q = (p - p') ∗ q` and
  `p ∗ q - p ∗ q' = p ∗ (q - q')` at every `ξ`.

## Relations

Uses the definition `Breakdown.SmoothFlow.convC` through
`NavierStokes.Unforced.Uniqueness.RegLocalAuxSymm`. Used by
`NavierStokes.Unforced.Uniqueness.RegLocalAuxCurvePart3` and
`NavierStokes.Unforced.Uniqueness.RegLocalAuxCurvePart5`.

The proofs use `ENNReal.rpow_two` of Mathlib.

The module uses the shared lemmas `Breakdown.SmoothFlow.enorm_convC_le` of
`NavierStokes.Unforced.Uniqueness.RegDefs`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private theorem lintegral_mul_comp_sub_le {p q : Space → ℂ} (hp : AEStronglyMeasurable p volume)
    (hq : AEStronglyMeasurable q volume) (ξ : Space) :
    ∫⁻ η, ‖p η‖ₑ * ‖q (ξ - η)‖ₑ ≤
      (∫⁻ η, ‖p η‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ η, ‖q η‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hp.eNorm
    (aesm_shift hq ξ).eNorm
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h2
  have e : ∫⁻ η, ‖q (ξ - η)‖ₑ ^ 2 = ∫⁻ η, ‖q η‖ₑ ^ 2 :=
    lintegral_sub_left_eq_self (fun η => ‖q η‖ₑ ^ 2) ξ
  rw [e] at h2
  exact h2

/-- If `p` and `q` are measurable up to null sets and `∫ |p|²` and `∫ |q|²` are finite, then
`η ↦ p η * q (ξ - η)` is integrable for every `ξ`. -/
theorem integrable_convC_integrand {p q : Space → ℂ} (hp : AEStronglyMeasurable p volume)
    (hq : AEStronglyMeasurable q volume) (hp2 : ∫⁻ η, ‖p η‖ₑ ^ 2 ≠ ⊤) (hq2 : ∫⁻ η, ‖q η‖ₑ ^ 2 ≠ ⊤)
    (ξ : Space) : Integrable (fun η => p η * q (ξ - η)) volume := by
  refine ⟨hp.mul (aesm_shift hq ξ), ?_⟩
  show ∫⁻ η, ‖p η * q (ξ - η)‖ₑ < ⊤
  simp only [eNorm_mul]
  refine lt_of_le_of_lt (lintegral_mul_comp_sub_le hp hq ξ) ?_
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hp2)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hq2)

theorem convC_sub_left {p p' q : Space → ℂ} (hp : AEStronglyMeasurable p volume)
    (hp' : AEStronglyMeasurable p' volume) (hq : AEStronglyMeasurable q volume)
    (hp2 : ∫⁻ η, ‖p η‖ₑ ^ 2 ≠ ⊤) (hp2' : ∫⁻ η, ‖p' η‖ₑ ^ 2 ≠ ⊤) (hq2 : ∫⁻ η, ‖q η‖ₑ ^ 2 ≠ ⊤)
    (ξ : Space) : convC p q ξ - convC p' q ξ = convC (fun η => p η - p' η) q ξ := by
  unfold convC
  rw [← integral_sub (integrable_convC_integrand hp hq hp2 hq2 ξ)
    (integrable_convC_integrand hp' hq hp2' hq2 ξ)]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  simp only [sub_mul]

theorem convC_sub_right {p q q' : Space → ℂ} (hp : AEStronglyMeasurable p volume)
    (hq : AEStronglyMeasurable q volume) (hq' : AEStronglyMeasurable q' volume)
    (hp2 : ∫⁻ η, ‖p η‖ₑ ^ 2 ≠ ⊤) (hq2 : ∫⁻ η, ‖q η‖ₑ ^ 2 ≠ ⊤) (hq2' : ∫⁻ η, ‖q' η‖ₑ ^ 2 ≠ ⊤)
    (ξ : Space) : convC p q ξ - convC p q' ξ = convC p (fun η => q η - q' η) ξ := by
  unfold convC
  rw [← integral_sub (integrable_convC_integrand hp hq hp2 hq2 ξ)
    (integrable_convC_integrand hp hq' hp2 hq2' ξ)]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  simp only [mul_sub]

end Breakdown.SmoothFlow
