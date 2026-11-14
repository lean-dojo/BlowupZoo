/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Boundary.Regularity.Gevrey
public import Euler.Mean.Localization.ScaledCutoff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Uniform bounds for the rescaled boundary operator

The paper's cutoff is `χ(y) = χₒ(ℓy)`. Its derivatives grow like `ℓⁿ`, which is compensated by the
`ℓ⁻¹` from the L³ scaling of the support, as remarked after (3.22). The amplitude
`cutoffGevreyAmplitude` of the rescaled cutoff is independent of `ℓ ∈ (0, 1]`, so the boundary
operator has uniform factorial bounds with radius 1024.

## Main definitions

* `scaledCutoffOperatorAmplitude`: the `ℓ`-independent amplitude of the rescaled cutoff operators.
* `scaledBoundaryOperatorAmplitude`: the amplitude of the rescaled boundary operator.

## Main results

* `scaledCutoff_amplitude`: the Gevrey amplitude of the rescaled cutoff does not depend on `ℓ`.
* `scaledBoundaryOperator_gevrey`: uniform factorial bounds for the rescaled boundary operator.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerMeanCutoffCurl Euler.Gevrey
open scoped ContDiff

/-- The cube root of the volume of the unit ball in ℝ³. -/
def cutoffUnitBallFactor : ℝ := (Real.pi * 4 / 3) ^ (1/3 : ℝ)

/-- The unit ball factor is nonnegative. -/
private theorem cutoffUnitBallFactor_nonneg : 0 ≤ cutoffUnitBallFactor := by cas

/-- `vol(B_R)^{1/3} = R · cutoffUnitBallFactor`. -/
private theorem closedBall_volume_oneThird (R : ℝ) (hR : 0 ≤ R) :
    (volume (Metric.closedBall (0 : ℝ^3) R)).toReal ^ (1/3 : ℝ) = R * cutoffUnitBallFactor := by
  rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal (by positivity),
    Real.mul_rpow (pow_nonneg hR 3) (by positivity), ← Real.rpow_natCast_mul hR]
  norm_num [cutoffUnitBallFactor]

/-- The size constant in the Gevrey bounds for the rescaled cutoff. -/
def scaledCutoffGevreySize : ℝ := (9 * (1 + 3 / Euler.GevreyCutoff.bumpMass)^2)^3

/-- The rescaled cutoff size constant is nonnegative. -/
private theorem scaledCutoffGevreySize_nonneg : 0 ≤ scaledCutoffGevreySize := by cas

/-- Derivative bounds for the rescaled cutoff with radius `256 ℓ`: `‖Dⁿ(scaledCutoff ℓ)‖ ≤
scaledCutoffGevreySize · majorant (256 ℓ) 0 n`. The factor `ℓ` in the radius later cancels the
support radius `2/ℓ`. -/
private theorem scaledCutoff_scaledRadiusGevrey (ℓ : ℝ) (hℓ : 0 < ℓ) (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (scaledCutoff ℓ hℓ).field x‖ ≤
      scaledCutoffGevreySize * majorant (256*ℓ) 0 n := by
  change ‖iteratedFDeriv ℝ n (fun y ↦ Euler.SpatialCutoffs.outerCutoff (ℓ • y)) x‖ ≤ _
  rw [iteratedFDeriv_comp_const_smul ℓ
    (Euler.SpatialCutoffs.outerCutoff_contDiff.of_le (by simp)), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hℓ.le n)]
  have H := mul_le_mul_of_nonneg_left (Euler.SpatialCutoffs.outerCutoff_gevrey n (ℓ • x))
    (pow_nonneg hℓ.le n)
  apply H.trans_eq
  unfold scaledCutoffGevreySize majorant
  simp only [Nat.add_zero, mul_pow]
  ring

/-- The rescaled cutoff is supported in the ball of radius `2/ℓ`. -/
private theorem scaledCutoff_support_ball (ℓ : ℝ) (hℓ : 0 < ℓ) :
    tsupport (scaledCutoff ℓ hℓ).field ⊆ Metric.closedBall (0 : ℝ^3) (2*ℓ⁻¹) := by
  intro x hx
  have H := scaledCutoff_support ℓ hℓ hx
  change ‖ℓ • x‖ ≤ 2 at H
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hℓ] at H
  have H' := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hℓ.le)
  simp only [← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul] at H'
  simpa only [Metric.mem_closedBall, dist_zero_right, mul_comm] using H'

/-- The amplitude `3 C_curl C (1 + 512 c₃)` of the rescaled cutoff operators, with `C =
scaledCutoffGevreySize` and `c₃ = cutoffUnitBallFactor`. It does not depend on `ℓ`. -/
def scaledCutoffOperatorAmplitude : ℝ :=
  3 * cutoffCurlConstant * scaledCutoffGevreySize * (1 + 512 * cutoffUnitBallFactor)

/-- The rescaled operator amplitude is nonnegative. -/
private theorem scaledCutoffOperatorAmplitude_nonneg : 0 ≤ scaledCutoffOperatorAmplitude := by
  unfold scaledCutoffOperatorAmplitude
  have h₁ := cutoffCurlConstant_pos.le
  have h₂ := scaledCutoffGevreySize_nonneg
  have h₃ := cutoffUnitBallFactor_nonneg
  positivity

/-- For the rescaled cutoff the Gevrey amplitude does not depend on `ℓ`: the `ℓ⁻¹` from the
support radius cancels the `ℓ` from the derivative radius. -/
private theorem scaledCutoff_amplitude (ℓ : ℝ) (hℓ : 0 < ℓ) :
    cutoffGevreyAmplitude (2*ℓ⁻¹) (256*ℓ) scaledCutoffGevreySize =
      scaledCutoffOperatorAmplitude := by
  unfold cutoffGevreyAmplitude scaledCutoffOperatorAmplitude
  rw [closedBall_volume_oneThird (2*ℓ⁻¹) (by positivity)]
  rw [show (256*ℓ) * (2*ℓ⁻¹ * cutoffUnitBallFactor) =
    512 * (ℓ*ℓ⁻¹) * cutoffUnitBallFactor by ring, mul_inv_cancel₀ hℓ.ne', mul_one]

/-- For `ℓ ≤ 1`, the majorant with radius `1024 ℓ` is at most the one with radius 1024. -/
private theorem scaled_majorant_le (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (n : ℕ) :
    majorant (4*(256*ℓ)) 0 n ≤ majorant 1024 0 n := by
  unfold majorant
  simp only [Nat.add_zero]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (by positivity) (by linarith) n

/-- The uniform amplitude `3 A²`, with `A` the rescaled cutoff operator amplitude, in the Gevrey
bounds for the rescaled boundary operator. -/
def scaledBoundaryOperatorAmplitude : ℝ := 3 * scaledCutoffOperatorAmplitude^2

/-- The rescaled boundary operator amplitude is nonnegative. -/
theorem scaledBoundaryOperatorAmplitude_nonneg : 0 ≤ scaledBoundaryOperatorAmplitude := by cas

/-- The boundary operator of the translated rescaled cutoff is smooth in the translation. -/
theorem scaledBoundaryOperator_contDiff (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ boundaryOperator ((scaledCutoff ℓ hℓ).translate a)) :=
  mixedBoundaryOperator_contDiff (scaledCutoff ℓ hℓ) (scaledCutoff ℓ hℓ)

/-- Uniform factorial bounds for the rescaled boundary operator: for `0 < ℓ ≤ 1`, its `n`-th
derivative in the translation is at most `scaledBoundaryOperatorAmplitude · majorant 1024 0 n`. -/
theorem scaledBoundaryOperator_gevrey (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n
      (fun b : ℝ^3 ↦ boundaryOperator ((scaledCutoff ℓ hℓ).translate b)) a‖ ≤
      scaledBoundaryOperatorAmplitude * majorant 1024 0 n := by
  have H := mixedBoundaryOperator_gevrey (scaledCutoff ℓ hℓ) (scaledCutoff ℓ hℓ)
    (2*ℓ⁻¹) (2*ℓ⁻¹) (256*ℓ) scaledCutoffGevreySize scaledCutoffGevreySize
    (by positivity) scaledCutoffGevreySize_nonneg scaledCutoffGevreySize_nonneg
    (scaledCutoff_support_ball ℓ hℓ) (scaledCutoff_support_ball ℓ hℓ)
    (scaledCutoff_scaledRadiusGevrey ℓ hℓ) (scaledCutoff_scaledRadiusGevrey ℓ hℓ) n a
  rw [scaledCutoff_amplitude ℓ hℓ] at H
  have Hb := H.trans (mul_le_mul_of_nonneg_left (scaled_majorant_le ℓ hℓ.le hℓ1 n)
    (mul_nonneg (mul_nonneg (by norm_num) scaledCutoffOperatorAmplitude_nonneg)
      scaledCutoffOperatorAmplitude_nonneg))
  simpa only [mixedBoundaryOperator_diagonal, scaledBoundaryOperatorAmplitude, pow_two, mul_assoc]
      using Hb

end EulerMeanBoundary
