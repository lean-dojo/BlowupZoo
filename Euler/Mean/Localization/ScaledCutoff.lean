/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cutoffs.Spatial
public import Euler.Mean.Boundary.Operator

/-!
# The rescaled outer cutoff

The boundary operator of §3.3 uses the outer spatial cutoff in rescaled particle labels, `χ(x) =
χ_out(ℓ x)`. It equals one on `B_{1/ℓ}`, is supported where `|ℓ x| ≤ 2`, and is even.

## Main definitions

* `scaledCutoff`: the outer cutoff in rescaled labels, `x ↦ χ_out(ℓ x)`.

## Main results

* `scaledCutoff_one_on_ball`: it equals one on `B_{1/ℓ}`.
* `scaledCutoff_support`: it is supported where `|ℓ x| ≤ 2`.
* `scaledCutoff_even`: it is even.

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

open MeasureTheory InnerProductSpace
open scoped ContDiff

/-- The outer cutoff in rescaled labels, `x ↦ χ_out(ℓ x)`. -/
@[expose] def scaledCutoff (ℓ : ℝ) (hℓ : 0 < ℓ) : Cutoff where
  field := fun x ↦ Euler.SpatialCutoffs.outerCutoff (ℓ • x)
  smooth := Euler.SpatialCutoffs.outerCutoff_contDiff.comp (contDiff_id.const_smul ℓ)
  compact := Euler.SpatialCutoffs.outerCutoff_compactSupport.comp_smul hℓ.ne'

/-- The scaled cutoff equals one where `|ℓ x| ≤ 1`. -/
private theorem scaledCutoff_one (ℓ : ℝ) (hℓ : 0 < ℓ) (x : ℝ^3) (hx : ‖ℓ • x‖ ≤ 1) :
    (scaledCutoff ℓ hℓ).field x = 1 := Euler.SpatialCutoffs.outerCutoff_one _ hx

/-- The scaled cutoff equals one on `B_{1/ℓ}`. -/
theorem scaledCutoff_one_on_ball (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∀ x ∈ Metric.ball (0 : ℝ^3) ℓ⁻¹, (scaledCutoff ℓ hℓ).field x = 1 := by
  intro x hx
  apply scaledCutoff_one ℓ hℓ
  simp only [Metric.mem_ball, dist_zero_right] at hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hℓ]
  have H := mul_le_mul_of_nonneg_left hx.le hℓ.le
  rwa [mul_inv_cancel₀ hℓ.ne'] at H

/-- The scaled cutoff is supported where `|ℓ x| ≤ 2`. -/
theorem scaledCutoff_support (ℓ : ℝ) (hℓ : 0 < ℓ) :
    tsupport (scaledCutoff ℓ hℓ).field ⊆ {x : ℝ^3 | ‖ℓ • x‖ ≤ 2} := by
  intro x hx
  have H : ℓ • x ∈ tsupport Euler.SpatialCutoffs.outerCutoff :=
    tsupport_comp_subset_preimage Euler.SpatialCutoffs.outerCutoff (continuous_const_smul ℓ) hx
  change ‖ℓ • x‖ ≤ 2
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    Euler.SpatialCutoffs.outerCutoff_support H

/-- The scaled cutoff is even. -/
theorem scaledCutoff_even (ℓ : ℝ) (hℓ : 0 < ℓ) (x : ℝ^3) :
    (scaledCutoff ℓ hℓ).field (-x) = (scaledCutoff ℓ hℓ).field x := by
  change Euler.SpatialCutoffs.outerCutoff (ℓ • (-x)) = _
  rw [smul_neg, Euler.SpatialCutoffs.outerCutoff_even]
  rfl

/-- `{|ℓ x| < r}` is the ball of radius `r/ℓ`. -/
theorem physical_ball_eq (ℓ r : ℝ) (hℓ : 0 < ℓ) :
    {x : ℝ^3 | ‖ℓ • x‖ < r} = Metric.ball (0 : ℝ^3) (ℓ⁻¹*r) := by
  ext x
  simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hℓ,
    Metric.mem_ball, dist_zero_right]
  constructor
  · intro h
    have H := mul_lt_mul_of_pos_left h (inv_pos.mpr hℓ)
    simpa only [← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul] using H
  · intro h
    have H := mul_lt_mul_of_pos_left h hℓ
    simpa only [← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul] using H

end EulerMeanBoundary
