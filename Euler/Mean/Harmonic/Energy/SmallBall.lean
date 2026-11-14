/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

public import Euler.Mean.Harmonic.Regularity.H2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# An interior bound for harmonic functions on ℝ³

For a smooth harmonic function on the unit ball, `sup_{B_{1/2}} |h| ≤ C ‖h‖₂` with `C =
harmonicInteriorConstant`. The constant is built from fixed smooth cutoffs and the Fourier
Sobolev embedding `H² ⊂ L∞`, and does not depend on `h`. The proof uses two Caccioppoli steps to
bound the second derivatives of the localized function. No mean-value theorem is assumed.

## Main definitions

* `harmonicInteriorConstant`: the interior constant.

## Main results

* `harmonic_pointwise_halfBall`: the L²-to-pointwise interior bound on `B̄_{1/2}`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

section

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian Euler.Sobolev
open scoped ContDiff

/-- The pure second derivatives of the localized function `η h` are bounded in L² by `√C₂ ‖h‖₂`. -/
private theorem localized_second_norm_le (h : ℝ^3 → ℝ) (hh : ContDiff ℝ ∞ h)
    (hLp : MemLp h 2 volume) (hharmonic : ∀ x ∈ Metric.ball 0 (1 : ℝ), Δ h x = 0)
    (i : Fin 3) :
    lpNorm (∂[i] ∂[i] (innerCutoff * h)) 2 volume ≤
      Real.sqrt interiorSecondEnergyConstant * lpNorm h 2 volume := by
  apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg)).1
  rw [mul_pow, Real.sq_sqrt interiorSecondEnergyConstant_nonneg]
  exact localized_second_energy_le h hh hLp hharmonic i

/-- Localizing by the inner cutoff does not increase the L² norm. -/
private theorem localized_norm_le (h : ℝ^3 → ℝ) (hLp : MemLp h 2 volume) :
    lpNorm (innerCutoff * h) 2 volume ≤ lpNorm h 2 volume := by
  have H : lpNorm (innerCutoff * h) 2 volume ≤ lpNorm (fun x ↦ ‖h x‖) 2 volume := by
    apply lpNorm_mono_real hLp.norm
    intro x
    calc
      ‖(innerCutoff * h) x‖ = |innerCutoff x| * ‖h x‖ := by norm_num
      _ ≤ 1 * ‖h x‖ := mul_le_mul_of_nonneg_right (abs_inner_le_one x) (norm_nonneg _)
      _ = ‖h x‖ := one_mul _
  simpa only [lpNorm_norm hLp.aestronglyMeasurable] using H

/-- The interior constant `C_S (1 + (2π)⁻² · 3 √C₂)`, with `C_S` the embedding constant of `H² ⊂
L∞` on ℝ³ and `C₂ = interiorSecondEnergyConstant`. -/
def harmonicInteriorConstant : ℝ :=
  embeddingConstant 3 2 (by norm_num) *
    (1 + (2 * Real.pi) ^ (-2 : ℤ) * (3 * Real.sqrt interiorSecondEnergyConstant))

/-- Interior bound on the unit ball: a smooth L² function harmonic on `B_1` satisfies `|h(x)| ≤
harmonicInteriorConstant · ‖h‖₂` on the closed ball `B̄_{1/2}`. -/
theorem harmonic_pointwise_halfBall (h : ℝ^3 → ℝ) (hh : ContDiff ℝ ∞ h)
    (hLp : MemLp h 2 volume) (hharmonic : ∀ x ∈ Metric.ball 0 (1 : ℝ), Δ h x = 0)
    (x : ℝ^3) (hx : x ∈ Metric.closedBall 0 (1 / 2 : ℝ)) :
    |h x| ≤ harmonicInteriorConstant * lpNorm h 2 volume := by
  have hc : HasCompactSupport (innerCutoff * h) := inner_compact.mul_right (f' := h)
  have H := scalar_pointwise_le_H2 (innerCutoff * h) (contDiff_innerCutoff.mul hh) hc x
  have hval : (innerCutoff * h) x = h x := by
    rw [Pi.mul_apply, inner_one_on_halfBall hx, one_mul]
  rw [hval] at H
  have hsum : (∑ i : Fin 3,
      lpNorm (∂[i] ∂[i] (innerCutoff * h)) 2 volume) ≤
      3 * (Real.sqrt interiorSecondEnergyConstant * lpNorm h 2 volume) := by
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) ↦
      localized_second_norm_le h hh hLp hharmonic i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] using hsum
  calc
    _ ≤ embeddingConstant 3 2 (by norm_num) *
        (lpNorm (innerCutoff * h) 2 volume + (2 * Real.pi) ^ (-2 : ℤ) *
          ∑ i : Fin 3, lpNorm
              (∂[i] ∂[i] (innerCutoff * h)) 2 volume) := H
    _ ≤ embeddingConstant 3 2 (by norm_num) *
        (lpNorm h 2 volume + (2 * Real.pi) ^ (-2 : ℤ) *
          (3 * (Real.sqrt interiorSecondEnergyConstant * lpNorm h 2 volume))) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact add_le_add (localized_norm_le h hLp)
        (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by unfold harmonicInteriorConstant; ring

end EulerMeanHarmonic

end

end

section

/-! ## The `r³` localization estimate -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff

/-- The volume of a ball of radius `r` in ℝ³ is `(4π/3) r³`. -/
theorem volume_ball_toReal (r : ℝ) (hr : 0 ≤ r) :
    (volume (Metric.ball (0 : ℝ^3) r)).toReal = r ^ 3 * (Real.pi * 4 / 3) := by
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]

end EulerMeanHarmonic

end

end
