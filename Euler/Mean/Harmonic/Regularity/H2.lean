/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Mean.Harmonic.Regularity.Derivatives
import PDE.Analysis.MeasureTheory.LpNorm

public import Euler.Mean.Localization.InteriorCutoffs
import Euler.Mean.Sobolev.ScalarProductDerivatives
import PDE.FDeriv.PartialDeriv.Support
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Second-derivative energy of harmonic functions

Two Caccioppoli steps on nested cutoffs bound the gradient and then the second derivatives of a
harmonic function on the unit ball by its L² norm. The result is the estimate `‖∂ᵢ∂ᵢ(ηh)‖₂² ≤ C₂
‖h‖₂²` with explicit `C₂ = interiorSecondEnergyConstant`, which feeds the Sobolev embedding in
the interior bound. Smoothness of partial derivatives is LeanPDE's `contDiff_top_partialDeriv`.

## Main definitions

* `interiorSecondEnergyConstant`: the constant `C₂`.

## Main results

* `outer_gradient_energy_le`: the first Caccioppoli step.
* `middle_second_energy_le`: the second Caccioppoli step.
* `localized_second_energy_le`: the second-derivative energy bound.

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

open MeasureTheory InnerProductSpace Laplacian PDE
open scoped ContDiff Gradient

/-- Sup of the gradient of the outer cutoff. -/
def outerDerivativeBound : ℝ := derivativeBound outerCutoff outer_compact contDiff_outerCutoff 1
/-- Sup of the gradient of the middle cutoff. -/
def middleDerivativeBound : ℝ := derivativeBound middleCutoff middle_compact contDiff_middleCutoff 1
/-- Sup of the gradient of the inner cutoff. -/
def innerDerivativeBound : ℝ := derivativeBound innerCutoff inner_compact contDiff_innerCutoff 1
/-- Sup of the second derivative of the inner cutoff. -/
def innerSecondBound : ℝ := derivativeBound innerCutoff inner_compact contDiff_innerCutoff 2


/-- First Caccioppoli step: `∫ η_out² |∇h|² ≤ 4 D_out² ‖h‖₂²`. -/
private theorem outer_gradient_energy_le (h : ℝ^3 → ℝ) (hh : ContDiff ℝ ∞ h)
    (hLp : MemLp h 2 volume) (hharmonic : ∀ x ∈ Metric.ball 0 (1 : ℝ), Δ h x = 0) :
    (∫ x, outerCutoff x ^ 2 * ‖∇ h x‖ ^ 2) ≤
      4 * outerDerivativeBound ^ 2 * (lpNorm h 2 volume) ^ 2 := by
  have hi : Integrable (fun x ↦ (1 : ℝ) ^ 2 * h x ^ 2) := by
    simpa only [one_pow, one_mul] using (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).1 hLp
  have hb (x : ℝ^3) : ‖∇ outerCutoff x‖ ^ 2 ≤
      outerDerivativeBound ^ 2 * (1 : ℝ) ^ 2 := by
    simpa only [one_pow, mul_one, outerDerivativeBound] using pow_le_pow_left₀ (norm_nonneg _)
      (norm_gradient_le_derivativeBound outerCutoff outer_compact contDiff_outerCutoff x) 2
  have H := caccioppoli_weighted_bound outerCutoff (fun _ ↦ 1) h outerDerivativeBound
    outer_compact contDiff_outerCutoff hh
    (fun x hx ↦ hharmonic x (outer_support_unitBall hx)) hi hb
  simpa only [one_pow, one_mul, hLp.integral_sq_eq_lpNorm_sq] using H

/-- The first Caccioppoli step for a single partial derivative. -/
private theorem outer_partial_energy_le (h : ℝ^3 → ℝ) (hh : ContDiff ℝ ∞ h)
    (hLp : MemLp h 2 volume) (hharmonic : ∀ x ∈ Metric.ball 0 (1 : ℝ), Δ h x = 0)
    (i : Fin 3) :
    (∫ x, outerCutoff x ^ 2 * ∂[i] h x ^ 2) ≤
      4 * outerDerivativeBound ^ 2 * (lpNorm h 2 volume) ^ 2 := by
  have hcomp : (∫ x, outerCutoff x ^ 2 * ∂[i] h x ^ 2) ≤
      ∫ x, outerCutoff x ^ 2 * ‖∇ h x‖ ^ 2 :=
    integral_mono
      (integrable_weighted_square _ _ outer_compact contDiff_outerCutoff.continuous
        (contDiff_top_partialDeriv (i := i) hh).continuous)
      (integrable_weighted_gradient_square _ _ outer_compact contDiff_outerCutoff.continuous hh)
      (fun x ↦ mul_le_mul_of_nonneg_left (partialDeriv_sq_le_gradient_sq h i x)
        (sq_nonneg (outerCutoff x)))
  exact hcomp.trans (outer_gradient_energy_le h hh hLp hharmonic)

/-- Second Caccioppoli step, applied to `∂ᵢ h`: `∫ η_mid² |∇∂ᵢh|² ≤ 16 D_mid² D_out² ‖h‖₂²`. -/
private theorem middle_second_energy_le (h : ℝ^3 → ℝ) (hh : ContDiff ℝ ∞ h)
    (hLp : MemLp h 2 volume) (hharmonic : ∀ x ∈ Metric.ball 0 (1 : ℝ), Δ h x = 0)
    (i : Fin 3) :
    (∫ x, middleCutoff x ^ 2 * ‖∇ (∂[i] h) x‖ ^ 2) ≤
      16 * middleDerivativeBound ^ 2 * outerDerivativeBound ^ 2 * (lpNorm h 2 volume) ^ 2 := by
  have hhi := contDiff_top_partialDeriv (i := i) hh
  have H := caccioppoli_weighted_bound middleCutoff outerCutoff (∂[i] h)
    middleDerivativeBound middle_compact contDiff_middleCutoff hhi
    (fun x hx ↦ partialDeriv_harmonic_on h hh _ Metric.isOpen_ball hharmonic i x
      (middle_support_unitBall hx))
    (integrable_weighted_square _ _ outer_compact contDiff_outerCutoff.continuous hhi.continuous)
    (cutoff_gradient_majorant middleCutoff outerCutoff middleDerivativeBound
      (norm_gradient_le_derivativeBound _ middle_compact contDiff_middleCutoff)
      (fun _ hx ↦ outer_one_on_middle_support hx))
  calc
    _ ≤ 4 * middleDerivativeBound ^ 2 *
        (∫ x, outerCutoff x ^ 2 * ∂[i] h x ^ 2) := H
    _ ≤ 4 * middleDerivativeBound ^ 2 *
        (4 * outerDerivativeBound ^ 2 * (lpNorm h 2 volume) ^ 2) :=
      mul_le_mul_of_nonneg_left (outer_partial_energy_le h hh hLp hharmonic i) (by positivity)
    _ = _ := by ring

end EulerMeanHarmonic

end

end

section

/-! ## The second-derivative estimate for the localized harmonic function -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian PDE
open scoped ContDiff Gradient

/-- Pointwise bound on `∂ᵢ∂ᵢ(η_in h)` by the weighted zeroth, first and second order energies. -/
private theorem localized_second_pointwise (h : ℝ^3 → ℝ) (hh : ContDiff ℝ ∞ h)
    (i : Fin 3) (x : ℝ^3) :
    ∂[i] ∂[i] (innerCutoff * h) x ^ 2 ≤ 3 * (innerSecondBound ^ 2 * h x ^ 2 +
        4 * innerDerivativeBound ^ 2 * (outerCutoff x ^ 2 * ‖∇ h x‖ ^ 2) +
        middleCutoff x ^ 2 * ‖∇ (∂[i] h) x‖ ^ 2) := by
  have hη₂ : ∂[i] ∂[i] innerCutoff x ^ 2 ≤ innerSecondBound ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _)
      (abs_secondPartial_le_derivativeBound innerCutoff inner_compact contDiff_innerCutoff i x) 2
    simpa only [sq_abs, innerSecondBound] using h
  have hη₁ : ∂[i] innerCutoff x ^ 2 ≤ innerDerivativeBound ^ 2 * outerCutoff x ^ 2 :=
    (partialDeriv_sq_le_gradient_sq innerCutoff i x).trans
      (cutoff_gradient_majorant innerCutoff outerCutoff innerDerivativeBound
        (norm_gradient_le_derivativeBound innerCutoff inner_compact contDiff_innerCutoff)
        (fun _ hx ↦ outer_one_on_inner_support hx) x)
  have hη₀ : innerCutoff x ^ 2 ≤ middleCutoff x ^ 2 :=
    cutoff_square_majorant innerCutoff middleCutoff abs_inner_le_one
      (fun _ hx ↦ middle_one_on_inner_support hx) x
  have ha : (h x * ∂[i] ∂[i] innerCutoff x) ^ 2 ≤ innerSecondBound ^ 2 * h x ^ 2 := by nlinarith
  have hb : (2 * ∂[i] innerCutoff x * ∂[i] h x) ^ 2 ≤
      4 * innerDerivativeBound ^ 2 * (outerCutoff x ^ 2 * ‖∇ h x‖ ^ 2) := by
    have H := mul_le_mul hη₁ (partialDeriv_sq_le_gradient_sq h i x)
      (sq_nonneg (∂[i] h x)) (by positivity)
    nlinarith
  have hc : (innerCutoff x * ∂[i] ∂[i] h x) ^ 2 ≤
      middleCutoff x ^ 2 * ‖∇ (∂[i] h) x‖ ^ 2 := by
    have H := mul_le_mul hη₀ (partialDeriv_sq_le_gradient_sq (∂[i] h) i x)
      (sq_nonneg _) (sq_nonneg _)
    nlinarith
  rw [secondPartial_mul innerCutoff h contDiff_innerCutoff hh i x]
  have H := sq_add_three_le
    (h x * ∂[i] ∂[i] innerCutoff x)
    (2 * ∂[i] innerCutoff x * ∂[i] h x)
    (innerCutoff x * ∂[i] ∂[i] h x)
  nlinarith

/-- The constant `C₂ = 3 (D₂² + 16 D_in² D_out² + 16 D_mid² D_out²)` of the second-derivative
energy bound. -/
def interiorSecondEnergyConstant : ℝ :=
  3 * (innerSecondBound ^ 2 + 16 * innerDerivativeBound ^ 2 * outerDerivativeBound ^ 2 +
    16 * middleDerivativeBound ^ 2 * outerDerivativeBound ^ 2)

/-- The second-derivative energy constant is nonnegative. -/
theorem interiorSecondEnergyConstant_nonneg : 0 ≤ interiorSecondEnergyConstant := by cas

/-- The second derivatives of the localized function are square integrable. -/
private theorem localized_second_memLp (h : ℝ^3 → ℝ) (hh : ContDiff ℝ ∞ h) (i : Fin 3) :
    MemLp (∂[i] ∂[i] (innerCutoff * h)) 2 volume := by
  have hc : HasCompactSupport (innerCutoff * h) := inner_compact.mul_right (f' := h)
  exact (contDiff_top_partialDeriv (i := i) (contDiff_top_partialDeriv (i := i)
    (contDiff_innerCutoff.mul hh))).continuous.memLp_of_hasCompactSupport
    ((hc.partialDeriv i).partialDeriv i)

/-- Second-derivative energy bound `‖∂ᵢ∂ᵢ(η_in h)‖₂² ≤ C₂ ‖h‖₂²` for harmonic `h` on the unit
ball. -/
theorem localized_second_energy_le (h : ℝ^3 → ℝ) (hh : ContDiff ℝ ∞ h)
    (hLp : MemLp h 2 volume) (hharmonic : ∀ x ∈ Metric.ball 0 (1 : ℝ), Δ h x = 0)
    (i : Fin 3) :
    (lpNorm (∂[i] ∂[i] (innerCutoff * h)) 2 volume) ^ 2 ≤
      interiorSecondEnergyConstant * (lpNorm h 2 volume) ^ 2 := by
  have hL := localized_second_memLp h hh i
  have hiL := (memLp_two_iff_integrable_sq hL.aestronglyMeasurable).1 hL
  have hi₀ := (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).1 hLp
  have hi₁ :=
      integrable_weighted_gradient_square outerCutoff h outer_compact
          contDiff_outerCutoff.continuous hh
  have hi₂ := integrable_weighted_gradient_square middleCutoff (∂[i] h)
    middle_compact contDiff_middleCutoff.continuous (contDiff_top_partialDeriv (i := i) hh)
  have hiA := hi₀.const_mul (innerSecondBound ^ 2)
  have hiB := hi₁.const_mul (4 * innerDerivativeBound ^ 2)
  have hiAB : Integrable (fun x ↦ innerSecondBound ^ 2 * h x ^ 2 +
      4 * innerDerivativeBound ^ 2 * (outerCutoff x ^ 2 * ‖∇ h x‖ ^ 2)) := hiA.add hiB
  have H := integral_mono hiL ((hiAB.add hi₂).const_mul 3)
    (fun x ↦ localized_second_pointwise h hh i x)
  simp only [Pi.add_apply] at H
  rw [integral_const_mul, integral_add hiAB hi₂, integral_add hiA hiB,
    integral_const_mul, integral_const_mul, hLp.integral_sq_eq_lpNorm_sq] at H
  rw [← hL.integral_sq_eq_lpNorm_sq]
  calc
    _ ≤ 3 * (innerSecondBound ^ 2 * (lpNorm h 2 volume) ^ 2 +
        4 * innerDerivativeBound ^ 2 *
          (∫ x, outerCutoff x ^ 2 * ‖∇ h x‖ ^ 2) +
        ∫ x, middleCutoff x ^ 2 * ‖∇ (∂[i] h) x‖ ^ 2) := H
    _ ≤ 3 * (innerSecondBound ^ 2 * (lpNorm h 2 volume) ^ 2 +
        4 * innerDerivativeBound ^ 2 *
          (4 * outerDerivativeBound ^ 2 * (lpNorm h 2 volume) ^ 2) +
        16 * middleDerivativeBound ^ 2 * outerDerivativeBound ^ 2 * (lpNorm h 2 volume) ^ 2) := by
      gcongr
      · exact outer_gradient_energy_le h hh hLp hharmonic
      · exact middle_second_energy_le h hh hLp hharmonic i
    _ = _ := by unfold interiorSecondEnergyConstant; ring

end EulerMeanHarmonic

end

end
