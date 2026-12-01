/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux

/-!
# The potential as an integral, a local bound, and moving two derivatives across a convolution

We write the Newtonian potential as the integral `∫ g(t) kernel (z - t) dt`, bound it on a ball for
a bounded `g` that vanishes outside the ball, and move two derivatives across a convolution. The
last rule is `Breakdown.FundSol.Internal.integral_secondPartial_mul`: for `f` smooth with compact
support and `K` smooth, `∫ ∂ᵢ∂ⱼf(y) K(x₀ - y) dy = ∫ f(y) ∂ⱼ∂ᵢK(x₀ - y) dy`.
`NavierStokes.Unforced.Uniqueness.FundSolPointwise` and
`NavierStokes.Unforced.Uniqueness.FundSolMeanValue` use it.

## Motivation

The pointwise formula for the second derivatives of a Newtonian potential needs the potential
written as an integral, a bound of the potential of a bounded function with small support,
and a rule to move derivatives from one factor of a convolution to the other
(question `unforced`). This module proves them, for the uniqueness step of the chain `space`.

## The idea

The potential is `∫ g(t) kernel (z - t) dt` with `|kernel w| = 1/(4π |w|)`. If `|g| ≤ A` and
`g` vanishes outside the ball of radius `ρ`, then for `|z| ≤ ρ` the integral is at most `A`
times the integral of `1/(4π |w|)` over the ball of radius `3ρ`. For `f` smooth with compact
support and `K` smooth, two integrations by parts give
`∫ ∂ᵢ∂ⱼf(y) K(x₀ - y) dy = ∫ f(y) ∂ⱼ∂ᵢK(x₀ - y) dy`; the two sign changes of the reflection
`y ↦ x₀ - y` cancel.

## Main results

* **general lemma** `Breakdown.FundSol.Internal.potential_apply`:
  `potential g z = ∫ g(t) kernel (z - t) dt`.
* **general lemma** `Breakdown.FundSol.Internal.abs_kernel`: `|kernel w| = 1/(4π |w|)`.
* **general lemma** `Breakdown.FundSol.Internal.abs_potential_le`: the local bound described above.
* **general lemma** `Breakdown.FundSol.Internal.integral_secondPartial_mul`: the rule for two
  derivatives across a convolution.
* **general lemma** `Breakdown.FundSol.Internal.integrable_mul_of_cpt`: a product of two continuous
  functions is integrable if one of them has compact support.
* **general lemma** `Breakdown.FundSol.secondPartial_eq` (in
  `NavierStokes.Unforced.Uniqueness.FundSolDefs`), `Breakdown.FundSol.Internal.secondPartial_congr`,
  `Breakdown.FundSol.abs_secondPartial_le` (in `NavierStokes.Unforced.Uniqueness.FundSolDefs`): the
  second partial derivative as an iterated derivative, its locality, and its bound by the second
  Fréchet derivative.

And three further lemmas.

## Relations

The module uses `Breakdown.FundSol.Internal.ballPow` of
`NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux`. Its lemmas are used by
`NavierStokes.Unforced.Uniqueness.FundSolMeanValue`, by the modules
`NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux3` and
`NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux4`, by
`NavierStokes.Unforced.Uniqueness.PressureAverageAuxStress2` and by modules of the folders
`CertTorus` and `FracCell`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real Metric Filter Topology

noncomputable section

namespace Breakdown.FundSol.Internal

/-- `potential g z = ∫ g(t) kernel (z - t) dt`. -/
theorem potential_apply (g : Space → ℝ) (z : Space) :
    potential g z = ∫ t, g t * kernel (z - t) := by
  simp [potential, convolution_def, smul_eq_mul]

/-- `|kernel w| = 1/(4π |w|)`. -/
theorem abs_kernel (w : Space) : |kernel w| = (4 * π)⁻¹ * ‖w‖⁻¹ := by
  unfold kernel
  rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]

/-- If `|g t| ≤ A` for all `t` and `g` vanishes for `‖t‖ > ρ`, with `ρ > 0`, then
`|potential g z| ≤ A * (4 * π)⁻¹ * ∫ w, ballPow 1 (3 * ρ) w` for `‖z‖ ≤ ρ`. The integral is that of
`‖w‖⁻¹` over the ball of radius `3 * ρ`. -/
theorem abs_potential_le {g : Space → ℝ} {A ρ : ℝ} (hρ : 0 < ρ) (hA : ∀ t, |g t| ≤ A)
    (hs : ∀ t, ρ < ‖t‖ → g t = 0) {z : Space} (hz : ‖z‖ ≤ ρ) :
    |potential g z| ≤ A * (4 * π)⁻¹ * ∫ w, ballPow 1 (3 * ρ) w := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  rw [potential_apply, ← integral_sub_left_eq_self (ballPow 1 (3 * ρ)) volume z,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine MeasureTheory.norm_integral_le_of_norm_le
    (((integrable_ballPow (n := 1) (by norm_num) _).comp_sub_left z).const_mul _) (Eventually.of_forall ?_)
  intro t
  rw [Real.norm_eq_abs, abs_mul, abs_kernel]
  by_cases ht : ρ < ‖t‖
  · rw [hs t ht, abs_zero, zero_mul]
    exact mul_nonneg (by positivity) (ballPow_nonneg _ _ _)
  · have h1 : ‖z - t‖ < 3 * ρ := by
      have := norm_sub_le z t
      have h0 : 0 ≤ ‖t‖ := norm_nonneg t
      linarith [not_lt.1 ht]
    rw [ballPow_of_lt h1, pow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hA t) (by positivity))
      (by positivity)

theorem fderiv_reflect {φ : Space → ℝ} (hφ : Differentiable ℝ φ) (x₀ y v : Space) :
    fderiv ℝ (fun y => φ (x₀ - y)) y v = -(fderiv ℝ φ (x₀ - y) v) := by
  have h : HasFDerivAt (fun y => φ (x₀ - y))
      ((fderiv ℝ φ (x₀ - y)).comp (-ContinuousLinearMap.id ℝ Space)) y :=
    (hφ (x₀ - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x₀)
  rw [h.fderiv]
  simp

/-- A product of two continuous functions is integrable if one of them has compact support. -/
theorem integrable_mul_of_cpt {u w : Space → ℝ} (hu : Continuous u) (hw : Continuous w)
    (h : HasCompactSupport u ∨ HasCompactSupport w) : Integrable (fun y => u y * w y) :=
  (hu.mul hw).integrable_of_hasCompactSupport (h.elim (fun h => h.mul_right) (fun h => h.mul_left))

/-- Two derivatives move from one factor of a convolution to the other. For `f` smooth with compact
support and `K` smooth, `∫ y, secondPartial f i j y * K (x₀ - y) = ∫ y, f y * secondPartial K j i
(x₀ - y)`. -/
theorem integral_secondPartial_mul {f K : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hK : ContDiff ℝ ∞ K) (x₀ : Space) (i j : Fin 3) :
    ∫ y, secondPartial f i j y * K (x₀ - y) = ∫ y, f y * secondPartial K j i (x₀ - y) := by
  set g : Space → ℝ := fun y => K (x₀ - y) with hg
  have hgs : ContDiff ℝ ∞ g := hK.comp (contDiff_const.sub contDiff_id)
  set Fj : Space → ℝ := fun y => fderiv ℝ f y (unitVector j) with hFj
  set Gi : Space → ℝ := fun y => fderiv ℝ g y (unitVector i) with hGi
  have hFjs : ContDiff ℝ ∞ Fj := smooth_dir_scalar hf _
  have hGis : ContDiff ℝ ∞ Gi := smooth_dir_scalar hgs _
  have hFjc : HasCompactSupport Fj := hc.fderiv_apply (𝕜 := ℝ) _
  have hFjic : HasCompactSupport (fun y => fderiv ℝ Fj y (unitVector i)) :=
    hFjc.fderiv_apply (𝕜 := ℝ) _
  have s1 : ∫ y, secondPartial f i j y * g y = -∫ y, Gi y * Fj y := by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := g) (g := Fj)
      (v := unitVector i)
      (integrable_mul_of_cpt (smooth_dir_scalar hgs _).continuous hFjs.continuous (Or.inr hFjc))
      (integrable_mul_of_cpt hgs.continuous (smooth_dir_scalar hFjs _).continuous (Or.inr hFjic))
      (integrable_mul_of_cpt hgs.continuous hFjs.continuous (Or.inr hFjc))
      (fun x _ => differentiable_of_contDiff_infty hgs x) (fun x _ => differentiable_of_contDiff_infty hFjs x)
    rw [← this]
    congr 1; ext y
    rw [secondPartial_eq hf, mul_comm]
  have s2 : ∫ y, Gi y * Fj y = -∫ y, fderiv ℝ Gi y (unitVector j) * f y :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := Gi) (g := f)
      (v := unitVector j)
      (integrable_mul_of_cpt (smooth_dir_scalar hGis _).continuous hf.continuous (Or.inr hc))
      (integrable_mul_of_cpt hGis.continuous hFjs.continuous (Or.inr hFjc))
      (integrable_mul_of_cpt hGis.continuous hf.continuous (Or.inr hc))
      (fun x _ => differentiable_of_contDiff_infty hGis x) (fun x _ => differentiable_of_contDiff_infty hf x)
  have hKd : Differentiable ℝ K := differentiable_of_contDiff_infty hK
  have hGi' : Gi = fun y => -(fderiv ℝ K (x₀ - y) (unitVector i)) := by
    ext y; exact fderiv_reflect hKd x₀ y _
  have s3 : ∀ y, fderiv ℝ Gi y (unitVector j) = secondPartial K j i (x₀ - y) := by
    intro y
    rw [hGi', fderiv_fun_neg, neg_apply,
      fderiv_reflect (differentiable_of_contDiff_infty (smooth_dir_scalar hK _)) x₀ y, neg_neg,
      secondPartial_eq hK]
  change ∫ y, secondPartial f i j y * g y = _
  rw [s1, s2, neg_neg]
  congr 1; ext y
  rw [s3, mul_comm]

theorem secondPartial_congr {h₁ h₂ : Space → ℝ} {z : Space} (h : h₁ =ᶠ[𝓝 z] h₂) (a b : Fin 3) :
    secondPartial h₁ a b z = secondPartial h₂ a b z := by
  unfold secondPartial
  rw [(h.iteratedFDeriv ℝ 2).eq_of_nhds]

end Breakdown.FundSol.Internal
