/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux2
public import NavierStokes.Unforced.Uniqueness.FundSolMeanValue
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# Measurability, slope bounds and integrability for the pointwise formula of the potential

These are the small facts that give the pointwise formula for the Newtonian potential a meaning:
measurability, a slope bound and integrability. For `f` smooth with compact support and `f(x₀) = 0`,
`Breakdown.FundSol.Internal.integrable_kernelSecondDeriv_mul_aux` shows that
`kernelSecondDeriv i j (x₀ - y) f(y)` is integrable in `y`, since `|f(y)| ≤ L |x₀ - y|` tames the
singularity `|x₀ - y|⁻³`. `NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux4` and
`NavierStokes.Unforced.Uniqueness.FundSolPointwise` use these lemmas.

## Motivation

The integral of the second derivatives of the Newtonian kernel against a function that
vanishes at the singular point must be shown to exist (question `unforced`). This module
proves the integrability and some small facts, for the uniqueness step of the chain `space`.

## The idea

A smooth function `f` with compact support that vanishes at `x₀` satisfies
`|f(y)| ≤ L |x₀ - y|`, because its derivative is bounded. With
`|kernelSecondDeriv i j z| ≤ |z|⁻³` the product `kernelSecondDeriv i j (x₀ - y) f(y)` is
bounded by `L |x₀ - y|⁻²`, which is integrable over a ball; the support of `f` is bounded.

## Main results

* **general lemma** `Breakdown.FundSol.Internal.exists_slope_bound`: for `f` smooth with compact
  support and `f(x₀) = 0` there is `L ≥ 0` with `|f(y)| ≤ L |x₀ - y|` for all `y`.
* **general lemma** `Breakdown.FundSol.Internal.abs_kernelSecondDeriv_mul_le`: under such a slope
  bound, `|kernelSecondDeriv i j (x₀ - y) f(y)| ≤ L |x₀ - y|⁻²`.
* **general lemma** `Breakdown.FundSol.Internal.integrable_kernelSecondDeriv_mul_aux`: the product
  is integrable.
* **general lemma** `Breakdown.FundSol.Internal.kernelSecondDeriv_symm`: the second derivatives of
  the kernel are symmetric in `i` and `j`.
* **general lemma** `Breakdown.FundSol.continuous_secondPartial_of_smooth` (in
  `NavierStokes.Unforced.Uniqueness.FundSolDefs`),
  `Breakdown.FundSol.Internal.exists_secondPartial_bound`: the second partial derivatives of a
  smooth function are continuous, and bounded if the function has compact support.

And three further lemmas, two of them on measurability.

## Relations

The module uses `NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux2` and
`NavierStokes.Unforced.Uniqueness.FundSolMeanValue`. Its lemmas are used by
`NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux4` and
`NavierStokes.Unforced.Uniqueness.FundSolPointwise`, and the continuity of the second
partial derivatives by `NavierStokes.Unforced.FracCell.ReductionLossKernelPotentialTest` and
`NavierStokes.Unforced.CertTorus.HarmonicMeanValue`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real Metric Filter Topology

noncomputable section

namespace Breakdown.FundSol.Internal

theorem measurable_kernelSecondDeriv (i j : Fin 3) : Measurable (kernelSecondDeriv i j) := by
  unfold kernelSecondDeriv
  have hc : ∀ k : Fin 3, Measurable (fun z : Space => z k) := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable
  exact measurable_const.mul ((measurable_const.mul (measurable_norm.inv.pow_const 3)).sub
    (((measurable_const.mul (hc i)).mul (hc j)).mul (measurable_norm.inv.pow_const 5)))

/-- The second derivatives of the kernel are symmetric in `i` and `j`. -/
theorem kernelSecondDeriv_symm (i j : Fin 3) (z : Space) : kernelSecondDeriv j i z = kernelSecondDeriv i j z := by
  unfold kernelSecondDeriv
  by_cases h : i = j
  · subst h; rfl
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]; ring

/-- For `f` smooth with compact support and `f(x₀) = 0` there is `L ≥ 0` with `|f(y)| ≤ L |x₀ - y|`
for all `y`. -/
theorem exists_slope_bound {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {x₀ : Space} (h0 : f x₀ = 0) : ∃ L, 0 ≤ L ∧ ∀ y, |f y| ≤ L * ‖x₀ - y‖ := by
  obtain ⟨L, hL⟩ := (contDiff_infty_iff_fderiv.1 hf).2.continuous.bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  refine ⟨L, (norm_nonneg _).trans (hL 0), fun y => ?_⟩
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => differentiable_of_contDiff_infty hf x) (fun x _ => hL x) (mem_univ x₀) (mem_univ y)
  rw [h0, sub_zero, Real.norm_eq_abs] at this
  rwa [norm_sub_rev]

theorem secondPartial_eq_fun {h : Space → ℝ} (hh : ContDiff ℝ ∞ h) (a b : Fin 3) :
    secondPartial h a b = fun y => fderiv ℝ (fun y => fderiv ℝ h y (unitVector b)) y (unitVector a) := by
  ext y; exact secondPartial_eq hh a b y

theorem exists_secondPartial_bound {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (i j : Fin 3) : ∃ M, ∀ y, |secondPartial f i j y| ≤ M := by
  have hcs : HasCompactSupport (secondPartial f i j) := by
    rw [secondPartial_eq_fun hf]
    exact (hc.fderiv_apply (𝕜 := ℝ) _).fderiv_apply (𝕜 := ℝ) _
  obtain ⟨M, hM⟩ := (continuous_secondPartial_of_smooth hf i j).bounded_above_of_compact_support hcs
  exact ⟨M, fun y => by rw [← Real.norm_eq_abs]; exact hM y⟩

/-- If `|f y| ≤ L * ‖x₀ - y‖` for all `y`, then `|kernelSecondDeriv i j (x₀ - y) * f y| ≤ L * ‖x₀ -
y‖⁻¹ ^ 2` for all `y`. -/
theorem abs_kernelSecondDeriv_mul_le {f : Space → ℝ} {L : ℝ} {x₀ : Space}
    (hfL : ∀ y, |f y| ≤ L * ‖x₀ - y‖) (i j : Fin 3) (y : Space) :
    |kernelSecondDeriv i j (x₀ - y) * f y| ≤ L * ‖x₀ - y‖⁻¹ ^ 2 := by
  rw [abs_mul]
  calc |kernelSecondDeriv i j (x₀ - y)| * |f y| ≤ ‖x₀ - y‖⁻¹ ^ 3 * (L * ‖x₀ - y‖) :=
        mul_le_mul (abs_kernelSecondDeriv_le i j _) (hfL y) (abs_nonneg _) (by positivity)
    _ = L * ‖x₀ - y‖⁻¹ ^ 2 := by rw [mul_left_comm, inv_pow_three_mul_self]

/-- For `f` smooth with compact support and `f x₀ = 0`, the function
`y ↦ kernelSecondDeriv i j (x₀ - y) * f y` is integrable. -/
theorem integrable_kernelSecondDeriv_mul_aux {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {x₀ : Space} (h0 : f x₀ = 0) (i j : Fin 3) :
    Integrable (fun y => kernelSecondDeriv i j (x₀ - y) * f y) := by
  obtain ⟨L, hL, hfL⟩ := exists_slope_bound hf hc h0
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall x₀
  set R' := max R 0 + 1 with hR'
  refine Integrable.mono' (((integrable_ballPow (n := 2) le_rfl R').comp_sub_left x₀).const_mul L)
    (((measurable_kernelSecondDeriv i j).comp (measurable_const.sub measurable_id)).mul
      hf.continuous.measurable).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  by_cases hy : y ∈ tsupport f
  · have h1 : ‖x₀ - y‖ < R' := by
      have := hR hy
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at this
      linarith [le_max_left R 0]
    rw [ballPow_of_lt h1]
    exact abs_kernelSecondDeriv_mul_le hfL i j y
  · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, abs_zero]
    exact mul_nonneg hL (ballPow_nonneg _ _ _)

end Breakdown.FundSol.Internal
