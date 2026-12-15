module

public import PDE.Fluid.Incompressible.HalfPlane.WeightedStreamBounds

/-!
# The mass of a radial power outside a quadrant disk

## Motivation
What fraction of the planar tail is required when a certificate integrates only the quadrant?

## The idea
Both coordinate reflections preserve the exterior disk and its radial density. Folding its
integral divides the full polar-coordinate value by four; the axes have measure zero.

## Main results
* `PDE.Analysis.lintegral_quadrant_compl_ball_rpow` (all): the exact nonnegative tail.

## Relations
Uses `lintegral_compl_ball_zero_rpow` and `integral_eq_four_mul_setIntegral_quadrant`.

## What stays open
An application still has to bound its integrand by this power.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric GreenFunction IncompressibleFlow
open scoped ENNReal
namespace PDE.Analysis

/-- The exterior integral of a nonnegative radial power over the positive quadrant. -/
theorem lintegral_quadrant_compl_ball_rpow {c R γ : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (hγ : γ < 1) :
    ∫⁻ y in (ball (0 : ℝ^2) R)ᶜ ∩ quadrant, ENNReal.ofReal (c * ‖y‖ ^ (γ - 3)) =
      ENNReal.ofReal (c * (Real.pi * R ^ (γ - 1) / (2 * (1 - γ)))) := by
  let outside := (ball (0 : ℝ^2) R)ᶜ
  let F (y : ℝ^2) := c * ‖y‖ ^ (γ - 3)
  have hm : MeasurableSet outside := measurableSet_ball.compl
  have hn (y : ℝ^2) : 0 ≤ F y := by dsimp [F]; positivity
  have hmass := lintegral_compl_ball_zero_rpow hc hR hγ
  have hi : IntegrableOn F outside := integrableOn_of_abs_le_of_lintegral_le hm Subset.rfl
    (show Measurable F by dsimp [F]; fun_prop).aestronglyMeasurable
    (fun y _ ↦ (abs_of_nonneg (hn y)).le) hmass.le
  have he (i : Fin 2) (y : ℝ^2) : outside.indicator F (PDE.Common.coordinateReflection i y) =
      outside.indicator F y := by
    simp [outside, Set.indicator, F, PDE.Common.norm_coordinateReflection]
  have h := integral_eq_four_mul_setIntegral_quadrant (hi.integrable_indicator hm) (he 0) (he 1)
  rw [integral_indicator hm, setIntegral_indicator hm] at h
  have hval := congrArg ENNReal.toReal ((ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall hn)).trans hmass)
  rw [ENNReal.toReal_ofReal (integral_nonneg hn), ENNReal.toReal_ofReal (by positivity)] at hval
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set inter_subset_left) (.of_forall hn)]
  congr 1
  change ∫ y in outside ∩ quadrant, F y = _
  rw [inter_comm outside quadrant]
  calc _ = c * (2 * Real.pi * R ^ (γ - 1) / (1 - γ)) / 4 := by linarith only [h, hval]
       _ = _ := by rw [div_mul_eq_div_div]; ring

end PDE.Analysis
