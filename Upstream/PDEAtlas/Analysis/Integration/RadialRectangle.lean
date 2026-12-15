module

public import PDE.Analysis.Integration.Rectangle.MixedPrimitive
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A radial mixed primitive on planar rectangles

## Motivation
What is the mass of the mixed moment `x y / r` on a rectangle touching the origin?

## The idea
The mixed derivative of the cube of the radius divided by three is the moment. Its apparent
singularity at the origin is removable, and the first derivative along a coordinate axis is zero
in the transverse calculation where the square-root derivative alone would be singular.

## Main results
* `integral_mixedRadialMoment_rectangle` (all): the planar integral is a mixed corner difference.

## Relations
Applies `integral_integral_eq_cornerSum` and `setIntegral_coordinateRectangle` to the uncut
stretching mass in (D.17).

## What stays open
This geometric identity does not supply bounds on a velocity derivative.
-/

public noncomputable section

open Set MeasureTheory

namespace PDE.Analysis

/-- The signed first radial moment extends continuously across the origin with value zero. -/
theorem continuous_mixedRadialMoment : Continuous (fun pt : ℝ^2 ↦ pt 0 * pt 1 / ‖pt‖) := by
  apply continuous_iff_continuousAt.mpr
  intro pt
  by_cases hz : pt = 0
  · subst pt
    change Filter.Tendsto _ _ _
    simp only [PiLp.zero_apply, zero_mul, zero_div]
    apply squeeze_zero_norm (a := fun p : ℝ^2 ↦ ‖p‖)
    · intro p
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (norm_nonneg _)]
      by_cases hp : p = 0
      · simp [hp]
      apply (div_le_iff₀ (norm_pos_iff.mpr hp)).mpr
      exact mul_le_mul (PiLp.norm_apply_le p 0) (PiLp.norm_apply_le p 1)
        (abs_nonneg _) (norm_nonneg _)
    · simpa only [norm_zero] using (continuous_norm.continuousAt (x := (0 : ℝ^2))).tendsto
  · fun_prop (disch := exact norm_ne_zero_iff.mpr hz)

/-- The mixed radial moment integrates exactly on any ordered rectangle, even when the origin
lies inside it. The four corner values are those of `r³/3`, not samples of the integrand. -/
theorem integral_mixedRadialMoment_rectangle {left right bottom top : ℝ}
    (horizontal : left ≤ right) (vertical : bottom ≤ top) :
    ∫ pt in coordinateRectangle left right bottom top, pt 0 * pt 1 / ‖pt‖ =
      cornerSum (fun x y : ℝ ↦ (x^2 + y^2) ^ (3/2 : ℝ) / 3) left right bottom top := by
  rw [setIntegral_coordinateRectangle horizontal vertical continuous_mixedRadialMoment.continuousOn]
  have radius (x y : ℝ) : ‖(!₂[x,y] : ℝ^2)‖ = √(x^2 + y^2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  simp only [radius]
  change (∫ x in left..right, ∫ y in bottom..top, x * y / √(x^2 + y^2)) = _
  have edge (x y : ℝ) : HasDerivAt (fun t : ℝ ↦ (t^2 + y^2) ^ (3/2 : ℝ) / 3)
      (x * √(x^2 + y^2)) x := by
    have quad := (hasDerivAt_pow 2 x).add_const (y^2)
    convert (quad.rpow_const (Or.inr (by norm_num : (1:ℝ) ≤ 3/2))).div_const 3 using 1
    rw [Real.sqrt_eq_rpow]; norm_num; ring
  apply integral_integral_eq_cornerSum (k₁ := fun x y : ℝ ↦ x * √(x^2 + y^2))
  · intro x _ y _
    by_cases zero : x = 0
    · subst x; simpa using hasDerivAt_const y (0 : ℝ)
    have pos : 0 < x^2 + y^2 := by positivity
    have deriv := ((hasDerivAt_pow 2 y).const_add (x^2)).sqrt pos.ne'
    convert deriv.const_mul x using 1
    ring
  · intro x _
    by_cases zero : x = 0
    · subst x; simp
    apply Continuous.intervalIntegrable
    fun_prop (disch := intro y; positivity)
  · exact fun x _ ↦ edge x bottom
  · exact fun x _ ↦ edge x top
  all_goals apply Continuous.intervalIntegrable; fun_prop

end PDE.Analysis
