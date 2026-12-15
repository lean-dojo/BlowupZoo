module

public import BoussinesqBlowup.Boundary.Stability.PoissonDomain.Formal.BinaryPrices
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local Poisson height and slope

## Motivation
Can both nonnegative terms of a weighted derivative use one rounding allowance?

## The idea
Interpolate the last power between the leading and binary powers. Comparing the two
positive moments coefficient by coefficient also prices the product rule along any path.

## Main results
* `poissonHolder_moments_le` (all): the height and slope at any positive radius.
* `poissonHolder_product_deriv_le` (all): both product-rule terms together.
* `exists_near_pair_exceeding_height_slope` (example): height is not oscillation.

## Relations
Uses `binaryVorticityTail_chord` and the same factor as `normalizedRegionalPrice_le`.
Both targets are optional singular-region source prices.

## What stays open
Origin limits and each competing local, reflected and far price still need identification.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE PDE.Common

/-- The positive numerator of minus the radial derivative of a three-term price,
after multiplying the derivative by the radius. -/
def radialPriceSlope (coeff power radius : ℝ) : ℝ :=
  2 * radius ^ (-2 : ℝ) + 1 / 4 * radius ^ (-(1 / 2) : ℝ) -
    coeff * power * radius ^ power

/-- The radial derivative does not mix the powers. This form retains the common positive
radial divisor when applying the product rule to a Poisson error along a coordinate line. -/
theorem hasDerivAt_radialPrice (coeff power : ℝ) {radius : ℝ} (hr : 0 < radius) :
    HasDerivAt (radialPrice coeff power) (-(radialPriceSlope coeff power radius) / radius)
      radius := by
  have leg (exponent : ℝ) :=
    Real.hasDerivAt_rpow_const (x := radius) (p := exponent) (Or.inl hr.ne')
  convert ((leg (-2)).add ((leg (-(1 / 2))).const_mul (1 / 2))).add
    ((leg power).const_mul coeff) using 1
  · rfl
  · simp only [Real.rpow_sub_one hr.ne', radialPriceSlope]; ring

/-- The positive height and slope numerator of the printed weight each fit the same
binary64 price factor, for every positive radius, not only beyond the first knot. -/
theorem poissonHolder_moments_le {radius : ℝ} (hr : 0 < radius) :
    radialPrice (1 / 5) (-(1 / 6)) radius ≤ (regionalEllipticFactor : ℝ) *
      radialPrice binaryHolderTailCoeff binaryVorticityTail radius ∧
    radialPriceSlope (1 / 5) (-(1 / 6)) radius ≤ (regionalEllipticFactor : ℝ) *
      radialPriceSlope binaryHolderTailCoeff binaryVorticityTail radius := by
  have chord := binaryVorticityTail_chord hr
  have lead := Real.rpow_nonneg hr.le (-2 : ℝ)
  have middle := Real.rpow_nonneg hr.le (-(1 / 2) : ℝ)
  have tail := Real.rpow_nonneg hr.le (binaryVorticityTail : ℝ)
  norm_num [binaryVorticityTail] at chord tail lead
  constructor <;>
    norm_num [radialPrice, radialPriceSlope, regionalEllipticFactor, binaryVorticityTailCoeff,
      binaryVorticityTail, binaryHolderTailCoeff] <;>
    linarith only [chord, inv_nonneg.mpr lead, middle, tail]

/-- The magnitude of the derivative of the actual weighted error fits one regional factor
times the sum of the two unsigned computational prices. No signed cancellation is assumed. -/
theorem poissonHolder_product_deriv_le {field radius : ℝ → ℝ} {time fieldRate radiusRate : ℝ}
    (hf : HasDerivAt field fieldRate time) (hd : HasDerivAt radius radiusRate time)
    (hr : 0 < radius time) :
    |deriv (fun t ↦ field t * radialPrice (1 / 5) (-(1 / 6)) (radius t)) time| ≤
      (regionalEllipticFactor : ℝ) * (|fieldRate| *
        radialPrice binaryHolderTailCoeff binaryVorticityTail (radius time) +
        (|field time| * |radiusRate| / radius time) *
          radialPriceSlope binaryHolderTailCoeff binaryVorticityTail (radius time)) := by
  obtain ⟨height, slope⟩ := poissonHolder_moments_le hr
  have hheight : 0 ≤ radialPrice (1 / 5) (-(1 / 6)) (radius time) := by
    unfold radialPrice; positivity
  have hslope : 0 ≤ radialPriceSlope (1 / 5) (-(1 / 6)) (radius time) := by
    unfold radialPriceSlope; ring_nf; positivity
  have key := hf.mul ((hasDerivAt_radialPrice (1 / 5) (-(1 / 6)) hr).comp time hd)
  change |deriv (field * (radialPrice (1 / 5) (-(1 / 6)) ∘ radius)) time| ≤ _
  rw [key.deriv]
  apply (abs_add_le ..).trans
  simp only [abs_mul, abs_div, abs_neg, abs_of_nonneg hheight, abs_of_nonneg hslope,
    abs_of_pos hr, Function.comp_apply]
  convert add_le_add (mul_le_mul_of_nonneg_left height (abs_nonneg fieldRate))
    (mul_le_mul_of_nonneg_left slope
      (show 0 ≤ |field time| * |radiusRate| / radius time by positivity)) using 1 <;> ring

/-- Even a smooth signed function on a single positive cell disproves interpolation
with absolute height in place of oscillation. Its slope and height are at most one. -/
theorem exists_near_pair_exceeding_height_slope :
    ∃ field : ℝ → ℝ, (∀ point ∈ Set.Icc (1 : ℝ) 3, |field point| ≤ 1) ∧
      (∀ point, HasDerivAt field 1 point) ∧
      1 < |field 3 - field 1| / Real.sqrt |(3 : ℝ) - 1| := by
  refine ⟨fun point ↦ point - 2, ?_, fun point ↦ (hasDerivAt_id point).sub_const 2, ?_⟩
  · intro point hp
    exact abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
  · norm_num
    exact Real.one_lt_sqrt_two

end Boussinesq.BoundaryBlowup
