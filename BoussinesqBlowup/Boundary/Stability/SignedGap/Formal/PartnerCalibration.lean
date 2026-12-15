module

public import BoussinesqBlowup.Boundary.Stability.SignedAxis.Formal.OriginRatios
public import BoussinesqBlowup.Boundary.Stability.PoissonDomain.Formal.TemperatureReserve
public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.OutputWeight
public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.RadialRatio
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Calibrating the partner weight in the vorticity increment

## Motivation
Does a bound for the ratio of the binary radial weights pay the printed local coupling?

## The idea
Interpolate the shifted binary temperature exponent into the printed leading and trailing
powers. The resulting coefficients fit one unit roundoff. Use the vorticity weight estimate
in the opposite direction before dividing by the two positive denominators.

## Main results
* `radialTemperatureWeight_le_roundoff_mul` (all): one relative upper at every positive radius.
* `partner_ratio_calibration` (all): a parent upper pays the weight part at either endpoint.
* `partner_ratio_le_corner_prices` (all): the three competitors need only cover one outer corner.

## Relations
Uses `holderWeight_zero_le_shift_mul_binary`; calibrates the parent ratio in the two anchored
estimates of `vorticityCoupling_le_of_partnerHeights`.

## What stays open
The parent enclosures, the separate normalization of the gap, and the competing direct operand.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open FloatLib.Floats.Formats.BinaryInterchange

/-- One binary64 unit roundoff covers all four temperature coefficients and the displacement
of the last power, simultaneously for every radius. The chord charges the leading term. -/
theorem radialTemperatureWeight_le_roundoff_mul {radius : ℝ} (hr : 0 < radius) :
    radialTemperatureWeight true radius ≤
      (1 + Model.unitRoundoffAt .binary64) * radialTemperatureWeight false radius := by
  let part : ℝ := (axisSlopeRoundingShift : ℝ) / (1 / 6 + 5 / 2)
  have part0 : 0 ≤ part := by norm_num [part, axisSlopeRoundingShift, binaryVorticityTail]
  have part1 : part ≤ 1 := by norm_num [part, axisSlopeRoundingShift, binaryVorticityTail]
  have mix : (1 - part) * (1 / 6) + part * (-(5 / 2)) = -(binaryVorticityTail : ℝ) := by
    norm_num [part, axisSlopeRoundingShift, binaryVorticityTail]
  have chord := (convexOn_rpow_left hr).2 (Set.mem_univ (1 / 6 : ℝ))
    (Set.mem_univ (-(5 / 2) : ℝ)) (sub_nonneg.mpr part1) part0 (sub_add_cancel 1 part)
  change radius ^ ((1 - part) * (1 / 6) + part * (-(5 / 2))) ≤
    (1 - part) * radius ^ (1 / 6 : ℝ) + part * radius ^ (-(5 / 2) : ℝ) at chord
  rw [mix] at chord
  have tail := mul_le_mul_of_nonneg_left chord
    (show 0 ≤ (binaryHolderWeightCoeff 1 3 : ℝ) by norm_num [binaryHolderWeightCoeff])
  have lead := Real.rpow_nonneg hr.le (-(5 / 2) : ℝ)
  have mid := Real.rpow_nonneg hr.le (-1 : ℝ)
  have third := Real.rpow_nonneg hr.le (-(1 / 2) : ℝ)
  have last := Real.rpow_nonneg hr.le (1 / 6 : ℝ)
  norm_num [radialTemperatureWeight, Fin.sum_univ_four, binaryTemperatureExponent,
    holderWeightExponent, holderWeightCoeff, binaryHolderWeightCoeff, binaryVorticityTailCoeff,
    part, axisSlopeRoundingShift, binaryVorticityTail, Model.unitRoundoffAt_eq,
    FloatFormat.binary64] at tail lead mid third last ⊢
  linarith only [tail, lead, mid, third, last]

/-- The exact binary ratio at any nonzero point already pays the radial-weight calibration
for the local forcing comparison. A physical parent must enclose that ratio separately. -/
theorem partner_ratio_calibration {point : ℝ^2} (hr : 0 < ‖point‖) {upper : ℝ}
    (encloses : binaryHolderWeightZero point / radialTemperatureWeight true ‖point‖ ≤ upper) :
    49 / 50 * (holderWeight 0 point / holderWeight 1 point) ≤ upper := by
  have denom := holderWeight_pos 1 (norm_pos_iff.mp hr)
  have numerator := holderWeight_zero_le_shift_mul_binary hr
  have binaryPos : 0 < radialTemperatureWeight true ‖point‖ := by
    apply Finset.sum_pos (fun term _ ↦ ?_) Finset.univ_nonempty
    apply mul_pos _ (Real.rpow_pos_of_pos hr _)
    fin_cases term <;> norm_num [binaryHolderWeightCoeff, binaryVorticityTailCoeff]
  have temp := radialTemperatureWeight_le_roundoff_mul hr
  change radialTemperatureWeight true ‖point‖ ≤ (1 + Model.unitRoundoffAt .binary64) *
    holderWeight 1 point at temp
  have scale : 49 / 50 * (1 + (axisSlopeRoundingShift : ℝ)) *
      (1 + Model.unitRoundoffAt .binary64) ≤ 1 := by
    norm_num [axisSlopeRoundingShift, binaryVorticityTail, Model.unitRoundoffAt_eq,
      FloatFormat.binary64]
  have bin : 0 ≤ binaryHolderWeightZero point := by
    unfold binaryHolderWeightZero radialPrice
    have : 0 ≤ (binaryHolderTailCoeff : ℝ) := by norm_num [binaryHolderTailCoeff]
    positivity
  refine le_trans ?_ encloses
  rw [← mul_div_assoc, div_le_div_iff₀ denom binaryPos]
  calc
    _ ≤ (49 / 50 * ((1 + (axisSlopeRoundingShift : ℝ)) * binaryHolderWeightZero point)) *
        ((1 + Model.unitRoundoffAt .binary64) * holderWeight 1 point) :=
      mul_le_mul (mul_le_mul_of_nonneg_left numerator (by norm_num)) temp binaryPos.le
        (by have : 0 ≤ (axisSlopeRoundingShift : ℝ) := by
              norm_num [axisSlopeRoundingShift, binaryVorticityTail]
            positivity)
    _ = (49 / 50 * (1 + (axisSlopeRoundingShift : ℝ)) * (1 + Model.unitRoundoffAt .binary64)) *
        (binaryHolderWeightZero point * holderWeight 1 point) := by ring
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right scale (mul_nonneg bin denom.le)

/-- On an outer parent the binary ratio at the inner corner suffices for all three
competitors. The padded corner maximum needs no interior curvature estimate here. -/
theorem partner_ratio_le_corner_prices {corner point : ℝ^2}
    (outer : (3 / 2 : ℝ) ^ 6 ≤ ‖corner‖) (ordered : ‖corner‖ ≤ ‖point‖)
    {raw regular corners padding : ℝ}
    (direct : binaryHolderWeightZero corner / radialTemperatureWeight true ‖corner‖ ≤ raw)
    (modified : binaryHolderWeightZero corner / radialTemperatureWeight true ‖corner‖ ≤ regular)
    (nodal : binaryHolderWeightZero corner / radialTemperatureWeight true ‖corner‖ ≤ corners)
    (pad : 0 ≤ padding) :
    49 / 50 * (holderWeight 0 point / holderWeight 1 point) ≤
      min (min raw regular) (corners + padding) := by
  let root := fun p : ℝ^2 ↦ ‖p‖ ^ ((6 : ℝ)⁻¹)
  have sixth (p : ℝ^2) : ‖p‖ = root p ^ 6 :=
    (Real.rpow_inv_natCast_pow (norm_nonneg p) (by decide : 6 ≠ 0)).symm
  have beginRoot : 3 / 2 ≤ root corner := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (Real.rpow_nonneg (norm_nonneg corner) _) (by decide : 6 ≠ 0)).mp
    rwa [← sixth]
  have dec := holderRatio_le_of_outer_roots beginRoot
    (Real.rpow_le_rpow (norm_nonneg corner) ordered (by norm_num)) (sixth corner) (sixth point)
  apply (mul_le_mul_of_nonneg_left dec (by norm_num : (0 : ℝ) ≤ 49 / 50)).trans
  apply partner_ratio_calibration (lt_of_lt_of_le (by norm_num) outer)
  exact le_min (le_min direct modified) (nodal.trans (le_add_of_nonneg_right pad))

end Boussinesq.BoundaryBlowup
