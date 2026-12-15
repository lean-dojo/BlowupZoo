module

public import BoussinesqBlowup.Boundary.Analysis.WeightPowerBounds

/-!
# The angular factor in the horizontal quotient price

## Motivation
Does the vertical angular factor bound the horizontal increment of a factored vorticity mode?

## The idea
On a small cell away from the origin take a mode with a flat local plateau. The variation of
the leading inverse-square weight alone exceeds the product price with the two axes exchanged.
The other two powers are decreasing, so they increase the discrepancy rather than covering it.

## Main results
* `swapped_price_lt_holderWeight_increment` (example): a family of horizontal pairs in
  the open quadrant on which the swapped price is smaller than the physical increment.
* `factored_plateau_price_le` (example): the two separate factor prices imply this small price.
* `modified_vorticity_factor_caps` (family): loose caps for both the exact and enclosed powers.

## Relations
Uses `holderWeight_zero_eq`. The factored candidate in the signed vorticity row needs a
horizontal rather than vertical estimate for the derivative of the inverse squared radius.

## What stays open
The value of either candidate on the stored response, and the signed margin after repair.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- On this family of horizontal observations the inverse-square difference alone exceeds
the swapped product price. The remaining two terms of the printed weight both decrease. -/
theorem swapped_price_lt_holderWeight_increment {width : ℝ} (hw : 0 < width)
    (hsmall : width ≤ 1 / 128) :
    let left : ℝ^2 := !₂[8 * width, width / 2]
    let right : ℝ^2 := !₂[9 * width, width / 2]
    1 / (1024 * width ^ 2) + 2 / (64 * width) < holderWeight 0 left - holderWeight 0 right := by
  intro left right
  have sizes (k : ℝ) : ‖(!₂[k * width, width / 2] : ℝ^2)‖ ^ 2 =
      (k ^ 2 + 1 / 4) * width ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (k * width) ^ 2 + (width / 2) ^ 2 = _
    ring
  have hl : ‖left‖ ^ 2 = 257 / 4 * width ^ 2 := by convert sizes 8 using 1; norm_num
  have hr : ‖right‖ ^ 2 = 325 / 4 * width ^ 2 := by convert sizes 9 using 1; norm_num
  have hp : 0 < ‖left‖ := by nlinarith [sq_pos_of_pos hw, norm_nonneg left]
  have hle : ‖left‖ ≤ ‖right‖ := by
    apply (sq_le_sq₀ (norm_nonneg left) (norm_nonneg right)).mp
    rw [hl, hr]; nlinarith [sq_nonneg width]
  have mono (p : ℝ) (he : p ≤ 0) := Real.rpow_le_rpow_of_nonpos hp hle he
  have hmain : 1 / (1024 * width ^ 2) + 2 / (64 * width) <
      (‖left‖ ^ 2)⁻¹ - (‖right‖ ^ 2)⁻¹ := by
    rw [hl, hr]
    field_simp [hw.ne']
    nlinarith
  rw [holderWeight_zero_eq, holderWeight_zero_eq, Real.rpow_neg (norm_nonneg left),
    Real.rpow_neg (norm_nonneg right), Real.rpow_two, Real.rpow_two]
  linarith only [hmain, mono (-(1 / 2)) (by norm_num), mono (-(1 / 6)) (by norm_num)]

/-- For a plateau the angular callback for the other coordinate is too small: even the
loose height and slope caps of two for the modified weight do not repair its product price. -/
theorem factored_plateau_price_le {width height slope : ℝ} (hw : 0 < width)
    (hh : height ≤ 2) (hd : slope ≤ 2) :
    width * (2 / (Real.sqrt 65 * (8 * width) ^ 3) * height + slope / (8 * width) ^ 2) ≤
      1 / (1024 * width ^ 2) + 2 / (64 * width) := by
  have hroot : 8 ≤ Real.sqrt 65 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hbase : 2 / (Real.sqrt 65 * (8 * width) ^ 3) ≤ 1 / (2048 * width ^ 3) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hroot) (pow_pos hw 3).le]
  calc
    _ ≤ width * (1 / (2048 * width ^ 3) * 2 + 2 / (8 * width) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hw.le
      exact add_le_add ((mul_le_mul_of_nonneg_left hh (by positivity)).trans
        (mul_le_mul_of_nonneg_right hbase (by norm_num)))
        (div_le_div_of_nonneg_right hd (sq_nonneg _))
    _ = _ := by field_simp [hw.ne']; ring

/-- Below radius one, both the height and the radial slope of the regular factor admit
loose caps uniform over the interval of the shifted tail power and its coefficient. -/
theorem modified_vorticity_factor_caps {radius coeff exponent : ℝ} (hr : 0 ≤ radius)
    (hunit : radius ≤ 1) (hc : 0 ≤ coeff) (hcu : coeff ≤ 1 / 4)
    (hl : 1 ≤ exponent) (hu : exponent ≤ 2) :
    1 + 1 / 2 * radius ^ (3 / 2 : ℝ) + coeff * radius ^ exponent ≤ 2 ∧
    3 / 4 * radius ^ (1 / 2 : ℝ) + coeff * exponent * radius ^ (exponent - 1) ≤ 2 := by
  have hp (p : ℝ) (hn : 0 ≤ p) := Real.rpow_le_one hr hunit hn
  have hprod := mul_le_mul hcu hu (by linarith : 0 ≤ exponent) (by norm_num)
  have bound (weight p : ℝ) (hw : 0 ≤ weight) (he : 0 ≤ p) :=
    mul_le_of_le_one_right hw (hp p he)
  constructor
  · linarith only [bound (1 / 2) (3 / 2) (by norm_num) (by norm_num),
      bound coeff exponent hc (by linarith), hcu]
  · linarith only [bound (3 / 4) (1 / 2) (by norm_num) (by norm_num),
      bound (coeff * exponent) (exponent - 1) (mul_nonneg hc (by linarith)) (by linarith), hprod]

end Boussinesq.BoundaryBlowup
