module

public import BoussinesqBlowup.Boundary.Stability.PoissonDomain.Formal.BinaryPrices
public import BoussinesqBlowup.Boundary.Stability.WeightPowerSums
public import BoussinesqBlowup.Boundary.Analysis.WeightPowerBounds

/-!
# The regularized axis-weight ratios on the origin rectangle

## Motivation
Can the finite modified weight price on the first rectangle bound the printed ratios
without evaluating either singular weight at the origin?

## The idea
Cancel the common horizontal factor against the first term of the denominator. Either its
exponent absorbs the rounded tail shift, or its coefficient absorbs the convex chord error.
The remaining regularized numerator and the nonnegative radial power increase with radius.

## Main results
* `axis_ratio_le_origin_price` (family): either reserve gives the modified price at the
  outer radius, for every positive-coordinate point in the unit disk below that radius.

## Relations
Uses `binaryVorticityTail_chord`, `holderWeight_zero_eq` and `decayWeight_eq_axialPowerSum`.
This bounds two multipliers in the remaining forcing of `SupWeight.axis_margin_iff`.

## What stays open
Neither the evaluated interval minimum nor the signed physical first-cell remainder is a
consequence of the isolated weight comparison.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE.Analysis

private abbrev tailDegree : ℝ := binaryVorticityTail
private abbrev tailCoeff : ℝ := binaryHolderTailCoeff
private abbrev shift : ℝ := axisSlopeRoundingShift
private abbrev radial (radius : ℝ) := radius ^ (-2 : ℝ) + 1 / 2 * radius ^ (-(1/2) : ℝ) +
  tailCoeff * radius ^ tailDegree
private abbrev regular (radius : ℝ) := 1 + 1 / 2 * radius ^ (3 / 2 : ℝ) +
  tailCoeff * radius ^ (2 + tailDegree)

private theorem exponent_pays {x : ℝ^2} {gap : ℝ} (pos : 0 < ‖x‖) (unit : ‖x‖ ≤ 1)
    (reserve : shift ≤ gap) : ‖x‖ ^ gap * holderWeight 0 x ≤ radial ‖x‖ := by
  have shift0 : 0 ≤ shift := by norm_num [shift, axisSlopeRoundingShift, binaryVorticityTail]
  have gap0 := shift0.trans reserve
  have tail : tailDegree ≤ gap + -(1/6 : ℝ) := by
    have eq : shift = tailDegree + 1/6 := by norm_num [shift, axisSlopeRoundingShift, tailDegree]
    linarith only [eq, reserve]
  have cmp (expo : ℝ) := Real.rpow_le_rpow_of_exponent_ge pos unit (by linarith : expo ≤ gap + expo)
  have last := mul_le_mul
    (show (1/5 : ℝ) ≤ tailCoeff by norm_num [tailCoeff, binaryHolderTailCoeff])
    (Real.rpow_le_rpow_of_exponent_ge pos unit tail) (Real.rpow_nonneg pos.le _)
    (by norm_num [tailCoeff, binaryHolderTailCoeff])
  rw [holderWeight_zero_eq, mul_add, mul_add, mul_left_comm _ (1/2), mul_left_comm _ (1/5),
    ← Real.rpow_add pos, ← Real.rpow_add pos, ← Real.rpow_add pos]
  exact add_le_add (add_le_add (cmp _) (mul_le_mul_of_nonneg_left (cmp _) (by norm_num))) last

/-- Interpolation into the leading power covers the printed vorticity weight at every
positive radius. The excess factor is just the displacement of the mild exponent. -/
theorem holderWeight_zero_le_shift_mul_binary {x : ℝ^2} (pos : 0 < ‖x‖) :
    holderWeight 0 x ≤ (1 + (axisSlopeRoundingShift : ℝ)) * binaryHolderWeightZero x := by
  change holderWeight 0 x ≤ (1 + shift) * radial ‖x‖
  let part := (tailDegree + 1/6) / (tailDegree + 2)
  have hchord := binaryVorticityTail_chord pos
  change ‖x‖ ^ (-(1/6) : ℝ) ≤ (1 - part) * ‖x‖ ^ tailDegree + part * ‖x‖ ^ (-2 : ℝ) at hchord
  have lead : 1 + part / 5 ≤ 1 + shift := by
    norm_num [part, shift, tailDegree, binaryVorticityTail, axisSlopeRoundingShift]
  have mid : 1 / 2 ≤ (1 + shift) * (1 / 2 : ℝ) := by
    norm_num [shift, axisSlopeRoundingShift, binaryVorticityTail]
  have last : (1 - part) / 5 ≤ (1 + shift) * tailCoeff := by
    norm_num [part, shift, tailCoeff, tailDegree, binaryHolderTailCoeff,
      axisSlopeRoundingShift, binaryVorticityTail]
  rw [holderWeight_zero_eq]
  dsimp only [radial]
  linarith only [hchord, mul_le_mul_of_nonneg_right lead (Real.rpow_nonneg pos.le (-2 : ℝ)),
    mul_le_mul_of_nonneg_right mid (Real.rpow_nonneg pos.le (-(1/2) : ℝ)),
    mul_le_mul_of_nonneg_right last (Real.rpow_nonneg pos.le tailDegree)]

/-- The first denominator term cancels the axis singularity. An exponent or coefficient
reserve then pays for the exact tail throughout the cell; only its upper radius is used. -/
theorem axis_ratio_le_origin_price (component : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant)
    {upper coef degree : ℝ} (inside : ‖x‖ ≤ upper) (unit : upper ≤ 1) (positive : 0 < coef)
    (hd : degree ≤ -2)
    (reserve : (coef ≤ (decayCoeff component 0 : ℝ) ∧
        (axisSlopeRoundingShift : ℝ) ≤ degree - (decayExponent component 0 : ℝ)) ∨
      (coef * (1 + (axisSlopeRoundingShift : ℝ)) ≤ (decayCoeff component 0 : ℝ) ∧
        degree = (decayExponent component 0 : ℝ))) :
    axisWeight x / decayWeight component x ≤ (1 + 1 / 2 * upper ^ (3 / 2 : ℝ) +
      (binaryHolderTailCoeff : ℝ) * upper ^ (2 + (binaryVorticityTail : ℝ))) *
      upper ^ (-2 - degree) / coef := by
  let radius := ‖x‖
  let power : ℝ := decayExponent component 0
  let head : ℝ := decayCoeff component 0
  let factor := |x 0| ^ (-(1/2) : ℝ)
  have hr : 0 < radius := norm_pos_iff.2 (ne_zero_of_mem_quadrant hx)
  have hu : 0 < upper := hr.trans_le inside
  have ht : 0 ≤ tailCoeff := by norm_num [tailCoeff, binaryHolderTailCoeff]
  have wr : 0 ≤ radial radius := by dsimp only [radial]; positivity
  have hf : 0 ≤ factor := Real.rpow_nonneg (abs_nonneg _) _
  have priced : coef * (radius ^ (degree - power) * holderWeight 0 x) ≤ head * radial radius := by
    rcases reserve with ⟨coef_le, gap_le⟩ | ⟨coef_le, rfl⟩
    · exact (mul_le_mul_of_nonneg_left
        (exponent_pays hr (inside.trans unit) gap_le) positive.le).trans
        (mul_le_mul_of_nonneg_right coef_le wr)
    · rw [show (decayExponent component 0 : ℝ) - power = 0 from sub_self _, Real.rpow_zero, one_mul]
      exact (mul_le_mul_of_nonneg_left (holderWeight_zero_le_shift_mul_binary hr) positive.le).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right coef_le wr)
  have normRad : radius ^ (2 : ℝ) * radial radius = regular radius := by
    dsimp only [radial, regular]
    rw [mul_add, mul_add, mul_left_comm _ (1/2), mul_left_comm _ tailCoeff,
      ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]
    norm_num
  have charge : regular radius ≤ regular upper := by
    have middle := Real.rpow_le_rpow hr.le inside (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have last := Real.rpow_le_rpow hr.le inside
      (by norm_num [tailDegree, binaryVorticityTail] : 0 ≤ 2 + tailDegree)
    exact add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left middle (by norm_num)))
      (mul_le_mul_of_nonneg_left last ht)
  have powerSplit : radius ^ (degree - power) * radius ^ (2 : ℝ) *
      radius ^ (-2 - degree) * radius ^ power = 1 := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr,
      show degree - power + 2 + (-2 - degree) + power = 0 by ring, Real.rpow_zero]
  have lead : head * (factor * radius ^ power) ≤ decayWeight component x := by
    rw [decayWeight_eq_axialPowerSum]
    apply Finset.single_le_sum (f := fun idx : Fin 5 ↦ (decayCoeff component idx : ℝ) *
      axialPower 0 (decayAxialExponent idx) (decayExponent component idx : ℝ) x)
      _ (Finset.mem_univ 0)
    intro idx _
    exact mul_nonneg (growTermCoeff_nonneg component (.inl idx))
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hr.le _))
  have regular_pos : 0 ≤ regular upper := by dsimp only [regular]; positivity
  have scale := mul_le_mul charge
    (Real.rpow_le_rpow hr.le inside (by linarith only [hd] : 0 ≤ -2 - degree))
    (Real.rpow_nonneg hr.le _) regular_pos
  have extra : 0 ≤ radius ^ (2 : ℝ) * radius ^ (-2-degree) * radius ^ power * factor := by
    positivity
  have gh : 0 ≤ head := growTermCoeff_nonneg component (.inl 0)
  change axisWeight x / decayWeight component x ≤ regular upper * upper ^ (-2-degree) / coef
  rw [div_le_div_iff₀ (decayWeight_pos component hx) positive]
  calc
    axisWeight x * coef = (coef * (radius ^ (degree - power) * holderWeight 0 x)) *
        (radius ^ (2 : ℝ) * radius ^ (-2-degree) * radius ^ power * factor) := by
      change holderWeight 0 x * factor * coef = _
      linear_combination -holderWeight 0 x * coef * factor * powerSplit
    _ ≤ _ := mul_le_mul_of_nonneg_right priced extra
    _ = (regular radius * radius ^ (-2-degree)) * (head * (factor * radius ^ power)) := by
      rw [← normRad]; ring
    _ ≤ _ := mul_le_mul scale lead (mul_nonneg gh (mul_nonneg hf (Real.rpow_nonneg hr.le _)))
      (mul_nonneg regular_pos (Real.rpow_nonneg hu.le _))

end Boussinesq.BoundaryBlowup
