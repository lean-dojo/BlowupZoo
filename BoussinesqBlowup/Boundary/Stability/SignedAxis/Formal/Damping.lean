module

public import BoussinesqBlowup.Boundary.Stability.FarFieldWeights
public import Upstream.PDEAtlas.Analysis.Calculus.Weights.AxialTransport

/-!
# The signed axis damping in the box

## Motivation
How does the radial damping of the vorticity equation change in the axis weight?

## The idea
Subtract the logarithmic derivative of the square root of the horizontal coordinate. Near
the origin, divide the correction to the radial slope by the leading mass alone.

## Main results
* `FrozenProfile.dampingCoefficient_axis_radial_sub` (all): exact conversion off the axis.
* `FrozenProfile.dampingCoefficient_axis_origin_le` (all): a signed upper bound on a disk.

## Relations
Uses `fderiv_common_axial_sum_div` and is read by the box-to-quadrant proof in `FarFieldGlue`.

## What stays open
The exact radial coefficient has not been compared with all three numerical branches.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- The exact signed radial slope and the horizontal transport quotient give the axis damping. -/
theorem FrozenProfile.dampingCoefficient_axis_signed (P : FrozenProfile) {x : ℝ^2}
    (hoff : x 0 ≠ 0) :
    let velocity := P.numericalTransport x
    let radial := (∑ j, x j * velocity j) / ‖x‖ ^ 2
    let first := ‖x‖ ^ (-2 : ℝ)
    let middle := (1/2 : ℝ) * ‖x‖ ^ (-(1/2) : ℝ)
    let tail := (1/5 : ℝ) * ‖x‖ ^ (-(1/6) : ℝ)
    P.dampingCoefficient 0 axisWeight x = P.numericalVorticityRate - velocity 0 / (2 * x 0) +
      radial * ((-2 * first - middle / 2 - tail / 6) / (first + middle + tail)) := by
  dsimp only
  rw [axisWeight_eq_axialPowerSum]
  unfold dampingCoefficient PDE.advectiveDerivative
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 fun he ↦ hoff (by simp [he])
  rw [PDE.Analysis.fderiv_common_axial_sum_div 0 _ _ _ _ hoff]
  · norm_num [Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent]; ring
  · norm_num [Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent]; positivity


/-- At positive radius in a disk, removing the two lower-order masses from the denominator
gives a one-sided envelope for the first radial logarithmic slope. -/
theorem holder_firstCell_log_slope {radius edge : ℝ} (hr : 0 < radius) (hb : radius ≤ edge) :
    let first := radius ^ (-2 : ℝ)
    let middle := (1/2 : ℝ) * radius ^ (-(1/2) : ℝ)
    let tail := (1/5 : ℝ) * radius ^ (-(1/6) : ℝ)
    let slope := (-2 * first - middle/2 - tail/6) / (first + middle + tail)
    (-2 ≤ slope ∧ slope ≤ -2 + 3/4 * edge ^ (3/2 : ℝ) + 11/30 * edge ^ (11/6 : ℝ)) := by
  intro first middle tail slope
  have hf : 0 < first := Real.rpow_pos_of_pos hr _
  have hm : 0 ≤ middle := by dsimp [middle]; positivity
  have ht : 0 ≤ tail := by dsimp [tail]; positivity
  have hs : 0 < first + middle + tail := by linarith
  have hid : slope = -2 + (3/2 * middle + 11/6 * tail) / (first + middle + tail) := by
    dsimp only [slope]; field_simp [hs.ne']; ring
  rw [hid]
  constructor
  · linarith only [div_nonneg (show 0 ≤ 3/2 * middle + 11/6 * tail by positivity) hs.le]
  have price := div_le_div_of_nonneg_left (show 0 ≤ 3/2 * middle + 11/6 * tail by positivity)
    hf (show first ≤ first + middle + tail by linarith)
  have hmdiv : middle / first = 1/2 * radius ^ (3/2 : ℝ) := by
    dsimp [middle, first]; rw [mul_div_assoc, ← Real.rpow_sub hr]; norm_num
  have htdiv : tail / first = 1/5 * radius ^ (11/6 : ℝ) := by
    dsimp [tail, first]; rw [mul_div_assoc, ← Real.rpow_sub hr]; norm_num
  have per : (3/2 * middle + 11/6 * tail) / first =
      3/4 * radius ^ (3/2 : ℝ) + 11/30 * radius ^ (11/6 : ℝ) := by
    rw [add_div, mul_div_assoc (3/2), mul_div_assoc (11/6), hmdiv, htdiv]
    ring
  rw [per] at price
  linarith only [price, Real.rpow_le_rpow hr.le hb (by norm_num : (0:ℝ) ≤ 3/2),
    Real.rpow_le_rpow hr.le hb (by norm_num : (0:ℝ) ≤ 11/6)]

/-- Changing only the common axial power subtracts half the horizontal transport quotient.
The signed box receipt therefore gives the original damping exactly, including its reaction. -/
theorem FrozenProfile.dampingCoefficient_axis_radial_sub (P : FrozenProfile) {x : ℝ^2}
    (hoff : x 0 ≠ 0) : P.dampingCoefficient 0 axisWeight x =
      P.dampingCoefficient 0 (holderWeight 0) x - P.numericalTransport x 0 / x 0 / 2 := by
  rw [axisWeight_eq_axialPowerSum, holderWeight_eq_axialPowerSum]
  unfold dampingCoefficient PDE.advectiveDerivative
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 fun he ↦ hoff (by simp [he])
  have hw : (∑ k, (holderWeightCoeff 0 k : ℝ) * ‖x‖ ^ (holderWeightExponent 0 k : ℝ)) ≠ 0 := by
    norm_num [Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent]; positivity
  rw [PDE.Analysis.fderiv_common_axial_sum_div 0 _ _ _ _ hoff hw,
    PDE.Analysis.fderiv_common_axial_sum_div 0 _ _ _ _ hoff hw]
  ring

/-- On a disk only the positive part of the radial transport pays the slope error.
Negative transport uses the opposite endpoint of the same slope interval. -/
theorem FrozenProfile.dampingCoefficient_axis_origin_le (P : FrozenProfile) {x : ℝ^2}
    (hoff : x 0 ≠ 0) {edge : ℝ} (hb : ‖x‖ ≤ edge) :
    let velocity := P.numericalTransport x
    let radial := (∑ j, x j * velocity j) / ‖x‖ ^ 2
    P.dampingCoefficient 0 axisWeight x ≤ P.numericalVorticityRate - velocity 0 / (2 * x 0) -
      2 * radial + max radial 0 * (3/4 * edge ^ (3/2 : ℝ) + 11/30 * edge ^ (11/6 : ℝ)) := by
  intro velocity radial
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 fun he ↦ hoff (by simp [he])
  obtain ⟨hlo, hhi⟩ := holder_firstCell_log_slope hpos hb
  rw [P.dampingCoefficient_axis_signed hoff]
  change _ + radial * _ ≤ _
  rcases le_total 0 radial with hp | hn
  · rw [max_eq_left hp]
    linarith only [mul_le_mul_of_nonneg_left hhi hp]
  · rw [max_eq_right hn, zero_mul, add_zero]
    linarith only [mul_le_mul_of_nonpos_left hlo hn]

end Boussinesq.BoundaryBlowup
