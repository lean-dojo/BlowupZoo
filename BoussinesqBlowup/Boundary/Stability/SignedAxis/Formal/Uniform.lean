module

public import BoussinesqBlowup.Boundary.Stability.SignedAxis.Formal.Damping
public import BoussinesqBlowup.Boundary.Stability.SignedAxis.Formal.Tail

/-!
# The signed axis damping at binary and printed parameters

## Motivation
What can rounding the radial tail cost in a signed one-point damping test?

## The idea
Subtract the two logarithmic slopes before bounding either. The common masses cancel in
the numerator. The more singular mass controls the loss near zero; the tail controls
the logarithm left by exponent rounding at infinity. Multiply by the signed radial speed.

## Main results
* `axisRadialSlope_uniform` (all): a uniform upper bound for each signed difference.
* `FrozenProfile.dampingCoefficient_axis_of_reserve` (all): transfer with a same-cell reserve.

## Relations
Uses `tail_mean_sub_le_of_mass_defect` and `FrozenProfile.dampingCoefficient_axis_signed`.

## What stays open
Positivity of the rounded margin does not by itself bound the reserve.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

local notation "shift" => (axisSlopeRoundingShift : ℝ)

/-- The varying tail mass of the first radial Hölder weight in the two parameter systems. -/
def axisHolderTailMass (binary : Bool) (radius : ℝ) : ℝ :=
  if binary then (binaryHolderTailCoeff : ℝ) * radius ^ (binaryVorticityTail : ℝ)
  else 1 / 5 * radius ^ (-(1 / 6) : ℝ)

local notation "tailMass" => axisHolderTailMass

private theorem mass_nonneg (binary : Bool) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ tailMass binary r := by
  cases binary
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hr _)
  · exact mul_nonneg (by norm_num [binaryHolderTailCoeff]) (Real.rpow_nonneg hr _)

private theorem mass_eq {r : ℝ} (hr : 0 < r) :
    tailMass true r = (1 + 6 * shift) * tailMass false r * r ^ shift := by
  have exponent : (binaryVorticityTail : ℝ) = -(1 / 6 : ℝ) + shift := by
    norm_num [axisSlopeRoundingShift, binaryVorticityTail]
  simp only [axisHolderTailMass, ite_true, Bool.false_eq_true, ite_false]
  rw [exponent, Real.rpow_add hr]
  have coef : (binaryHolderTailCoeff : ℝ) = (1 + 6 * shift) / 5 := by
    norm_num [axisSlopeRoundingShift, binaryVorticityTail, binaryHolderTailCoeff]
  rw [coef]; ring

private theorem mass_loss_le {r : ℝ} (hr : 0 < r) :
    tailMass false r - tailMass true r ≤ shift / 5 * r ^ (-2 : ℝ) := by
  have hg : 0 ≤ shift := by
    norm_num [axisSlopeRoundingShift, binaryVorticityTail]
  have ht : 0 ≤ tailMass false r := by dsimp [axisHolderTailMass]; positivity
  rcases le_total 1 r with h | h
  · have m := exact_holder_tail_mass_le (show (signedSlopeComparisonRadius : ℝ) ≤ r from
      (by norm_num [signedSlopeComparisonRadius] : (signedSlopeComparisonRadius : ℝ) ≤ 1).trans h)
    exact (sub_nonpos.mpr m).trans (by positivity)
  rw [mass_eq hr]
  have htprod : tailMass false r * r ^ shift ≤ (1 + 6 * shift) * tailMass false r * r ^ shift :=
    mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hg ht]) (Real.rpow_nonneg hr.le _)
  have tangent := Real.add_one_le_exp (Real.log r * shift)
  rw [← Real.rpow_def_of_pos hr] at tangent
  have loglo := Real.neg_rpow_div_le_log hr.le (show (0 : ℝ) < 1 by norm_num)
  rw [div_one] at loglo
  have tcap : tailMass false r ≤ (1 / 5) * r ^ (-(1 : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr h (by norm_num)) (by norm_num)
  have cost := mul_le_mul_of_nonneg_right (mul_le_mul tcap (neg_le.mp loglo) (by
    exact neg_nonneg.mpr (Real.log_nonpos hr.le h)) (by positivity)) hg
  have sq : r ^ (-(1 : ℝ)) * r ^ (-(1 : ℝ)) = r ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hr]; norm_num
  have final : (1 / 5 * r ^ (-(1 : ℝ))) * r ^ (-(1 : ℝ)) * shift = shift / 5 * r ^ (-2 : ℝ) := by
    rw [mul_assoc (1 / 5 : ℝ), sq]; ring
  rw [final] at cost
  nlinarith only [htprod, mul_le_mul_of_nonneg_left tangent ht, cost]

private theorem common_log_le {r : ℝ} (hr : 0 < r) :
    (r ^ (-2 : ℝ) + 1 / 2 * r ^ (-(1/2) : ℝ)) * Real.log r ≤ 45 / 2 * tailMass false r := by
  have ht : 0 ≤ tailMass false r := by dsimp [axisHolderTailMass]; positivity
  rcases le_total r 1 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos hr.le h)).trans
      (by positivity)
  have smaller := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (-2 : ℝ) ≤ -(1/2))
  have logcap := Real.log_le_rpow_div hr.le (by norm_num : (0 : ℝ) < 1/3)
  have prod := mul_le_mul (show r ^ (-2 : ℝ) + 1 / 2 * r ^ (-(1/2) : ℝ) ≤
      3 / 2 * r ^ (-(1/2) : ℝ) by linarith) logcap (Real.log_nonneg h) (by positivity)
  have powers : r ^ (-(1/2) : ℝ) * r ^ (1/3 : ℝ) = r ^ (-(1/6) : ℝ) := by
    rw [← Real.rpow_add hr]; norm_num
  change _ ≤ 45 / 2 * (1 / 5 * r ^ (-(1/6) : ℝ))
  nlinarith only [prod, powers]

private theorem gain_le {r : ℝ} (hr : 0 < r) :
    tailMass true r - tailMass false r ≤
      tailMass true r * (shift * Real.log r) + 6 * shift * tailMass false r := by
  have hu := mass_nonneg true hr.le
  have tan := Real.add_one_le_exp (Real.log r * -shift)
  rw [← Real.rpow_def_of_pos hr] at tan
  have undo : tailMass true r * r ^ (-shift) = (1 + 6 * shift) * tailMass false r := by
    rw [mass_eq hr, mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, mul_one]
  nlinarith only [mul_le_mul_of_nonneg_left tan hu, undo]

/-- Logarithmic slope of the first radial Hölder weight, with either the exact or binary tail. -/
def axisRadialSlope (binary : Bool) (r : ℝ) : ℝ :=
  let mass := r ^ (-2 : ℝ) + 1 / 2 * r ^ (-(1/2) : ℝ)
  let common := -2 * r ^ (-2 : ℝ) - (1 / 2 * r ^ (-(1/2) : ℝ)) / 2
  (common + (if binary then (binaryVorticityTail : ℝ) else -(1 / 6)) * tailMass binary r) /
    (mass + tailMass binary r)

/-- The two signed rounding losses are bounded independently of radius, even arbitrarily
close to the axis vertex. The estimate does not consume any signed stability margin. -/
theorem axisRadialSlope_uniform {r : ℝ} (hr : 0 < r) :
    axisRadialSlope false r - axisRadialSlope true r ≤ (axisSlopeLossFactors.1 : ℝ) * shift ∧
      axisRadialSlope true r - axisRadialSlope false r ≤ (axisSlopeLossFactors.2 : ℝ) * shift := by
  rw [show (axisSlopeLossFactors.1 : ℝ) = 2 / 5 by norm_num [axisSlopeLossFactors],
    show (axisSlopeLossFactors.2 : ℝ) = 46 by norm_num [axisSlopeLossFactors]]
  let mass := r ^ (-2 : ℝ) + 1 / 2 * r ^ (-(1/2) : ℝ)
  let common := -2 * r ^ (-2 : ℝ) - (1 / 2 * r ^ (-(1/2) : ℝ)) / 2
  let tail := tailMass false r
  let altered := tailMass true r
  let power : ℝ := -(1 / 6)
  have hm : 0 < mass := by dsimp [mass]; positivity
  have ht : 0 ≤ tail := by dsimp [tail, axisHolderTailMass]; positivity
  have ha : 0 ≤ altered := mass_nonneg true hr.le
  have hg : 0 ≤ shift := by
    norm_num [axisSlopeRoundingShift, binaryVorticityTail]
  have hc : 0 ≤ power * mass - common := by
    dsimp [power, mass, common]; linarith only [(Real.rpow_pos_of_pos hr (-2 : ℝ)).le,
      (Real.rpow_pos_of_pos hr (-(1/2) : ℝ)).le]
  have hcap : power * mass - common ≤ 2 * mass := by
    dsimp [power, mass, common]; linarith only [(Real.rpow_pos_of_pos hr (-2 : ℝ)).le,
      (Real.rpow_pos_of_pos hr (-(1/2) : ℝ)).le]
  have hu : 0 < mass + altered := by positivity
  change (common + power * tail) / (mass + tail) -
    (common + (binaryVorticityTail : ℝ) * altered) / (mass + altered) ≤ _ ∧
    (common + (binaryVorticityTail : ℝ) * altered) / (mass + altered) -
    (common + power * tail) / (mass + tail) ≤ _
  constructor
  · apply PDE.Analysis.tail_mean_sub_le_of_mass_defect hm ht ha
      (by norm_num [binaryVorticityTail, power]) hc hcap (by positivity)
    have hl : 2 * (tail - altered) ≤ 2 / 5 * shift * mass := by
      have loss := mass_loss_le hr
      dsimp only [mass, tail, altered]
      nlinarith only [loss, mul_nonneg hg (Real.rpow_pos_of_pos hr (-(1/2) : ℝ)).le]
    have big : mass * mass ≤ (mass + tail) * (mass + altered) :=
      mul_le_mul (by linarith) (by linarith) hm.le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hl hm.le,
      mul_le_mul_of_nonneg_left big (show 0 ≤ 2 / 5 * shift by positivity)]
  · have unit : (common + (binaryVorticityTail : ℝ) * altered) / (mass + altered) ≤
        (common + power * altered) / (mass + altered) + shift := by
      rw [div_add' _ _ _ hu.ne', div_le_div_iff_of_pos_right hu]
      have gap : (binaryVorticityTail : ℝ) = power + shift := by
        norm_num [power, axisSlopeRoundingShift, binaryVorticityTail]
      rw [gap]; nlinarith only [mul_nonneg hg hm.le]
    have bound := PDE.Analysis.tail_mean_sub_le_of_mass_defect (common := common) hm ha ht
      (le_refl power) hc hcap (show 0 ≤ 45 * shift by positivity)
    apply le_trans (sub_le_sub_right unit _)
    suffices step : (common + power * altered) / (mass + altered) -
        (common + power * tail) / (mass + tail) ≤ 45 * shift by linarith only [step]
    apply bound
    have gain : altered - tail ≤ altered * (shift * Real.log r) + 6 * shift * tail := gain_le hr
    have logcap : mass * Real.log r ≤ 45 / 2 * tail := common_log_le hr
    have costs := mul_le_mul_of_nonneg_right logcap (mul_nonneg ha hg)
    nlinarith only [mul_le_mul_of_nonneg_left gain hm.le, costs,
      mul_nonneg hg (mul_nonneg hm.le ht), mul_nonneg hg (sq_nonneg mass),
      mul_nonneg hg (mul_nonneg ha hm.le)]

/-- The horizontal term and reaction are unchanged. Only the radial speed on this cell
multiplies the difference between the exact and rounded logarithmic slopes. -/
theorem FrozenProfile.dampingCoefficient_axis_rounding_le (P : FrozenProfile) {x : ℝ^2}
    (hoff : x 0 ≠ 0) :
    let velocity := P.numericalTransport x
    let radial := (∑ j, x j * velocity j) / ‖x‖ ^ 2
    let reaction := P.numericalVorticityRate - velocity 0 / (2 * x 0)
    P.dampingCoefficient 0 axisWeight x ≤ reaction + radial * axisRadialSlope true ‖x‖ +
      shift * ((axisSlopeLossFactors.1 : ℝ) * max radial 0 +
        (axisSlopeLossFactors.2 : ℝ) * max (-radial) 0) := by
  intro velocity radial reaction
  have hr : 0 < ‖x‖ := norm_pos_iff.2 fun he ↦ hoff (by simp [he])
  obtain ⟨forward, reverse⟩ := axisRadialSlope_uniform hr
  have physical : P.dampingCoefficient 0 axisWeight x =
      reaction + radial * axisRadialSlope false ‖x‖ := by
    rw [P.dampingCoefficient_axis_signed hoff]
    dsimp [axisRadialSlope, axisHolderTailMass, reaction, radial, velocity]; ring
  rw [physical]
  rcases le_total 0 radial with hp | hn
  · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)]
    nlinarith only [mul_le_mul_of_nonneg_left forward hp]
  · rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
    nlinarith only [mul_le_mul_of_nonneg_left reverse (neg_nonneg.mpr hn)]

/-- A reserve in the normalized cell margin pays for both the target rate and the signed
rounding loss. The horizontal quotient is subtracted, so its lower endpoint is needed. -/
theorem FrozenProfile.dampingCoefficient_axis_of_reserve (P : FrozenProfile) {x : ℝ^2}
    (hoff : x 0 ≠ 0) (upper lower cost rate : ℝ) :
    let velocity := P.numericalTransport x
    let radial := (∑ j, x j * velocity j) / ‖x‖ ^ 2
    P.numericalVorticityRate + radial * axisRadialSlope true ‖x‖ ≤ upper →
    lower ≤ velocity 0 / x 0 →
    rate + shift * ((axisSlopeLossFactors.1 : ℝ) * max radial 0 +
        (axisSlopeLossFactors.2 : ℝ) * max (-radial) 0) ≤ -upper + lower / 2 - cost →
    P.dampingCoefficient 0 axisWeight x + cost ≤ -rate := by
  intro velocity radial hup hlo reserve
  have compare := P.dampingCoefficient_axis_rounding_le hoff
  change _ ≤ _ - velocity 0 / (2 * x 0) + radial * _ + _ at compare
  rw [show velocity 0 / (2 * x 0) = (velocity 0 / x 0) / 2 by ring] at compare
  linarith only [compare, hup, hlo, reserve]

end Boussinesq.BoundaryBlowup
