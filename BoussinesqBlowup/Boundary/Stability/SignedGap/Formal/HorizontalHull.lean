module

public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.Transverse

/-!
# The two-sided movement price on a horizontal segment

## Motivation
Which physical secant endpoints enter the signed movement and its lower floor?

## The idea
Normalize the nonzero separation to one. The transverse velocity then enters as a
negative multiple of the absolute secant. The upper price can use a smaller multiplier
and a signed lower secant, whereas the floor needs both transverse endpoints.

## Main results
* `holderGapRate_horizontal_hull` (all): a floor and a signed upper from secant intervals.

## Relations
Uses `holderGapRate_horizontal` and `holderGapRateModulus_mul_norm_smul`; the two sides
supply movement estimates to `FrozenProfile.signedHolderRow_of_axis_endpoint`.

## What stays open
Identification of the derivative intervals and the common forcing of the same stored row.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- Signed secants of the nondilation velocity give a lower and an upper bound on
the full horizontal movement. A smaller nonnegative transverse multiplier still gives
a valid signed upper even when the lower secant is negative. -/
theorem holderGapRate_horizontal_hull (j : Fin 3) {gap : ℝ^2} (hx : gap 0 ≠ 0) (hy : gap 1 = 0)
    (velocity : ℝ^2) (dilation : ℝ) {lower upper crossLow crossHigh coeff : ℝ}
    (along : velocity 0 / gap 0 - dilation ∈ Set.Icc lower upper)
    (cross : velocity 1 / gap 0 ∈ Set.Icc crossLow crossHigh)
    (hc : 0 ≤ coeff) (room : coeff ≤ holderGapRateModulus j !₂[1, 0] !₂[0, 1] ∨ crossLow ≤ 0) :
    FrozenProfile.holderGapRate j gap velocity ∈ Set.Icc
      (-dilation / 2 - upper / 2 -
        holderGapRateModulus j !₂[1, 0] !₂[0, 1] * max (-crossLow) crossHigh)
      (-dilation / 2 - lower / 2 - coeff * crossLow) := by
  let unit : ℝ^2 := !₂[1, 0]
  let normal : ℝ^2 := !₂[0, 1]
  let width := |gap 0|
  have hw : 0 < width := abs_pos.mpr hx
  have unit_ne : unit ≠ 0 := fun he ↦ by simpa [unit] using congrArg (fun v : ℝ^2 ↦ v 0) he
  have cancel := holderGapRateModulus_mul_norm_smul j unit normal hw
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw, ← mul_assoc] at cancel
  have scale := mul_right_cancel₀ (norm_ne_zero_iff.mpr unit_ne) cancel
  have factor : holderGapRateModulus j gap !₂[0, velocity 1] =
      holderGapRateModulus j (width • unit) normal * |velocity 1| := by
    simp [holderGapRateModulus, hy, unit, normal, width, abs_of_nonneg]; ring
  have gain : holderGapRateModulus j gap !₂[0, velocity 1] =
      holderGapRateModulus j unit normal * |velocity 1 / gap 0| := by
    rw [factor, ← scale, abs_div]
    change _ = _ * width * (|velocity 1| / width)
    field_simp
  have crossAbs : |velocity 1 / gap 0| ≤ max (-crossLow) crossHigh := abs_le.mpr
    ⟨(neg_le_neg (le_max_left (-crossLow) crossHigh)).trans (by simpa using cross.1),
      cross.2.trans (le_max_right ..)⟩
  have high := mul_le_mul_of_nonneg_left crossAbs (holderGapRateModulus_nonneg j unit normal)
  have low : coeff * crossLow ≤ holderGapRateModulus j unit normal * |velocity 1 / gap 0| := by
    rcases room with room | nonpos
    · exact (mul_le_mul_of_nonneg_left (cross.1.trans (le_abs_self _)) hc).trans
        (mul_le_mul_of_nonneg_right room (abs_nonneg _))
    · exact (mul_nonpos_of_nonneg_of_nonpos hc nonpos).trans
        (mul_nonneg (holderGapRateModulus_nonneg ..) (abs_nonneg _))
  rw [holderGapRate_horizontal j hx hy, gain]
  constructor
  · change -dilation / 2 - upper / 2 - holderGapRateModulus j unit normal * _ ≤ _
    linarith only [along.2, high]
  · change _ ≤ -dilation / 2 - lower / 2 - coeff * crossLow
    linarith only [along.1, low]

end Boussinesq.BoundaryBlowup
