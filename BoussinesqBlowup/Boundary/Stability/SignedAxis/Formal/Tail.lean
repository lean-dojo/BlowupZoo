module

public import BoussinesqBlowup.Boundary.Interfaces.Constants
public import Upstream.PDEAtlas.Analysis.Scalar.RadialRatio
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exact and rounded radial slopes

## Motivation
On which radii is comparison of the two logarithmic slopes in the favorable direction?

## The idea
The binary tail has a slightly larger exponent and coefficient. Bound the ratio of the two
masses from below by the tangent to the exponential. Then compare their weighted means.

## Main results
* `exact_holder_tail_log_slope_le` (all): one-sided comparison above the sufficient cutoff.

## Relations
Uses `weighted_tail_mean_mono` and `signedSlopeComparisonRadius`; compare the physical slope
in `FrozenProfile.dampingCoefficient_axis_signed`.

## What stays open
This comparison alone does not cover signed transport or the smallest radii.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- Above the sufficient cutoff, the binary coefficient pays for its exponent shift. -/
theorem exact_holder_tail_mass_le {radius : ℝ} (hr : (signedSlopeComparisonRadius : ℝ) ≤ radius) :
    1 / 5 * radius ^ (-(1 / 6) : ℝ) ≤
      (binaryHolderTailCoeff : ℝ) * radius ^ (binaryVorticityTail : ℝ) := by
  let gap := (binaryVorticityTail : ℝ) + 1 / 6
  have hcut : 1 / 256 ≤ radius := by simpa [signedSlopeComparisonRadius] using hr
  have hpos : 0 < radius := by linarith only [hcut]
  have hg : 0 ≤ gap := by norm_num [gap, binaryVorticityTail]
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 256) hcut
  have hbase : Real.log (1 / 256 : ℝ) = -(8 * Real.log 2) := by
    rw [show (1 / 256 : ℝ) = ((2 : ℝ) ^ 8)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num
  rw [hbase] at hlog
  have hlo : -(28 / 5 : ℝ) ≤ Real.log radius := by linarith [Real.log_two_lt_d9]
  have hexp := (add_le_add (mul_le_mul_of_nonneg_right hlo hg) (le_refl (1 : ℝ))).trans
    (Real.add_one_le_exp (Real.log radius * gap))
  rw [← Real.rpow_def_of_pos hpos] at hexp
  have hcoef : (1 / 5 : ℝ) ≤ (binaryHolderTailCoeff : ℝ) * (- (28 / 5) * gap + 1) := by
    norm_num [binaryHolderTailCoeff, gap, binaryVorticityTail]
  have hprod := hcoef.trans (mul_le_mul_of_nonneg_left hexp (by norm_num [binaryHolderTailCoeff]))
  have hex : (binaryVorticityTail : ℝ) = -(1 / 6 : ℝ) + gap := by dsimp [gap]; ring
  rw [hex, Real.rpow_add hpos]
  linarith only [mul_le_mul_of_nonneg_right hprod (Real.rpow_pos_of_pos hpos (-(1 / 6) : ℝ)).le]

/-- Above the cutoff the printed logarithmic slope is below the rounded one; multiplying
by a negative radial speed reverses this comparison. -/
theorem exact_holder_tail_log_slope_le {radius : ℝ}
    (hr : (signedSlopeComparisonRadius : ℝ) ≤ radius) :
    let first := radius ^ (-2 : ℝ)
    let middle := 1 / 2 * radius ^ (-(1 / 2) : ℝ)
    let exactTail := 1 / 5 * radius ^ (-(1 / 6) : ℝ)
    let computed := (binaryHolderTailCoeff : ℝ) * radius ^ (binaryVorticityTail : ℝ)
    (-2 * first - middle / 2 + (-(1 / 6) : ℝ) * exactTail) / (first + middle + exactTail) ≤
      (-2 * first - middle / 2 + (binaryVorticityTail : ℝ) * computed) /
        (first + middle + computed) := by
  dsimp only
  have hcut : 1 / 256 ≤ radius := by simpa [signedSlopeComparisonRadius] using hr
  have hpos : 0 < radius := by linarith only [hcut]
  refine PDE.Analysis.weighted_tail_mean_mono (by positivity) (by positivity)
    (exact_holder_tail_mass_le hr) (by norm_num [binaryVorticityTail]) ?_
  linarith only [(Real.rpow_pos_of_pos hpos (-2 : ℝ)).le,
    (Real.rpow_pos_of_pos hpos (-(1 / 2) : ℝ)).le]

end Boussinesq.BoundaryBlowup
