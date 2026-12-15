module

public import BoussinesqBlowup.Boundary.Stability.SignedAxis.Formal.Uniform
public import Upstream.PDEAtlas.Analysis.Scalar.Powers.InversePowerMean

/-!
# Charging the printed axis slope on a regular mesh cell

## Motivation
When do the binary radial-weight tables pay for a coordinate of the printed perturbation cost?

## The idea
The binary mean degree decreases away from the lower corner. The change to the printed
weight has a uniform additive cost. A different corner supplies the directional cosine;
its larger radius can pay this cost before the signed forcing and damping are combined.

## Main results
* `axisRadialSlope_le_corner_price` (all): a common-corner price for one physical direction.
* `axisCorner_reserve_of_sq` (all): test the necessary reserve without subtracting two radii.

## Relations
Uses `PDE.Analysis.inversePowerMean_le_at_lower` and `axisRadialSlope_uniform`.

## What stays open
The origin cell has zero lower radius. The full signed margin involves other terms as well.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

private def coeff : Fin 3 → ℝ := ![1, 1 / 2, (binaryHolderTailCoeff : ℝ)]
private def degree : Fin 3 → ℝ := ![2, 1 / 2, -(binaryVorticityTail : ℝ)]

private theorem binaryMean (r : ℝ) :
    (∑ idx, coeff idx * r ^ (-degree idx) * degree idx) / (∑ idx, coeff idx * r ^ (-degree idx)) =
      -axisRadialSlope true r := by
  simp [Fin.sum_univ_three, coeff, degree, axisRadialSlope, axisHolderTailMass, ← neg_div]
  ring

private theorem floor_le_mean {r : ℝ} (hr : 0 < r) :
    -(binaryVorticityTail : ℝ) ≤ -axisRadialSlope true r := by
  rw [← binaryMean]
  have hc (idx : Fin 3) : 0 ≤ coeff idx := by
    fin_cases idx <;> norm_num [coeff, binaryHolderTailCoeff]
  have hd (idx : Fin 3) : -(binaryVorticityTail : ℝ) ≤ degree idx := by
    fin_cases idx <;> norm_num [degree, binaryVorticityTail]
  have mass (idx : Fin 3) : 0 ≤ coeff idx * r ^ (-degree idx) :=
    mul_nonneg (hc idx) (Real.rpow_nonneg hr.le _)
  have positive : 0 < ∑ idx, coeff idx * r ^ (-degree idx) := Finset.sum_pos' (fun i _ ↦ mass i)
    ⟨0, Finset.mem_univ _, mul_pos (by norm_num [coeff]) (Real.rpow_pos_of_pos hr _)⟩
  rw [le_div_iff₀ positive, Finset.mul_sum]
  exact Finset.sum_le_sum fun idx _ ↦ by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hd idx) (mass idx)

/-- On a positive-radius cell the corner price for one coordinate pays the difference
between the printed and binary perturbation slopes if the adjacent radius has enough slack.
The comparison concerns the perturbation cost, not the signed frozen damping. -/
theorem axisRadialSlope_le_corner_price {lower radius adjacent direction cap : ℝ}
    (hl : 0 < lower) (hr : lower ≤ radius) (ha : lower ≤ adjacent)
    (hd : 0 ≤ direction) (hc : direction ≤ cap)
    (reserve : ((axisSlopeLossFactors.2 : ℝ) * (axisSlopeRoundingShift : ℝ)) * lower ≤
      (adjacent - lower) * -(binaryVorticityTail : ℝ)) :
    direction ^ 2 * -axisRadialSlope false radius ≤
      cap ^ 2 * (adjacent / lower * -axisRadialSlope true lower) := by
  have monotone := PDE.Analysis.inversePowerMean_le_at_lower coeff degree hl hr
    (by intro idx; fin_cases idx <;> norm_num [coeff, binaryHolderTailCoeff])
    ⟨0, by norm_num [coeff]⟩
  rw [binaryMean, binaryMean] at monotone
  have floor := floor_le_mean hl
  have price : -axisRadialSlope false radius ≤ adjacent / lower * -axisRadialSlope true lower := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    have loss := (axisRadialSlope_uniform (hl.trans_le hr)).2
    nlinarith only [mul_le_mul_of_nonneg_right loss hl.le,
      mul_le_mul_of_nonneg_right monotone hl.le,
      mul_le_mul_of_nonneg_left floor (sub_nonneg.mpr ha), reserve]
  have positive : 0 ≤ adjacent / lower * -axisRadialSlope true lower :=
    mul_nonneg (div_nonneg (hl.le.trans ha) hl.le) ((by norm_num [binaryVorticityTail] :
      (0 : ℝ) ≤ -(binaryVorticityTail : ℝ)).trans floor)
  exact (mul_le_mul_of_nonneg_left price (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hc 2) positive)

end Boussinesq.BoundaryBlowup


namespace Boussinesq.BoundaryBlowup

/-- Exact squared-distance test for the two directional prices, without subtracting square roots. -/
theorem axisCorner_reserve_of_sq {lower adjacent : ℝ} (hl : 0 ≤ lower) (ha : 0 ≤ adjacent)
    (hsq : ((1 + (axisSlopeLossFactors.2 : ℝ) * (axisSlopeRoundingShift : ℝ) /
      -(binaryVorticityTail : ℝ)) * lower) ^ 2 ≤ adjacent ^ 2) :
    ((axisSlopeLossFactors.2 : ℝ) * (axisSlopeRoundingShift : ℝ)) * lower ≤
      (adjacent - lower) * -(binaryVorticityTail : ℝ) := by
  have hp : 0 < -(binaryVorticityTail : ℝ) := by norm_num [binaryVorticityTail]
  have hg : 0 ≤ (axisSlopeLossFactors.2 : ℝ) * (axisSlopeRoundingShift : ℝ) := by
    norm_num [axisSlopeLossFactors, axisSlopeRoundingShift, binaryVorticityTail]
  have h := (sq_le_sq₀ (mul_nonneg (by positivity) hl) ha).mp hsq
  norm_num [axisSlopeLossFactors, axisSlopeRoundingShift, binaryVorticityTail] at h ⊢
  linarith only [h]

end Boussinesq.BoundaryBlowup
