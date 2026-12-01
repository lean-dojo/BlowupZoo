/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.MidpointSlopes.Bounds

/-!
# The midpoint slope budget near the origin

The differentiated quotient is enclosed before taking its square, preserving
the cancellation between the residual and its derivative. Each of the first
800 panels contributes its width times the squared slope enclosure. Upward
rounding to integer units avoids accumulating unrelated rational denominators.
Sixteen checked blocks cover all 800 panels exactly once.
-/

@[expose] public section

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- The checked block budgets certify the complete midpoint slope sum. -/
private theorem midpointSlopeUnits_sum_le :
    (∑ i : Fin 800, midpointSlopeUnits i) ≤ 16000000000000000000 := by
  have hblocks (f : Fin 16 → ℕ) (hzero : f 0 ≤ 15850000000000000000)
      (hrest : ∀ b : Fin 15, f b.succ ≤ 10000000000000000) :
      (∑ b : Fin 16, f b) ≤ 16000000000000000000 := by
    rw [Fin.sum_univ_succ]
    have hs : (∑ b : Fin 15, f b.succ) ≤ 150000000000000000 := by
      calc
        _ ≤ ∑ _ : Fin 15, (10000000000000000 : ℕ) :=
          Finset.sum_le_sum fun b _ ↦ hrest b
        _ = _ := by norm_num
    exact (add_le_add hzero hs).trans (by norm_num)
  exact midpointSlopeUnits_sum_eq_blocks.le.trans
    (hblocks midpointSlopeBlock midpointSlopeBlock_zero_le midpointSlopeBlock_succ_le)

/-- The squared slopes of the divided residual have total midpoint energy at most `1.6 · 10⁻⁵`. -/
theorem midpoint_slope_sq_sum_le :
    (1 / 800 : ℝ) * (∑ i : Fin 800,
      deriv candidateLeftNormalizedResidual (referenceMidpointQ (i.castAdd 7200)) ^ 2) ≤
        16 / 10 ^ 6 := by
  calc
    _ = ∑ i : Fin 800,
        deriv candidateLeftNormalizedResidual (referenceMidpointQ (i.castAdd 7200)) ^ 2 / 800 := by
      rw [Finset.mul_sum]
      simp only [div_eq_mul_inv, one_mul, mul_comm]
    _ ≤ ∑ i : Fin 800, (midpointSlopeUnits i : ℝ) / 10 ^ 24 :=
      Finset.sum_le_sum fun i _ ↦ midpoint_slope_sq_le_units i
    _ = ((∑ i : Fin 800, midpointSlopeUnits i : ℕ) : ℝ) / 10 ^ 24 := by
      rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ (16000000000000000000 : ℝ) / 10 ^ 24 :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr midpointSlopeUnits_sum_le) (by positivity)
    _ = _ := by norm_num

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
