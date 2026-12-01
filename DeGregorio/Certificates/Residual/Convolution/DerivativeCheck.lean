/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.ResidualVariation
public import DeGregorio.Certificates.Residual.Convolution.WeightedSum

/-!
# Midpoint squares of the candidate residual derivative

The existing curvature and transport convolutions enclose the derivative's
cancellation formula. One square table can therefore supply both derivative
midpoint sums. These sums concern the frozen candidate at the panel midpoints;
the continuum remainder and the transfer to the canonical profile are in
`DerivativeIntegral`.
-/

@[expose] public section

open CAS.Numerics

open CAS.Continuum RationalInterval

namespace DeGregorio.Certificates.Residual

namespace Convolution

/-- Check a square upper bound for the candidate derivative at one midpoint. -/
def derivativeSquareCheck (i upper : ℕ) : Bool :=
  if h : i < 8000 then
    decide (((midpointResidualDeriv ⟨i, h⟩).powNat 2).hi ≤
      (upper : ℚ) / squareDenominator)
  else true

/-- The derivative identification turns the interval row into a bound on `deriv`. -/
private theorem derivativeSquareCheck_sound (i : Fin 8000) (upper : ℕ)
    (h : derivativeSquareCheck i.val upper = true) :
    deriv (candidatePanelResidual i) (referenceMidpointQ i) ^ 2 ≤
      (upper : ℝ) / squareDenominator := by
  have hq : ((midpointResidualDeriv i).powNat 2).hi ≤
      (upper : ℚ) / squareDenominator := by
    simpa only [derivativeSquareCheck, dite_eq_left i.isLt, decide_eq_true_eq] using h
  rw [(hasDerivAt_candidatePanelResidual i (referenceMidpoint_mem_panel i)).deriv]
  have hr := (powNat_sound (midpointResidualDeriv_sound i) 2).2.trans (Rat.cast_le.mpr hq)
  simpa only [Rat.cast_div, Rat.cast_natCast] using hr

/-- Any nonnegative rational weight reuses the same checked derivative-square table. -/
theorem derivative_midpoint_weighted_sum_le_of_checked (a : CoefficientTree 13)
    (h : a.check derivativeSquareCheck 0 = true) (w : ℕ → ℚ)
    (hw : ∀ i < 8000, 0 ≤ w i) :
    (∑ i : Fin 8000, (w i.val : ℝ) *
      deriv (candidatePanelResidual i) (referenceMidpointQ i) ^ 2) ≤
        (a.sumMap (weightedSquare w) 0 : ℝ) / squareDenominator := by
  apply a.sum_le_sumMap (by norm_num) _ (weightedSquare w) _ (Nat.cast_nonneg _)
  intro i
  have hs := derivativeSquareCheck_sound i (a.lookup i.val)
    (by simpa only [zero_add] using
      a.check_sound derivativeSquareCheck 0 h (show i.val < 2 ^ 13 by omega))
  have hc : (w i.val : ℝ) * (a.lookup i.val : ℝ) ≤
      (weightedSquare w i.val (a.lookup i.val) : ℝ) := by
    exact_mod_cast Nat.le_ceil (w i.val * a.lookup i.val)
  calc
    _ ≤ (w i.val : ℝ) * ((a.lookup i.val : ℝ) / squareDenominator) :=
      mul_le_mul_of_nonneg_left hs (Rat.cast_nonneg.mpr (hw i.val i.isLt))
    _ = ((w i.val : ℝ) * (a.lookup i.val : ℝ)) / squareDenominator := by
      rw [mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)

/-- The inverse-square weight on the left half of the paper mesh. -/
def leftDerivativeMidpointWeight (i : ℕ) : ℚ :=
  if i < 4000 then (1600 / (2 * i + 1)) ^ 2 else 0

/-- The left derivative weight is nonnegative at every address, including padding rows. -/
theorem leftDerivativeMidpointWeight_nonneg (i : ℕ) :
    0 ≤ leftDerivativeMidpointWeight i := by
  unfold leftDerivativeMidpointWeight
  split_ifs <;> positivity

end Convolution

end DeGregorio.Certificates.Residual
