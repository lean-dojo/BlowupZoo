/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.ResidualValues

public import CAS.Numerics.Sums

/-!
# Integer replay of the canonical midpoint square sum

Each natural number bounds one canonical residual square in units of
`2⁻¹⁰⁰`. The balanced checker verifies the interval upper bounds against the
global convolution arrays. Summing the integers introduces no rounding error.
Padding rows contribute nonnegative upper bounds and need no analytic values.
-/

@[expose] public section

open CAS.Numerics

open CAS.Continuum RationalInterval

namespace DeGregorio.Certificates.Residual

namespace Convolution

/-- Fixed-point denominator of the residual square upper bounds. -/
def squareDenominator : ℕ := 2 ^ 100

/-- Each active row checks the canonical residual square enclosure. -/
def squareCheck (i upper : ℕ) : Bool :=
  if h : i < 8000 then
    decide (((residualInterval ⟨i, h⟩).powNat 2).hi ≤ (upper : ℚ) / squareDenominator)
  else true

/-- A successful row is an upper bound on the canonical midpoint square. -/
private theorem squareCheck_sound (i : Fin 8000) (upper : ℕ)
    (h : squareCheck i.val upper = true) :
    canonicalResidual (referenceMidpointQ i) ^ 2 ≤ (upper : ℝ) / squareDenominator := by
  have hq : ((residualInterval i).powNat 2).hi ≤ (upper : ℚ) / squareDenominator := by
    simpa only [squareCheck, i.isLt, ↓reduceDIte, decide_eq_true_eq] using h
  have hr := (powNat_sound (residualInterval_sound i) 2).2.trans (Rat.cast_le.mpr hq)
  simpa only [Rat.cast_div, Rat.cast_natCast] using hr

/-- All active midpoint squares are bounded by the exact sum of the checked integer table. -/
theorem midpoint_sum_le_of_checked (a : CoefficientTree 13)
    (h : a.check squareCheck 0 = true) :
    (∑ i : Fin 8000, canonicalResidual (referenceMidpointQ i) ^ 2) ≤
      (a.pack 1 : ℝ) / squareDenominator := by
  have hrow (i : Fin 8000) :
      canonicalResidual (referenceMidpointQ i) ^ 2 ≤
        (a.lookup i.val : ℝ) / squareDenominator := by
    apply squareCheck_sound
    simpa only [zero_add] using a.check_sound squareCheck 0 h
      (show i.val < 2 ^ 13 by omega)
  have hsum : (∑ i : Fin 8000, a.lookup i.val) ≤ a.pack 1 := by
    rw [← a.sum_lookup, Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by norm_num : 8000 ≤ 2 ^ 13)) (by intros; exact Nat.zero_le _)
  calc
    _ ≤ ∑ i : Fin 8000, (a.lookup i.val : ℝ) / squareDenominator :=
      Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : Fin 8000, a.lookup i.val : ℕ) / (squareDenominator : ℝ) := by
      simp only [Nat.cast_sum, Finset.sum_div]
    _ ≤ (a.pack 1 : ℝ) / squareDenominator :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hsum) (Nat.cast_nonneg _)

end Convolution

end DeGregorio.Certificates.Residual
