/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.SecondDerivativeValues
public import DeGregorio.Certificates.Residual.Convolution.DerivativeCheck

/-!
# Checked square sums for the second derivative remainders

Each row stores two square upper bounds. The first controls the regular part
of F'', and the second controls the regular part of (F'/x)' on the left half.
The small jump logarithms and the continuum displacement remain separate.
All intervals reuse the existing source and velocity convolution arrays.
-/

@[expose] public noncomputable section

open CAS.Numerics

open DeGregorio.Profiles
open CAS.Continuum RationalInterval

namespace DeGregorio.Certificates.Residual.Convolution

/-- The regular part of the derivative of the origin-normalized residual derivative. -/
def normalizedRegularResidualSecond (i : Fin 8000) (x : ℝ) : ℝ :=
  regularResidualSecond i x / x - deriv (candidatePanelResidual i) x / x ^ 2

/-- The normalization is performed before squaring to retain its origin cancellation. -/
def normalizedRegularResidualSecondInterval (i : Fin 8000) : RationalInterval :=
  ((regularResidualSecondInterval i).mul (const (1 / referenceMidpointQ i))).sub
    ((midpointResidualDeriv i).mul (const (1 / referenceMidpointQ i ^ 2)))

/-- The normalized second-derivative interval contains the stated real midpoint value. -/
private theorem normalizedRegularResidualSecondInterval_sound (i : Fin 8000) :
    (normalizedRegularResidualSecondInterval i).MemReal
      (normalizedRegularResidualSecond i (referenceMidpointQ i)) := by
  have hd := midpointResidualDeriv_sound i
  rw [← (hasDerivAt_candidatePanelResidual i (referenceMidpoint_mem_panel i)).deriv] at hd
  have h := sub_sound (mul_sound (regularResidualSecondInterval_sound i)
    (memReal_const (1 / referenceMidpointQ i)))
    (mul_sound hd (memReal_const (1 / referenceMidpointQ i ^ (2 : ℕ))))
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, mul_one_div] at h
  exact h

/-- A fixed radix packs both nonnegative square bounds into one natural-number row. -/
def secondSquareRadix : ℕ := 2 ^ 128

/-- Both square bounds are checked against intervals that enclose the real derivatives. -/
def secondResidualSquareCheck (i upper : ℕ) : Bool :=
  if h : i < 8000 then
    decide ((((regularResidualSecondInterval ⟨i, h⟩).powNat 2).hi ≤
      ((upper % secondSquareRadix : ℕ) : ℚ) / squareDenominator) ∧
      (i < 4000 → ((normalizedRegularResidualSecondInterval ⟨i, h⟩).powNat 2).hi ≤
        ((upper / secondSquareRadix : ℕ) : ℚ) / squareDenominator))
  else true

/-- The first component bounds the regular second residual derivative square. -/
private theorem secondResidualSquareCheck_regular (i : Fin 8000) (upper : ℕ)
    (h : secondResidualSquareCheck i.val upper = true) :
    regularResidualSecond i (referenceMidpointQ i) ^ 2 ≤
      ((upper % secondSquareRadix : ℕ) : ℝ) / squareDenominator := by
  have hq := (of_decide_eq_true
    (show decide (_ ∧ _) = true from by
      simpa only [secondResidualSquareCheck, dite_eq_left i.isLt] using h)).1
  have hr := (powNat_sound (regularResidualSecondInterval_sound i) 2).2.trans
    (Rat.cast_le.mpr hq)
  simpa only [Rat.cast_div, Rat.cast_natCast] using hr

/-- The second component bounds the normalized remainder square on the left half. -/
private theorem secondResidualSquareCheck_normalized (i : Fin 8000) (hi : i.val < 4000)
    (upper : ℕ) (h : secondResidualSquareCheck i.val upper = true) :
    normalizedRegularResidualSecond i (referenceMidpointQ i) ^ 2 ≤
      ((upper / secondSquareRadix : ℕ) : ℝ) / squareDenominator := by
  have hc :
      ((regularResidualSecondInterval i).powNat 2).hi ≤
        ((upper % secondSquareRadix : ℕ) : ℚ) / squareDenominator ∧
      (i.val < 4000 → ((normalizedRegularResidualSecondInterval i).powNat 2).hi ≤
        ((upper / secondSquareRadix : ℕ) : ℚ) / squareDenominator) := by
    simpa only [secondResidualSquareCheck, dite_eq_left i.isLt, decide_eq_true_eq] using h
  have hq := hc.2 hi
  have hr := (powNat_sound (normalizedRegularResidualSecondInterval_sound i) 2).2.trans
    (Rat.cast_le.mpr hq)
  simpa only [Rat.cast_div, Rat.cast_natCast] using hr

/-- Summing the first component gives the complete regular second-derivative midpoint sum. -/
theorem regular_second_midpoint_sum_le_of_checked (a : CoefficientTree 13)
    (h : a.check secondResidualSquareCheck 0 = true) :
    (∑ i : Fin 8000, regularResidualSecond i (referenceMidpointQ i) ^ 2) ≤
      (a.sumMap (fun _ v ↦ v % secondSquareRadix) 0 : ℝ) / squareDenominator := by
  apply a.sum_le_sumMap (by norm_num) _ _ _ (Nat.cast_nonneg _)
  intro i
  exact secondResidualSquareCheck_regular i _ (by
    simpa only [zero_add] using
      a.check_sound secondResidualSquareCheck 0 h (show i.val < 2 ^ 13 by omega))

/-- Only the first 4000 rows enter the origin-normalized midpoint sum. -/
theorem normalized_regular_second_midpoint_sum_le_of_checked (a : CoefficientTree 13)
    (h : a.check secondResidualSquareCheck 0 = true) :
    (∑ i : Fin 4000,
      normalizedRegularResidualSecond (i.castLE (by norm_num))
        (referenceMidpointQ (i.castLE (by norm_num))) ^ 2) ≤
      (a.sumMap (fun _ v ↦ v / secondSquareRadix) 0 : ℝ) / squareDenominator := by
  apply a.sum_le_sumMap (by norm_num) _ _ _ (Nat.cast_nonneg _)
  intro i
  exact secondResidualSquareCheck_normalized (i.castLE (by norm_num)) i.isLt _ (by
    simpa only [zero_add, Fin.val_castLE] using
      a.check_sound secondResidualSquareCheck 0 h (show i.val < 2 ^ 13 by omega))

end DeGregorio.Certificates.Residual.Convolution
